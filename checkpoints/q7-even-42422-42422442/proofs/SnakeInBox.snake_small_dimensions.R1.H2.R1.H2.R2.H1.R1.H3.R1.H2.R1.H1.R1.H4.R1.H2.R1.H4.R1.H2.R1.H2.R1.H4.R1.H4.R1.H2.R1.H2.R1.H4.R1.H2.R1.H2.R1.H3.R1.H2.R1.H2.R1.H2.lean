import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s31361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 7379454321087469649950) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 138005219033096) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1107982274752593932) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 819747502097350696) (lf 5033271307) (lf 5033271307)) (node (lf 12953460909) (lf 7527046293573482151976) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 140748495478820) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421719) (lf 11811618838) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11879456911) (lf 963877534855512118) (lf 11879456911) (lf 11879456911)) (node (lf 35737953542185) (lf 9371810775139363586092) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114603743) (lf 1130538759688732742) (lf 17114603743) (lf 17114603743)) (node (lf 3326217) (lf 891803990382542886) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 6715371526736136437776) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 7527136373262611120182) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 1044926379994693640) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 98966985793588) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 6715398556030482104350) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415751) (lf 140747891376140) (lf 14027415751) (lf 14027415751)) (node (lf 17248919729) (lf 1153052355886694412) (lf 17248919729) (lf 17248919729))) (node (node (lf 42334217707533) (lf 810742501865848876) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308920467) (lf 7822230227550390878248) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672326) (lf 11812429880) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852597305) (lf 1098992666072973334) (lf 7852597305) (lf 7852597305))) (node (node (lf 5704687637) (lf 1008911876090232867) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 7527082325669036064814) (lf 1466539) (lf 1466539)) (node (lf 17248821457) (lf 1071986464089030764) (lf 17248821457) (lf 17248821457)) (node (lf 3277079) (lf 127555160834104) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120682653817520134) (lf 9371720687753653223440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 8265042170506912530496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 17180327944) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293511) (lf 9076843033735778336848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 954842291477438480) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 7084369466302363254814) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071978771065159822) (lf 138001863180308) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577896691) (lf 7674593210272011567118) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891648401540) (lf 810743601377476654) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103366241173668) (lf 7822338313941447966760) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843413) (lf 135251742646390) (lf 1843413) (lf 1843413)) (node (lf 210015244697694) (lf 1071953479344177188) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1302559) (lf 963882483530252364) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9371846805035894243374) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 96766418583560) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 1107999869354557520) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241189) (lf 9371756716550672252944) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 9371900862525073948744) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1108013059601661960) (lf 16040943787) (lf 16040943787)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 864780749256523806) (lf 11208351879) (lf 11208351879)) (node (lf 8781442908838841073806) (lf 9371846796239801221150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 129752774836246) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 114354578178068) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745222795) (lf 918841538447507508) (lf 11745222795) (lf 11745222795)) (node (lf 11437512781245968695318) (lf 7084360466799689891884) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 3219847) (lf 8781587017975575740452) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 1144031966183538774) (lf 303139) (lf 303139)) (node (lf 17248559281) (lf 7822284277342989189172) (lf 17248559281) (lf 17248559281)) (node (lf 6778560549) (lf 107756703088648) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 1099005860212703288) (lf 3408175) (lf 3408175))) (node (node (lf 127554691580068) (lf 8265042144118633463824) (lf 127554691580068) (lf 127554691580068)) (node (lf 1679563) (lf 90170355646472) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 96766418665484) (lf 1957999) (lf 1957999)) (lf 3342697)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 59926403915789) (lf 9371702681051725103134) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 738675560435449868) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960209) (lf 1044912086343680012) (lf 16040960209) (lf 16040960209))) (node (node (lf 13624254603) (lf 918826693899681832) (lf 13624254603) (lf 13624254603)) (node (lf 12953460881) (lf 6641611585233067819048) (lf 12953460881) (lf 12953460881)) (node (lf 64327135158293) (lf 91269867438118) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310323383) (lf 134152230699030) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 114910844559501) (lf 1008913531129298998) (lf 114910844559501) (lf 114910844559501)) (node (lf 11511056563710617616424) (lf 9371846803936382615596) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2089183) (lf 1062963871671484496) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 1071947978161717286) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 7822176171160722800656) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 9371810780636921724982) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 108863462883336) (lf 7986798631) (lf 7986798631)) (node (lf 3506497) (lf 8781713136357328388164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 774708755769425936) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 7822203200455068467230) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027382927) (lf 96767426281486) (lf 14027382927) (lf 14027382927)) (node (lf 15638077617) (lf 96766552883214) (lf 15638077617) (lf 15638077617))) (node (node (lf 95117487743115) (lf 900814488306286627) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579221) (lf 7527091329569755938856) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134471) (lf 108863463579718) (lf 14430134471) (lf 14430134471)) (node (lf 206715971502136) (lf 140753863868438) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47832447049751) (lf 1144019869408149568) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 9371756733043346669614) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1130538762238869612) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 135251742343224) (lf 3440925) (lf 3440925))) (node (node (lf 127005338443943) (lf 7527055287578597376016) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503909063) (lf 8265060184905422045248) (lf 15503909063) (lf 15503909063)) (node (lf 13282128667113555558440) (lf 1062957271447273480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457357) (lf 9003083079038570184784) (lf 3457357) (lf 3457357)))) (node (node (node (lf 107763146522757) (lf 1008885487810928656) (lf 107763146522757) (lf 107763146522757)) (node (lf 1360147563759878158) (lf 7896026205547059920926) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 53331750395977) (lf 129752774836244) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 936845489046421518) (lf 16309182643) (lf 16309182643))) (node (node (lf 25839664226311) (lf 1008901980485435427) (lf 25839664226311) (lf 25839664226311)) (node (lf 1098981675319574692) (lf 8265096200508301541416) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778323) (lf 138001863180344) (lf 778323) (lf 778323)) (node (lf 141304358953151) (lf 891802890870915108) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1288081172555022350) (lf 1144026466477916236) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114325151) (lf 9371864819434403758126) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 936825693675814920) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 140753327489132) (lf 3211559) (lf 3211559))) (node (node (lf 31338833158153) (lf 7822239221555506102288) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532530700077006856) (lf 8265096220299510841420) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742765) (lf 140753461166088) (lf 7315742765) (lf 7315742765)) (lf 3473761))) (node (node (node (lf 22541129293831) (lf 918821190502998046) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318524526761) (lf 9371864810638310735902) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712273) (lf 138005219033110) (lf 1712273) (lf 1712273)) (node (lf 134706416484532) (lf 134148203675668) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 6420178585566483398790) (lf 963869287243235380) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 104465887019174) (lf 7896017206044386557996) (lf 104465887019174) (lf 104465887019174)) (node (lf 9224371956932425629850) (lf 1062957274601717828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326211) (lf 1153049058962374692) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 6198817656675055681552) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7527172400960118521908) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 747687700647411720) (lf 15638241445) (lf 15638241445)) (node (lf 3309875) (lf 140753326932024) (lf 3309875) (lf 3309875))) (node (node (lf 3154485291) (lf 8265060158517142978576) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 16845766664) (lf 1663115) (lf 1663115)) (node (lf 1648378493627318318) (lf 7231862344203410636812) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 11068532857727317475340) (lf 7084324430306089467934) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 85221546852364) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927409) (lf 1153029266142167052) (lf 16040927409) (lf 16040927409))) (node (node (lf 7453250302387237781643) (lf 963877533915988008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 7822203205952626606120) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 1044926383417786406) (lf 14295916741) (lf 14295916741)) (node (lf 1144050111280365750) (lf 17180327958) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1543675923) (lf 900827140743299136) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 9371864818334892130348) (lf 1548467) (lf 1548467)) (node (lf 193520556818512) (lf 140751448268880) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457297) (lf 1153035864956862502) (lf 3457297) (lf 3457297))) (node (node (lf 8412526037914533249156) (lf 6641602564839673528336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 134152230699016) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1153056757691367492) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 878300893047848976) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 6715425577628246376478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13624729743) (lf 1130533258372415502) (lf 13624729743) (lf 13624729743)) (node (lf 1071986469257216176) (lf 1107963581577740302) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 112709673787525) (lf 954857684640038947) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 7527136365566029725736) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 127555161251944) (lf 135804116164807) (lf 135804116164807)) (node (lf 25502318700) (lf 8560036937906308562980) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256777044238822162438) (lf 963880284506996808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 7896026214343152943150) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 1130538762775740532) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 1044942877501489220) (lf 3359007) (lf 3359007))) (node (node (lf 6715398561535624495238) (lf 9371729694952907980816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 9371900858127027437632) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 936857579513495560) (lf 15638241449) (lf 15638241449)) (node (lf 3424597) (lf 1153055660595642472) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 1144003925214478352) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 7527136360068471586846) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513262256791060552) (lf 138005219033108) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852679253) (lf 936826793187803150) (lf 7852679253) (lf 7852679253))) (node (node (lf 9961376916589078724614) (lf 1144009973803499566) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339772698647) (lf 6641611587432091074604) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 138004279394360) (lf 1810635) (lf 1810635)) (node (lf 9445881521099197104318) (lf 1098968476816965668) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1581215) (lf 1008922877850550356) (lf 1581215) (lf 1581215)) (node (lf 21475369016) (lf 9371909855430677545006) (lf 21475369016) (lf 21475369016)) (node (lf 7852597349) (lf 140746883694600) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 936856480001851448) (lf 3326247) (lf 3326247))) (node (node (lf 10920724715757726105608) (lf 7379562399781945344016) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399367) (lf 8265105231896812109908) (lf 14027399367) (lf 14027399367)) (node (lf 13429720636300764741676) (lf 792711609138135052) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162467))) (node (node (node (lf 9740061023700435124228) (lf 963857187447791646) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 106114751783081) (lf 8265105202209998159902) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432081) (lf 96768030367780) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 96768029392918) (lf 8523800679) (lf 8523800679))) (node (node (lf 44531361898505) (lf 1008905279020490804) (lf 44531361898505) (lf 44531361898505)) (node (lf 135252682399910) (lf 7379517379178834346028) (lf 135252682399910) (lf 135252682399910)) (node (lf 1826911) (lf 1130538759554515012) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 9076897052742051069988) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 6715326490739862650896) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7896125296833490157620) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 936838887815544840) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 140753998102584) (lf 3408183) (lf 3408183))) (node (node (lf 7181033515) (lf 9371900831738748370960) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 138001997414408) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958119) (lf 1153011673955860492) (lf 1958119) (lf 1958119)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 7895981169550786134046) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1130531059214909452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919785) (lf 1153035863212032012) (lf 17248919785) (lf 17248919785))) (node (node (lf 5167489035) (lf 1144006675268616232) (lf 5167489035) (lf 5167489035)) (node (lf 12148170899) (lf 6715425583125804515368) (lf 12148170899) (lf 12148170899)) (node (lf 16443416773) (lf 1130534359494672422) (lf 16443416773) (lf 16443416773)) (node (lf 9372058511608756486326) (lf 1071964470836232214) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3556941843) (lf 954868685058244672) (lf 3556941843) (lf 3556941843)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 1130534363923857512) (lf 1843423) (lf 1843423)) (node (lf 3293461) (lf 1153052357631524902) (lf 3293461) (lf 3293461))) (node (node (lf 25841275035655) (lf 7527046280379342618640) (lf 25841275035655) (lf 25841275035655)) (node (lf 12027736550504451858498) (lf 9371954895824997842998) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 114354578456584) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 1153049061244076102) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 900827137522073616) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 7822230222052832739358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845455) (lf 137999849668628) (lf 16040845455) (lf 16040845455)) (node (lf 1990771) (lf 8560027918612425900046) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 1008900885470511148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716797751741530148) (lf 7527172394363048755240) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761493) (lf 130853696135278) (lf 1761493) (lf 1761493)) (node (lf 25502318700) (lf 891809494249029668) (lf 25502318700) (lf 25502318700))) (node (node (lf 1269899) (lf 954875276826345539) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 140754334695542) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1044949474571255888) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707295297670) (lf 7527082309176361648144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 7822338331533634011208) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 1098992666072973320) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 9076897092324469669996) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 810734797835231262) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 9371810767442782191646) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396644407632368042000) (lf 16844783638) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958517) (lf 9076734911060837531662) (lf 958517) (lf 958517))) (node (node (lf 9731956871) (lf 864790088998453300) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 7822203208151649861676) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 138005084799032) (lf 1827019) (lf 1827019)) (node (lf 141304291655872) (lf 8707745998485074772004) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1843345) (lf 1008923970718318659) (lf 1843345) (lf 1843345)) (node (lf 12953575601) (lf 7896026217641687826484) (lf 12953575601) (lf 12953575601)) (node (lf 7315693637) (lf 78069083783176) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 1098987168514752568) (lf 3391789) (lf 3391789))) (node (node (lf 128104984289445) (lf 8265006115321614434320) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012101) (lf 137998104625160) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 882782497342128140) (lf 15906676909) (lf 15906676909)) (lf 3342691))) (node (node (node (lf 9740205152083120300038) (lf 1144001175226966046) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702673) (lf 6641602578033813061672) (lf 11879702673) (lf 11879702673)) (node (lf 14430150867) (lf 1044925283906158628) (lf 14430150867) (lf 14430150867)) (node (lf 69826975260759) (lf 1071946878649925654) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1225023080250851336) (lf 864791188510081078) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 3825655861) (lf 7527136367765052981292) (lf 3825655861) (lf 3825655861)) (node (lf 8523604055) (lf 1130531063107223622) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 936845490657034278) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 7895918111459421437968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 8265105214304626065460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 96768163627016) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8560226106682844512324) (lf 3391803) (lf 3391803))) (node (node (lf 15772000427) (lf 6346436652957855711262) (lf 15772000427) (lf 15772000427)) (node (lf 12248998395249496195084) (lf 129752774836232) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958063) (lf 96766418944012) (lf 1958063) (lf 1958063)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 7527028273677414498334) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 17181925384) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 140749300662284) (lf 17114718383) (lf 17114718383))) (node (node (lf 5033287691) (lf 864783498371137576) (lf 5033287691) (lf 5033287691)) (node (lf 11879686289) (lf 7895981175048344272936) (lf 11879686289) (lf 11879686289)) (node (lf 16309182611) (lf 140754334023716) (lf 16309182611) (lf 16309182611)) (node (lf 140204310421687) (lf 108863462883350) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14026940559) (lf 1008906378532012067) (lf 14026940559) (lf 14026940559)) (node (lf 4362543157) (lf 7527172396562072010796) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 140750777180230) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 936839987327336486) (lf 3178765) (lf 3178765))) (node (node (lf 99517145063557) (lf 7084306408210998558736) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 7822284278442500816950) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 140748628738056) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 8707908145663846449220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 112161125400643) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 7084333437505344225310) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415695) (lf 140754333827084) (lf 14027415695) (lf 14027415695)) (node (lf 15906513073) (lf 1153055654421626892) (lf 15906513073) (lf 15906513073))) (node (node (lf 3020005381) (lf 819749701120606252) (lf 3020005381) (lf 3020005381)) (node (lf 8929043885775664726162) (lf 8264952085320225423400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617996332616565440534) (lf 16845766712) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105818216) (lf 1107999865461932054) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10182981059645083369476) (lf 1008911880586788928) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466523) (lf 7822230230848925761582) (lf 1466523) (lf 1466523)) (node (lf 1843409) (lf 1130534364192292972) (lf 1843409) (lf 1843409)) (node (lf 3293463) (lf 129754184122424) (lf 3293463) (lf 3293463))) (node (node (lf 88859811120685952352403462) (lf 6641611572038928285712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 9371846814931498893376) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 891820483057057800) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1153049061915164752) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 954870333050617872) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 7379517371482252951582) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065127054) (lf 138001997414420) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443662547) (lf 8560036925811680657422) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 864786796906020910) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574692) (lf 7896125290236420390952) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1745097) (lf 138005219508342) (lf 1745097) (lf 1745097)) (node (lf 210015244632158) (lf 1098975077108449316) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 157232243326990) (lf 1008918477656555596) (lf 157232243326990) (lf 157232243326990)) (node (lf 17114325175) (lf 7822338317239982850094) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 76969572139016) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 140751448440912) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174537) (lf 7084369458605781860368) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 140753058463752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 864777994370547742) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651726) (lf 7822338308443889827870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712329) (lf 138004547862550) (lf 1712329) (lf 1712329)) (node (lf 134705544077493) (lf 96768029392916) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480967) (lf 954862087988478004) (lf 10671480967) (lf 10671480967)) (node (lf 11437512781245968597014) (lf 7379508371979579588652) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1728667) (lf 936856485035114564) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 9002947946860493013028) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 1144037459110920227) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 7896071253637961613364) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 130849265844232) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 140753058463800) (lf 3457327) (lf 3457327))) (node (node (lf 127555161366694) (lf 9371846788543219826704) (lf 127555161366694) (lf 127555161366694)) (node (lf 15772262603) (lf 91269867290632) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324271) (lf 882782497342144524) (lf 69826438324271) (lf 69826438324271)) (lf 3178861)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 1351104630041640972) (lf 6420241643651337650206) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960177) (lf 1062926485121597452) (lf 16040960177) (lf 16040960177))) (node (node (lf 11476787339) (lf 918841537642201128) (lf 11476787339) (lf 11476787339)) (node (lf 7084346957107568115856) (lf 6715398561528040243240) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 64327135043605) (lf 137999849816102) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 135251742343190) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14027202705) (lf 1144014371850010678) (lf 14027202705) (lf 14027202705)) (node (lf 417835) (lf 7822338316140471222316) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 1130533262801600592) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 1098969576328593446) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 8264898028930557345808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182341) (lf 7527172402059630149686) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 114361021104136) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 9076861041537218084932) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 783715955024183312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 7895990176750040891422) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966988943) (lf 138000521609230) (lf 14966988943) (lf 14966988943)) (node (lf 17248690353) (lf 78069083848718) (lf 17248690353) (lf 17248690353))) (node (node (lf 112709673787531) (lf 900827139401121836) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 7896026211044618059816) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650899) (lf 138001998282822) (lf 16577650899) (lf 16577650899)) (node (lf 2089211) (lf 792724804888477732) (lf 2089211) (lf 2089211))) (node (node (lf 10256632915856606773254) (lf 918844288233209928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056347) (lf 7084369475098456277038) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 140753327317100) (lf 843843) (lf 843843)) (node (lf 3473693) (lf 17181311032) (lf 3473693) (lf 3473693))) (node (node (lf 127005875314855) (lf 7822203192758487072784) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430036103) (lf 9371864829330008408128) (lf 14430036103) (lf 14430036103)) (node (lf 15638257865) (lf 1071964470836232200) (lf 15638257865) (lf 15638257865)) (node (lf 3178833) (lf 1153055658985029712) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 1105927) (lf 1105927)) (node (lf 1360147563759845390) (lf 8264961087021922041886) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 44535388905489) (lf 138004547862548) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 1044931880103510030) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603766799) (lf 1008901984982138926) (lf 25840603766799) (lf 25840603766799)) (node (lf 134153036538020) (lf 8265105207707556298792) (lf 134153036538020) (lf 134153036538020)) (node (lf 190221820510282) (lf 138001997414456) (lf 190221820510282) (lf 190221820510282)) (node (lf 9445881521099734106334) (lf 936838887815708708) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819095695) (lf 1144026463994478659) (lf 12819095695) (lf 12819095695)) (node (lf 9371810785588483047582) (lf 8265096203806836424750) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8929278100447367282850) (lf 1044912086343319560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 140753461706862) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999397) (lf 7896026197850478526480) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 8265105227498765598796) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 140753863868424) (lf 7315693645) (lf 7315693645)) (lf 3490145))) (node (node (node (lf 40133315338247) (lf 918841536971112478) (lf 40133315338247) (lf 40133315338247)) (node (lf 106114751783085) (lf 7896161313535881281566) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432137) (lf 17181925398) (lf 14027432137) (lf 14027432137)) (node (lf 134705476960436) (lf 1098992666072973332) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1187857) (lf 963869282075697204) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 8264952087519248678956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 1130533261996294212) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 6346391609265000529936) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7822320306140008218676) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 96768029392904) (lf 16443613413) (lf 16443613413)) (node (lf 3326259) (lf 1099009158747635768) (lf 3326259) (lf 3326259))) (node (node (lf 3020251147) (lf 9371864802941729341456) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 10402332680) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 8560027917512914272268) (lf 17114718443) (lf 17114718443)) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1351139264859242508) (lf 7379472335485979164702) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 130306960629901) (lf 137998104985612) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248936145) (lf 7674737324360576057356) (lf 17248936145) (lf 17248936145))) (node (node (lf 1155085) (lf 1008898686447255592) (lf 1155085) (lf 1155085)) (node (lf 7717969971) (lf 7895990182247599030312) (lf 7717969971) (lf 7717969971)) (node (lf 16443416787) (lf 1130531060959739942) (lf 16443416787) (lf 16443416787)) (node (lf 1144050111280234678) (lf 936856480001851414) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3422724115) (lf 918839888039215168) (lf 3422724115) (lf 3422724115)) (node (lf 1548459) (lf 7896161321232462676012) (lf 1548459) (lf 1548459)) (node (lf 23623114846) (lf 140754334384208) (lf 23623114846) (lf 23623114846)) (node (lf 3522833) (lf 1153049059096592422) (lf 3522833) (lf 3522833))) (node (node (lf 8412526040113556504708) (lf 6715389541134645952528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 9371864823832450269238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 135251742343176) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 8560226107782356140102) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 7084360459103108497438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040681615) (lf 140747891392526) (lf 16040681615) (lf 16040681615)) (node (lf 1153052362329948336) (lf 6125057700878335901710) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 112711552868493) (lf 954870334929666092) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 7822284270745919422504) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 138004279984232) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 25502318700) (lf 1153012775078117412) (lf 25502318700) (lf 25502318700))) (node (node (lf 10256777044239291965446) (lf 1008916274136809507) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 140753864188020) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 140750643134532) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707362447522) (lf 6715425569931664982032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638012073) (lf 1044943972181000200) (lf 15638012073) (lf 15638012073)) (node (lf 3539285) (lf 1153056760107286632) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 1143993478645571600) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155279) (lf 7822284265248361283614) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513254010118275088) (lf 17181925396) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7852679221) (lf 1044913185855307790) (lf 7852679221) (lf 7852679221))) (node (node (lf 9961448974183116652550) (lf 819754099167117364) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424767508519) (lf 6715398563727063498796) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 129752774836280) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 140748494667812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843359) (lf 1144030862041055299) (lf 1843359) (lf 1843359)) (node (lf 21475369016) (lf 9371954891426951331886) (lf 21475369016) (lf 21475369016)) (node (lf 7047258181) (lf 738668406630367240) (lf 7047258181) (lf 7047258181)) (node (lf 3457321) (lf 1044942872669356088) (lf 3457321) (lf 3457321))) (node (node (lf 97318121824421) (lf 7527136352371890192400) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012103) (lf 9371909876321398472788) (lf 15638012103) (lf 15638012103)) (node (lf 15906726093) (lf 639588116658765836) (lf 15906726093) (lf 15906726093)) (lf 3195235))) (node (node (node (lf 9740205138888510980100) (lf 1008893184392585246) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318524493969) (lf 9371909846634584522782) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027399313) (lf 138000521789476) (lf 14027399313) (lf 14027399313)) (node (lf 8523800663) (lf 882795691481792534) (lf 8523800663) (lf 8523800663))) (node (node (lf 44531361882121) (lf 1008913530995081268) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 7822239236948668891180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338135) (lf 140750642962500) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 1153055656032239652) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8265060178308352278580) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1044925280483049480) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 7674737355146901635140) (lf 3424567) (lf 3424567))) (node (node (lf 90068884478223274941366282) (lf 8265105194513416765456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 138002668584968) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 792724803277864972) (lf 16040911023) (lf 16040911023)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 130303739125925) (lf 8264916051025648255006) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1062934733606715404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709713) (lf 8707908114877520871436) (lf 15906709713) (lf 15906709713))) (node (node (lf 1140957189) (lf 1144021519011135528) (lf 1140957189) (lf 1140957189)) (node (lf 16308936883) (lf 7084360464600666636328) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 1130537658029604902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913385) (lf 936857579513495574) (lf 7986913385) (lf 7986913385))) (node (node (lf 5704425491) (lf 963875879145439267) (lf 5704425491) (lf 5704425491)) (node (lf 1564843) (lf 9371909854331165917228) (lf 1564843) (lf 1564843)) (node (lf 15101321425) (lf 1130537662458789992) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 107763951239224) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 7822194185559232315408) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 7527172407557188288576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 127550328602632) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 9076861042636729712710) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 918823943845543952) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 7896017198347805163550) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 11812429844) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986913395) (lf 1153011674090078222) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046280383705464964) (lf 1008900880973979692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716797751741530132) (lf 7822320299542938452008) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843415) (lf 138004682637422) (lf 1843415) (lf 1843415)) (node (lf 2089087) (lf 936845490522816548) (lf 2089087) (lf 2089087))) (node (node (lf 2326548) (lf 954875284275494988) (lf 2326548) (lf 2326548)) (node (lf 12953575583) (lf 9371810776238875213870) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 76967156219912) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 1062963873080770640) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 7822230214356251344912) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 8265060189303468556360) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 1107999865461932040) (lf 7449960523) (lf 7449960523)) (node (lf 3359067) (lf 1153056760375722092) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617434119) (lf 810737553727979550) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 7527172388865490616350) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 138001863180310) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 1153035863346249742) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671497359) (lf 900827139937992756) (lf 10671497359) (lf 10671497359)) (node (lf 65424633258007) (lf 7895990184446622285868) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 138005219033144) (lf 2056415) (lf 2056415)) (node (lf 3162371) (lf 8781532974780047196196) (lf 3162371) (lf 3162371))) (node (node (lf 1843393) (lf 1008923977362178134) (lf 1843393) (lf 1843393)) (node (lf 17248559295) (lf 8264961099116549947444) (lf 17248559295) (lf 17248559295)) (node (lf 7315693605) (lf 1044913185854963720) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 1044949469739221048) (lf 3457325) (lf 3457325))) (node (node (lf 96768366002340) (lf 9371810759746200797200) (lf 96768366002340) (lf 96768366002340)) (node (lf 15638077641) (lf 137998238859272) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1044912086343385100) (lf 15906480301) (lf 15906480301)) (lf 3178857))) (node (node (node (lf 9740205152083120300036) (lf 774711505823563816) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 106114751766697) (lf 6715389554328785485864) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309199059) (lf 1130531060825522212) (lf 16309199059) (lf 16309199059)) (node (lf 65428660084791) (lf 96768163627030) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1225023080250834952) (lf 900827140072210486) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953558569) (lf 7822284272944942678060) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 1062958374113345606) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 1044931881714122790) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 8264852992934283558928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9371909858729212428340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 91263223513096) (lf 7449944167) (lf 7449944167)) (node (lf 3473723) (lf 8707800059272789360708) (lf 3473723) (lf 3473723))) (node (node (lf 11745452171) (lf 6641584558137745408030) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 138004547862536) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718443) (lf 936845488912203788) (lf 17114718443) (lf 17114718443)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 59926403964965) (lf 7822176178857304195102) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 1130481581190922252) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960233) (lf 882782497342423052) (lf 16040960233) (lf 16040960233))) (node (node (lf 9597722763) (lf 900812295390167080) (lf 9597722763) (lf 9597722763)) (node (lf 12953460905) (lf 8264916056523206393896) (lf 12953460905) (lf 12953460905)) (node (lf 8929188018558074372242) (lf 96768164585510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805995245751) (lf 114361021104150) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11879456909) (lf 1008906383028650038) (lf 11879456909) (lf 11879456909)) (node (lf 3825639465) (lf 7896107278036934131756) (lf 3825639465) (lf 3825639465)) (node (lf 17114587351) (lf 140754334302278) (lf 17114587351) (lf 17114587351)) (node (lf 3195149) (lf 1044926379994841126) (lf 3195149) (lf 3195149))) (node (node (lf 125906229469349) (lf 7379454313390888255504) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907571875973) (lf 7896071254737473241142) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 11811618824) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 9076843027138708570180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 734173610343907344) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 7379481342685233922078) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966988999) (lf 747682759824424974) (lf 14966988999) (lf 14966988999)) (node (lf 17248886993) (lf 1153056753933271052) (lf 17248886993) (lf 17248886993))) (node (node (lf 5167751181) (lf 864785697394393132) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 9371756729744811786280) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 107763951951940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693418338862825528) (lf 140751447654422) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47830836371475) (lf 1008911876090257472) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 7896017207143898185774) (lf 2056371) (lf 2056371)) (node (lf 2105569) (lf 1130537662727225452) (lf 2105569) (lf 2105569)) (node (lf 3375389) (lf 130853695766584) (lf 3375389) (lf 3375389))) (node (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 7822338327135587500096) (lf 15503794375) (lf 15503794375)) (node (lf 7047258153) (lf 936856480001851400) (lf 7047258153) (lf 7047258153)) (node (lf 3457353) (lf 9076861048134287851600) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 963849490866135056) (lf 13221601413) (lf 13221601413)) (node (lf 1360112928808026126) (lf 7527091324072197799966) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1071978770662473870) (lf 138002668584980) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880275) (lf 1153012773601722382) (lf 16577880275) (lf 16577880275))) (node (node (lf 17043571204107) (lf 878307492130979886) (lf 17043571204107) (lf 17043571204107)) (node (lf 134153036538034) (lf 8265060171711282511912) (lf 134153036538034) (lf 134153036538034)) (node (lf 1843401) (lf 17181311131) (lf 1843401) (lf 1843401)) (node (lf 141304358953199) (lf 1107982276363206692) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 157236471259158) (lf 1008918473160097859) (lf 157236471259158) (lf 157236471259158)) (node (lf 12819226783) (lf 7896125293534955274286) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 882782497342062600) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1108013063494090856) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999399) (lf 7379517363785671557136) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 9371954905720602493000) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1108015258624950280) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 900827138461597726) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 7896125284738862252062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 138004682096662) (lf 14027399313) (lf 14027399313)) (node (lf 134706416615636) (lf 936838887815544852) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11745222791) (lf 954862082686738484) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 7527082324569524437036) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 1130517868833275972) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 9076734923155465437220) (lf 3260675) (lf 3260675))) (node (node (lf 352291) (lf 1144037459110920259) (lf 352291) (lf 352291)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 91262015422472) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 1099008059235991608) (lf 3162419) (lf 3162419))) (node (node (lf 127555161366692) (lf 7822338300747308433424) (lf 127555161366692) (lf 127555161366692)) (node (lf 13758980235) (lf 137999849668616) (lf 13758980235) (lf 13758980235)) (node (lf 69826438291503) (lf 792723703766220812) (lf 69826438291503) (lf 69826438291503)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139264859291684) (lf 6641602572536254922782) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 130306960629957) (lf 96767426265100) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936169) (lf 140746884055052) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624270987) (lf 954870334661230632) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7084333443002902364200) (lf 1466419) (lf 1466419)) (node (lf 1531287650685304900) (lf 1130511269750145062) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 135805189939383) (lf 114354578456598) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 936845489248256140) (lf 1144021519950659638) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 21072592938) (lf 7896125292435443646508) (lf 21072592938) (lf 21072592938)) (node (lf 17114587295) (lf 1130537660848177232) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 140748628885542) (lf 3375377) (lf 3375377))) (node (node (lf 8412526040113757855906) (lf 9371702673355143708688) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172896167502018) (lf 8265042165009354391606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 127555160834056) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1153051260133146692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 810737552788455440) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 1130531059349127182) (lf 16040730767) (lf 16040730767)) (node (lf 1153052362330144976) (lf 936826793187524622) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 8264961092519480180776) (lf 64324987412501) (lf 64324987412501)) (node (lf 14967038151) (lf 114361021718608) (lf 14967038151) (lf 14967038151)) (node (lf 2056435) (lf 747687701855387684) (lf 2056435) (lf 2056435))) (node (node (lf 10256777031044682629126) (lf 954873077803057219) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 7379517380278345973806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843811) (lf 140754334613612) (lf 843811) (lf 843811)) (node (lf 3490077) (lf 891820490170613828) (lf 3490077) (lf 3490077))) (node (node (lf 100617059360903) (lf 7895990169053459496976) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 7896161332227578953792) (lf 15503777927) (lf 15503777927)) (node (lf 15638257833) (lf 1107993268392067080) (lf 15638257833) (lf 15638257833)) (node (lf 3211601) (lf 1153056758496673872) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 1008885487811190800) (lf 1006706695) (lf 1006706695)) (node (lf 11142328842320922066958) (lf 9371765731446508404766) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750395921) (lf 138004682096660) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 1107982274886811662) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750411) (lf 1008901980485607470) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 9371909852132142661672) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 138002668585016) (lf 1827037) (lf 1827037)) (node (lf 9445881521099734106302) (lf 1044925280483213348) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 999903581552459918) (lf 963886881576763476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 9371900848231422787630) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1062926485121237000) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 140753864360052) (lf 3260711) (lf 3260711))) (node (node (lf 57727112224777) (lf 8264961079325340647440) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512069) (lf 9371909871923351961676) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 140753998102536) (lf 7315693613) (lf 7315693613)) (lf 3514795))) (node (node (node (lf 22541129293829) (lf 954849988058832926) (lf 22541129293829) (lf 22541129293829)) (node (lf 97318524526737) (lf 8265096195010743402526) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724066449) (lf 747687708499165220) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 1108015258624950292) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 1008905279020367907) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682399922) (lf 9371756731943835041836) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832804045) (lf 1098986071620747332) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1153051257985663012) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 6420178585559972954128) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8265042163909842763828) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 90163711868936) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 140753461166136) (lf 3424565) (lf 3424565))) (node (node (lf 7181017131) (lf 7896161305839299887120) (lf 7181017131) (lf 7181017131)) (node (lf 42336231399437) (lf 16844783624) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958123) (lf 8707601870102859120652) (lf 1958123) (lf 1958123)) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 7527046288075924013086) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1130511268005314572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936113) (lf 9002947933666353479692) (lf 17248936113) (lf 17248936113))) (node (node (lf 1140957195) (lf 1008898681950724136) (lf 1140957195) (lf 1140957195)) (node (lf 92487031301390908245950482) (lf 8264925063722461151272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832804037) (lf 1062940781927301158) (lf 14832804037) (lf 14832804037)) (node (lf 1112522164304265398) (lf 1044942872669356054) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3422740499) (lf 918841539252813888) (lf 3422740499) (lf 3422740499)) (node (lf 1548443) (lf 8265096202707324796972) (lf 1548443) (lf 1548443)) (node (lf 193520556818512) (lf 1062977065811017832) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178773) (lf 9076861025044543668262) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 7084324422609508073488) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 17181310984) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 9002947965552190685254) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 864780748316999696) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 7379508364282998194206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966907023) (lf 140754333843470) (lf 14966907023) (lf 14966907023)) (node (lf 1153052362061512880) (lf 792723703900438542) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 112711552835717) (lf 963864889196724268) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 8265006128515753967656) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255893) (lf 129754184507500) (lf 15101255893) (lf 15101255893)) (node (lf 3113076) (lf 96768029556772) (lf 3113076) (lf 3113076))) (node (node (lf 1302683) (lf 1008916280780783688) (lf 1302683) (lf 1302683)) (node (lf 105565801316524) (lf 9371765740242601426990) (lf 105565801316524) (lf 105565801316524)) (node (lf 1876163) (lf 140754334679156) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 936857585956028486) (lf 3440927) (lf 3440927))) (node (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 9371909865326282195008) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 140750776483848) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359063) (lf 9076870070726705397868) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 756694358199435294) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 7896071241543333707806) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791060496) (lf 11812429846) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 958565) (lf 140747018272782) (lf 958565) (lf 958565))) (node (node (lf 96216999387275) (lf 864790088797028387) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508503) (lf 7084333445201925619756) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810587) (lf 138004547862584) (lf 1810587) (lf 1810587)) (node (lf 17249067233) (lf 7674728330355460833316) (lf 17249067233) (lf 17249067233))) (node (node (lf 15100797073) (lf 1144030866671910996) (lf 15100797073) (lf 15100797073)) (node (lf 2621505) (lf 7379517383576880857140) (lf 2621505) (lf 2621505)) (node (lf 7047258149) (lf 747675606019325960) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 1098986069003108408) (lf 3326251) (lf 3326251))) (node (node (lf 128104447402149) (lf 7822284257551779889168) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399365) (lf 9371954912317672259668) (lf 14027399365) (lf 14027399365)) (node (lf 15906726061) (lf 9002650696090946486284) (lf 15906726061) (lf 15906726061)) (lf 3228003))) (node (node (node (lf 79791760605864921497911300) (lf 1008913529518686238) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702697) (lf 9371954882630858309662) (lf 11879702697) (lf 11879702697)) (node (lf 5839167571) (lf 90170355810340) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 936838887815544854) (lf 8523800631) (lf 8523800631))) (node (node (lf 1224988445433233416) (lf 1144013272338382900) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 8264961094718503436332) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523620447) (lf 140754334285892) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 96768163774502) (lf 3383707) (lf 3383707))) (node (node (lf 24741763391493) (lf 7526983229984559317008) (lf 24741763391493) (lf 24741763391493)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1071946878649925640) (lf 15369543845) (lf 15369543845)) (node (lf 3309881) (lf 8560181070686570725444) (lf 3309881) (lf 3309881))) (node (node (lf 11745468587) (lf 9371909838938003128336) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 127553751547912) (lf 59928820162573) (lf 59928820162573)) (node (lf 2089199) (lf 8707610877302113878028) (lf 2089199) (lf 2089199)) (lf 3342703)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 130303739125901) (lf 9371720695450234617886) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1130533258238197772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709681) (lf 9076861010750892507148) (lf 15906709681) (lf 15906709681))) (node (node (lf 3020038157) (lf 783720904101576748) (lf 3020038157) (lf 3020038157)) (node (lf 12282388627) (lf 7379508369780556333096) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130538757541249062) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 140750776483862) (lf 7986913337) (lf 7986913337))) (node (node (lf 3556941829) (lf 963875884313002048) (lf 3556941829) (lf 3556941829)) (node (lf 1564827) (lf 9371954890327439704108) (lf 1564827) (lf 1564827)) (node (lf 15101305041) (lf 1130538761970434152) (lf 15101305041) (lf 15101305041)) (node (lf 3211543) (lf 108863462883384) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 7895981161854204739600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 7822320312737077985344) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 130849266139144) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 1153051260267364422) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 918841536031588368) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 8264952079822667284510) (lf 25841409253391) (lf 25841409253391)) (node (lf 999913480043151502) (lf 16845766676) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852679219) (lf 792724803412082702) (lf 7852679219) (lf 7852679219))) (node (node (lf 918828891648401546) (lf 1008913530458210348) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 8265042157312772997160) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761481) (lf 134152231018612) (lf 1761481) (lf 1761481)) (node (lf 1720444884563640414) (lf 1044931881579905060) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2326540) (lf 963882476215304227) (lf 2326540) (lf 2326540)) (node (lf 17114341567) (lf 7527172397661583638574) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 738667307118723080) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 1071971072335528016) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 7896017190651223769104) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 9371864833728054919240) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 140751447654408) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 1153056760912593012) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764917767) (lf 810734798842003486) (lf 4764917767) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 7896107270340352737310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206733) (lf 138001997414422) (lf 15101206733) (lf 15101206733)) (node (lf 7852564533) (lf 1153049057485979662) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745239183) (lf 918833290969448500) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 17181139000) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075))) (node (node (lf 123158188507280) (lf 1144031964036055126) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953559217) (lf 7379562419573154644020) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 1098956382188716040) (lf 7852564549) (lf 7852564549)) (node (lf 3506477) (lf 1098992666072973368) (lf 3506477) (lf 3506477))) (node (node (lf 1044931881915957412) (lf 7527172381168909221904) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1044949476249747652) (lf 16844488712) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307497500845) (lf 1062926485121302540) (lf 130307497500845) (lf 130307497500845)) (lf 3211625))) (node (node (node (lf 1006739467) (lf 783718705078321192) (lf 1006739467) (lf 1006739467)) (node (lf 97318390276241) (lf 7084324435803647606824) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916691) (lf 1062939682415673380) (lf 14295916691) (lf 14295916691)) (node (lf 69826975162455) (lf 891803990382395414) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9731956877) (lf 918834390481076278) (lf 9731956877) (lf 9731956877)) (node (lf 4362543159) (lf 7896071249239915102252) (lf 4362543159) (lf 4362543159)) (node (lf 8523603999) (lf 1130533262130511942) (lf 8523603999) (lf 8523603999)) (node (lf 3260681) (lf 1098975077242667046) (lf 3260681) (lf 3260681))) (node (node (lf 99517413531813) (lf 9371657637358869921808) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 9371954894725486215220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 891803990382395400) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 9002947964452679057476) (lf 3506491) (lf 3506491))) (node (node (lf 15772016811) (lf 6715371534432717832222) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 138004682096648) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 1071953477733564428) (lf 140203773485231) (lf 140203773485231)) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 59926403964941) (lf 8264898036627138740254) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 137998104690700) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936173) (lf 936825693676175372) (lf 17248936173) (lf 17248936173))) (node (node (lf 11476770955) (lf 900827139132686376) (lf 11476770955) (lf 11476770955)) (node (lf 11879653521) (lf 9371720700947792756776) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 138000521805862) (lf 1744981) (lf 1744981)) (node (lf 140204310323415) (lf 130853695766550) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14026940557) (lf 1008906378532118582) (lf 14026940557) (lf 14026940557)) (node (lf 4362543145) (lf 8265042159511796252716) (lf 4362543145) (lf 4362543145)) (node (lf 14967038111) (lf 1130531063778312272) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 1062940778772758566) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 7527028265980833103888) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 107763951239176) (lf 7986798663) (lf 7986798663)) (node (lf 3473729) (lf 1153049061109858372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 756694357259911184) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 7527055295275178770462) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040730823) (lf 1130494775464869902) (lf 16040730823) (lf 16040730823)) (node (lf 17248886961) (lf 747675606019391502) (lf 17248886961) (lf 17248886961))) (node (node (lf 81000834017446539126980612) (lf 878307491996762156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 7379517376979811090472) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 138001864065092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 206716105818168) (lf 1108015258624950294) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 47830836371463) (lf 1008913531800387648) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 17248821457) (lf 1108015261108060268) (lf 17248821457) (lf 17248821457)) (node (lf 3391773) (lf 134152230699064) (lf 3391773) (lf 3391773))) (node (node (lf 96218610196615) (lf 7084333429808762830864) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512007) (lf 7896125303430559924288) (lf 13490512007) (lf 13490512007)) (node (lf 7047028777) (lf 1044942872669356040) (lf 7047028777) (lf 7047028777)) (node (lf 3162443) (lf 1153051260938453072) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 963859940119330832) (lf 13221798021) (lf 13221798021)) (node (lf 1360147563759878182) (lf 7822239229252087496734) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1712209) (lf 138004279394324) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 96766553161742) (lf 16577880243) (lf 16577880243))) (node (node (lf 25839664226315) (lf 918829992434565166) (lf 25839664226315) (lf 25839664226315)) (node (lf 134152566751396) (lf 9371864816135868874792) (lf 134152566751396) (lf 134152566751396)) (node (lf 123159665344712) (lf 17181925552) (lf 123159665344712) (lf 123159665344712)) (node (lf 141304358953183) (lf 140749300858916) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 157236471259150) (lf 1008918479804039244) (lf 157236471259150) (lf 157236471259150)) (node (lf 17114325167) (lf 8265060175009817395246) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 891789696731021320) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1108015262517346412) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 7527091316375616405520) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532530700077023300) (lf 7896161338824648720460) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742797) (lf 140753326931976) (lf 7315742797) (lf 7315742797)) (lf 3408225))) (node (node (node (lf 108862792384647) (lf 918823944785068062) (lf 108862792384647) (lf 108862792384647)) (node (lf 8781505959233624260750) (lf 8265060166213724373022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843409) (lf 138005084798998) (lf 1843409) (lf 1843409)) (node (lf 134706416615604) (lf 134152230699028) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745353871) (lf 954870335466537012) (lf 11745353871) (lf 11745353871)) (node (lf 135802505322663) (lf 7822230229749414133804) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 1130531062973005892) (lf 1663131) (lf 1663131)) (node (lf 3318163) (lf 1153035864822644772) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9371810779537410097204) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 108856348950536) (lf 15638241477) (lf 15638241477)) (node (lf 3277107) (lf 1108015258624950328) (lf 3277107) (lf 3277107))) (node (node (lf 1400875) (lf 7896125277042280857616) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 11812429832) (lf 1925323) (lf 1925323)) (node (lf 1648386740300103782) (lf 738667308461096972) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1351139264859291660) (lf 6715389548831227346974) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 121509793800333) (lf 138000521592844) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 8560172032700990390284) (lf 16040927441) (lf 16040927441))) (node (node (lf 13624500363) (lf 963862690173468712) (lf 13624500363) (lf 13624500363)) (node (lf 3691421747) (lf 7379481348182792060968) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304852) (lf 1130512369261789222) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1144050111280365782) (lf 134148203675670) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1204243) (lf 900825483422728227) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 8265060173910305767468) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 1130538760359821392) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 9002947947960004640806) (lf 3408145) (lf 3408145))) (node (node (lf 8412490009117514285188) (lf 6420241635954756255760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 7896125297933001785398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 130853695766536) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 1153055658179723332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 810727102260609040) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 9371729702649489375262) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040681671) (lf 1062934733740933134) (lf 16040681671) (lf 16040681671)) (node (lf 1153052362330144944) (lf 1044913185855029262) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 95117487743109) (lf 918841537910636588) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638464533) (lf 9371765736944066543656) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 138002669371472) (lf 16577650887) (lf 16577650887)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 10256777044239291965458) (lf 954873085252239432) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12953559221) (lf 7527091332868290822190) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130538762373087342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 936856486444400708) (lf 3522845) (lf 3522845))) (node (node (lf 127005875364007) (lf 8264925050528321617936) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 8265096213702441074752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 140750642249736) (lf 15638241481) (lf 15638241481)) (node (lf 3244369) (lf 9076861061328427384936) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 1008913528579162128) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 7379562407478526738462) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750363153) (lf 138005084798996) (lf 53331750363153) (lf 53331750363153)) (node (lf 958579) (lf 140749300678670) (lf 958579) (lf 958579))) (node (node (lf 25840603750407) (lf 1008913530592428078) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796967) (lf 9371954888128416448552) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 127553751547960) (lf 1810643) (lf 1810643)) (node (lf 9445881521099733975230) (lf 1062939679261130788) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302673) (lf 1008922871206674499) (lf 1302673) (lf 1302673)) (node (lf 21475369016) (lf 8265105211006091182126) (lf 21475369016) (lf 21475369016)) (node (lf 7315726437) (lf 1098955282677071880) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 140753998577782) (lf 3309863) (lf 3309863))) (node (node (lf 57728185999369) (lf 9371765723749927010320) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 9371954907919625748556) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 6124958620587021942796) (lf 7315497005) (lf 7315497005)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 954870333990141982) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 9371900839435329765406) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 1130494776941264932) (lf 15101206733) (lf 15101206733)) (node (lf 8523800691) (lf 140753863868436) (lf 8523800691) (lf 8523800691))) (node (node (lf 44531361898509) (lf 1008905283517022260) (lf 44531361898509) (lf 44531361898509)) (node (lf 135252212596902) (lf 7084369473998944649260) (lf 135252212596902) (lf 135252212596902)) (node (lf 123160135106764) (lf 1130537660042870852) (lf 123160135106764) (lf 123160135106764)) (node (lf 3449251) (lf 1153052357497307172) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 6641539514444890226704) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 9371846808334429126708) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 882795691481792520) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 140753863868472) (lf 3359031) (lf 3359031))) (node (node (lf 3154468875) (lf 8265096187314162008080) (lf 3154468875) (lf 3154468875)) (node (lf 59928551710733) (lf 138001863180296) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 9002749775282748817420) (lf 16040943791) (lf 16040943791)) (lf 3244399)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 7822194193255813709854) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040730801) (lf 9076734909961325903884) (lf 16040730801) (lf 16040730801))) (node (node (lf 3020005387) (lf 1008913530189774888) (lf 3020005387) (lf 3020005387)) (node (lf 12282405043) (lf 9371729708147047514152) (lf 12282405043) (lf 12282405043)) (node (lf 16443482325) (lf 1130533259983028262) (lf 16443482325) (lf 16443482325)) (node (lf 1144050110474928310) (lf 1062957271447273494) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 115460667555987) (lf 954868679756480547) (lf 115460667555987) (lf 115460667555987)) (node (lf 2056381) (lf 9371900847131911159852) (lf 2056381) (lf 2056381)) (node (lf 23623114832) (lf 1130533264412213352) (lf 23623114832) (lf 23623114832)) (node (lf 3277077) (lf 1153051258119880742) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 7379472327789397770256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 107756703383560) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 1153035867104346182) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 878307490117713936) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 7527082316872943042590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 137999715434516) (lf 16040648847) (lf 16040648847)) (node (lf 1153051262549885104) (lf 738668407972724750) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 774698310208405636) (lf 1008900880973791267) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363446580124630417428) (lf 9371810772940340330536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430150857) (lf 138004548419692) (lf 14430150857) (lf 14430150857)) (node (lf 3113068) (lf 882802294994272292) (lf 3113068) (lf 3113068))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 7896071250339426730030) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 140753998405750) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 1044943977013116998) (lf 3473695) (lf 3473695))) (node (node (lf 8486322021408760414342) (lf 7379508356586416799760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 9371954901322555981888) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1044949469739221000) (lf 7449976939) (lf 7449976939)) (node (lf 3408215) (lf 1153052362329145452) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617368583) (lf 774708756708950046) (lf 2617368583) (lf 2617368583)) (node (lf 96218744414351) (lf 8265006123018195828766) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791027728) (lf 16845766678) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 958549) (lf 9002947934765865107470) (lf 958549) (lf 958549))) (node (node (lf 9731956875) (lf 864790095440904244) (lf 9731956875) (lf 9731956875)) (node (lf 30239992635415) (lf 7527055302971760164908) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 138004682096696) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 8560172045895129923620) (lf 17249067201) (lf 17249067201))) (node (node (lf 1581201) (lf 1008923975214694486) (lf 1581201) (lf 1581201)) (node (lf 21475369016) (lf 7527091336166825705524) (lf 21475369016) (lf 21475369016)) (node (lf 7852630117) (lf 96766552817672) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 140750642249784) (lf 3375405) (lf 3375405))) (node (node (lf 128104984289447) (lf 7896071233846752313360) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 9371954913417183887446) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 1152999579327774732) (lf 15906676941) (lf 15906676941)) (lf 3260771))) (node (node (node (lf 9740205152082650513412) (lf 1144003926154002462) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460911) (lf 6420241649148895789096) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 137999715598372) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 1044925280483049494) (lf 7986667575) (lf 7986667575))) (node (node (lf 1225023080250851340) (lf 864791194952532022) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772813353) (lf 7379562415175108132908) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338079) (lf 1130517868967493702) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 882802295128490022) (lf 3178761) (lf 3178761))) (node (node (lf 55528357437477) (lf 7822131135164449013776) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412161093) (lf 9371900851529957670964) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 140748494503944) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 1153030369411907652) (lf 3359035) (lf 3359035))) (node (node (lf 11611234443) (lf 9371954874934276915216) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 138004279394312) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 1153012773467504652) (lf 17114718383) (lf 17114718383)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 89619861889040) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 6641611579735509680158) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 1130537656284774412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919761) (lf 1153051256375050252) (lf 17248919761) (lf 17248919761))) (node (node (lf 5167521805) (lf 878297596391964716) (lf 5167521805) (lf 5167521805)) (node (lf 16308953267) (lf 7527082322370501181480) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 140754334040102) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 1044949469739221014) (lf 7986815033) (lf 7986815033))) (node (node (lf 5704425477) (lf 963875879145463872) (lf 5704425477) (lf 5704425477)) (node (lf 2056383) (lf 7084360467899201519662) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 140754334580840) (lf 1843421) (lf 1843421)) (node (lf 3227927) (lf 114361021104184) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 8264916043329066860560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 7896107289032050409536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 134148203675656) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 1153055658313941062) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 954842291477176336) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 9371756724247253647390) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074081079438) (lf 16844783636) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986896947) (lf 747675607227482126) (lf 7986896947) (lf 7986896947))) (node (node (lf 918828891447050372) (lf 1144008874291871788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 9371846801737359360040) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239497) (lf 138005085290612) (lf 15101239497) (lf 15101239497)) (node (lf 210015244697710) (lf 1062946280089419812) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 19059081228) (lf 963882481382768716) (lf 19059081228) (lf 19059081228)) (node (lf 12819292335) (lf 8265042160611307880494) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 747674506507681800) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 1098992670099800144) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1062977062656868360) (lf 15906726059) (lf 15906726059)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 819741998096760862) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 8265042151815214858270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712333) (lf 138004279394326) (lf 1712333) (lf 1712333)) (node (lf 7852433461) (lf 9076861011850404134926) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671480971) (lf 918833285130903604) (lf 10671480971) (lf 10671480971)) (node (lf 11437512781245968695334) (lf 9371729710346070769708) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1728715) (lf 17181925432) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 8560226089090658467876) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 1144031961552699459) (lf 1335331) (lf 1335331)) (node (lf 17248559293) (lf 7527136372163099492404) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 140747017928712) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 140751447654456) (lf 3359023) (lf 3359023))) (node (node (lf 1044931881915957412) (lf 7822320286348798918672) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12175328511995280900106) (lf 16844505096) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1067481769849749676) (lf 738667307118805004) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309929))) (node (node (node (lf 2885787659) (lf 810740302842593320) (lf 2885787659) (lf 2885787659)) (node (lf 11879686313) (lf 7379472340983537303592) (lf 11879686313) (lf 11879686313)) (node (lf 16309215443) (lf 1130537657895387172) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 936839987327189014) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015053) (lf 963870386754863158) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655849) (lf 8265006130714777223212) (lf 3825655849) (lf 3825655849)) (node (lf 1843423) (lf 1130534361642156102) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 140749300875302) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 6346436645261274316816) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 7379562420672666271798) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 936839987327189000) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 9076734940747651481668) (lf 3522875) (lf 3522875))) (node (node (lf 8633859947400709554314) (lf 7084306415907579953182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 138005084798984) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718439) (lf 1098975075497836556) (lf 17114718439) (lf 17114718439)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p31361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e463c8880300be439a87fc78f0e37200438d50fd85a20682875c36d008a43aa87dc23b0bd143e61f0844080f7058c03d50f780a63992860c0510b12430287ac5b70ba11b7e40186df012a0032879c111026143c61279054a1b343643d050ef80a601da876c36f0ac601141e790eb88220e42200c40f080213a2874c50309d141661b7858f07a64162732ce6500ed3b7e2c1839c85cf0b94173832c9d773aec76f47d390061f4c29741b782d606da872c591079e159c2da4ebba1ca3aea873c79b211143963138ee6a11b058c028807b8b12423203cc079000201ea871c365006a0dea870c7270e65437e0b1858b034139960188e64a107058c168908300f14376007801f0ae212641c94217844a085c19650dba02e1e6a86cc7c30e9d435e3cc878ea1ab0e7483387daa1a7150433250d18e021e043d1839c87370d9c1cd50cf8c8215c42a54003809e04c40018076a19b00d403b50cb85ba42fa096c12d0f3f42e43cf50c980ee0bc63e186fe85df0bbc18c82f0a18f15942da505f82c2417a862c665053619a285fc163217d430e3a5870b8ff21c2a860c1630386067c8408076a17f15fc02d81a0a17b058c08882d1034242ee098874d21731fc439042cb83060b1e1658311058d42de7e98144a02b019480a50b58a1217d4365501d868e4072859c1690086062a858c4f720a519ae1f0843c8cd319ac2998668a15f028474f85cf041e42b6406875b8fee1d6a855c4430876023407441938aea064a854c085016d429e3208666a14b0cfc17450a38a9200aa850c7810fc11e664008799073905e60b08039041205e284cc6412131427e04280e8a13b021405d46978d561b62349c6930a761a5a0dcc16b0b3a06e2746c3391d19426e40e877f861a1e343bf47738ffe1dca84cc5950d8a1a4284bc231047207dc05c5095810a02e2849c1390171424623d864aa11f05b40fb802aa0ef014c83b508d85a60682845c01d0a9542262c5839d86ce0e72843c36700be0e7a842c16b0b32152a841c1a121031d1c37b507f8cb2195c4dd507d82d2152a83dc0750e7b1cf440186f8a0f3419c3d5507786ce0e7403a90758f32200437b5073878a0ee45f8507199b20abc627506f891a41b640587b18ffe1ec2403c54b0d5a191427446b18d621bb640386ed20d71f1c28947fd90161a9c377c6ef0ff90de61b28378a0d300e40208dd887330d9c1cc506790021e62832c4d509ce105a831c16102f1190e3568642a0c30d942a983bf06f1190e32184e8a0bf0abc2aa803d02f541760fa808b01d1416e283814c818314341a486d0817b02f400880c0a0a73a6c289503589da0dfc20b4ea38d56141434586ce9d3f173c35b4e9d8a2a3a6e1aa8e938f961f343c44e8d83ea09ac1314e83867a1b4273fc3e70d5e14242fd86d10636170a370c00d0dc21b7a730c5151c631b0c717c8130f8938b61a386d29c57159c1c64e278aaa05e2034c04f00d2014c74180f31d3618ac74e471986861b32034c0f300d201ac0278051009a012c7138e851cfe38b40b5859f20aa06d474f81d31cea3a341b7804b0d3e3a8c25783af079a3a4c8298e608dcf1b9c38c4e27809e01440268e2b1c4d1d162cd87449c57167c027804d009640d47179055085238aa717d0350b3e013c026804b049e18a4715ce2f1c560dbc34f8e3107a2416625783aea06b013c029804d2069415e287815ca0ab05ac2c981d70369087e0e9821f0515414e157809f00114146045825701d1413e14f832ca09b13b420d504b852e0baa369c6ab0da5412625484e8a08f0db40b480470055411623c84e8a0870af415f832ca08313b427447eb90021faa81fc32f02b940f62ba804707211e563e187949c4f10a471345278a4e057281dc8030e791d1632086948dd71bac3a240918272024281cc0eb02b938b6716824f1cfd40ce27583e108ba105a812c42920651cc68128730a06f178413146f58e621bd43e28514a06b3a0c2148e28a067109c13150318d5606e42cc859d0da540be0b581b8a05b195c815c6ed100e1ad2814c7c70a2d409e0738262a04b20543e25023995a10a4654502183ea098a80fd0110a29407635585090c061b4280dc16b0b3e06e2383c7f90e0d1c5e3f887168fcf1fe43f350198c82199280bc8030f2140562cf81b68f6b20543da50138e4e1f1a3acc8090eb140467ee87c68f731ed440a880480171bbc3dc400980160024000856106f205ec807c7950f861d0a806c3311fe9402e0a88baa8d9b1aac36650098f22200c3ee50078caa193c2e88fcf8a5e3f3c3f150058eda1ffc405500383ea097a800c6f1101d3ffe04985c51fe93ff62ca86909ff7204c4024ff99fba3fca7fbc16d02de0cb27fac1f504693fce32c86b49fe31e14393c8090e4d3fbe7f083509fdb05f4199822e9fd70dc41b984e89fd311d424744a588ea12927f3c2971fcb07d4199832c9fc70c0c32c83510d663f867ee87848e8f20043a347d1903a1e2e1a886f38de61e2a36ec6dd0fa214ba3b1c7f70ec51d7e40a875e9fbf060c0f04fdd9012201a7edc3551fb3051c7ebc7831fab20543984fd390361ce63e68738902720544094fd1866608c27e7c8010fa13f3640988150f053f2e1aa8fc9813a1cb63c4813d0de31bc43964fc7813a3f1609e80f70e4e20243874fc389ee05127e0c5c3064e13a27dfc3e70875) (ReplayFast.packedGroup 6 0x45fc70e8705231a460477581bb1b8a34a46938f6703863d1c78a916d00ca18a47cd83bb1f4946068c08dc4a0eb18a47c583c11f491c166e2802f20ea3e6c8c38e5f009a03b403986f90dee1c14384918d1b8a03b403e804d23223bac0df8f151e8e01947709054a323371401781bb0ad2063c10080a707d6463c7c583f31f4a18a47a3518f879e0e428c3cdc5231e461c7d7518f80c606ec6e281c71e2a3d1c12791898b3e06d283acdc520ea397c8c4918d9f5e462e0e78f66a31337148c3cf4721e2461678a81c31ecd41d601780ed20e945fe6e2917f23073bac8c0c1c91ecd41d60269074a2ff3d9c0dd8dc5039e3d1c7d7822122e541d676f907500e545f638180a6a1b70fac1ce90db06f145ee01f82af02f545e602d82d1034145de14b833f05d945d61998ff4a2e715a40c7517188f243a28b7c4ed1d9545b62c98569036e06d40c88ee3031d45ae2ba8190a2d3426c35f51678aea063a8b2c221031d458e28190f8a2c318547dd47418e2e1d028afc221016d45761d883cd22463e2a3b8c57f038e067a20fc77105c1106620c84d1083d456e2cf80dd036945662ed8630a2af447c1f084cd0875096e12d8599205d1fe612d87f8a187430c713515586820bb28a9c4830c8e045a095c111025545461b0815ca29f1f1428940878b7e021a8a6c33706c514a601d83f30a51452e3ad87688f5b144c3b587c68a53114c3d687ab202e419c2945149852e0b028a3c59d0369424614f9090a28b205c361514383fa152a8a0c263064207ec0158117227f135c26f8440a27b1374273843ca277142c0a651398b82021e04381fea26f0fc4830513587c21052899c343065944c6393813aa25f15b41ca47e180b61f82896c1250dc144ae3208ebaa2530f8481a4e278076389a893c55d06f51b8e28583410299034e37180d29f830b447e051258b1e4412371c70b0dc5447e1f08416a2371ebc3c9510180fa1b8287ec56d1d9543ae1508116a1bf14340a650d987ca0242867c3f306f114a62948378a18740248915083a246154c01f87dd202e0dea818d07908ad3f0683490d92169389e1f99060902b192c2a5480989ae137c21e480387d200aa400c0d32186067a3ffc2510ff316640da47cd899a1f323fbc4ff0cd51fc638b800c8fb3167c1d747d78b220eba3eac0cd0dc11f36268843c8f97070c84147c382d640c23e0c6af1f811efe1b690ea8f7b0db486747bb80be44023c6c1611c4d05ee0b0817a86fb0d941be41a382c6068a0cec16303390e7e1b3839e833f058c0cf43a186ce0e82397c78d0e5d1c4e3c687128ef31f343bc47818f9a1f2a3aac7810ea907ce3c081f28dd31e0437447018f021c023d0c7c30f411c8e3e187228f531fdc3d447a58fee1e923a9c7f70ea51c463fb87108edb1ffc3b6476b90121daa3b3c8090ecd1dee40a877a8edf20543b746e58fe21b923d7c7f90f5d1c16401870487bf20041ef476590021d9236dc8010db514be3ec852e8f4f1f5c297477d8faa14ba265c7c109951dee3dd84ca8ef31efc265476b8f7a132a1efc7a707bd0c363be830c8ed31dec18647678ef20c3214ac76905291d963b282948eab1dac14a46e58ece0a520f9c75503e50036372800c8dc71b8c00646db8db60032374c6e900193b7e02c8edea16b017c86f419382d2064a848c6ad212105e62ad8178a1131aac85a506980be422201ec03d20d1416e09a905aa0bf072c82f4e838d563a0a715c36d1c5541460309050822f04dc08b464b8d5a192a0ffc16d03fd1b2e35586ca8d9f1aac36746d18d561b420dac16b036906ce0b581b2832305a40c8418d82d206320c7c169031d06c60b581b0871f0db41c7439586da0e522e1c6af0b850ebe1b783ae854705bc151448586e612120c5c1690315053609a814c87230db41c8438d86da0e3287bc509221d43c603090f09d470d0c75140c18d56030280dc065203540f61b6903ca1d7101c1c8423986420c6c175423384660c4c11c50bf89a211027f3c5f90c613b9e03e80d29dcb15b48754ee3867e3f9a3a8c7810ea11f860e287e09d970f8420d4ebb8b2a446a6b8c4df09651bfe75d8d710dfe073c7654ee18476034a76ec50b1dab0f8421d46ff9d9635c437f83b11d760f0c76a83bd1dba0db475d86a10d3e3b8c77290dd095e166c1d74eaf820203a273ac14102b939967f8834e8dff3aec87b86ff095e3b9434f8eca86f70d941bd46ff8dfe39d46b846ff9d961bfc7328d709ceb013c73a41a182c6068237fd0f70dfe39d23f0c1630afe43f237fc6ff0f861d3c38087810fc20dbc75d869f1dca166c88f8ee7059a3b8485f857b1d5e01941d783cd1daa448e2a985a8a1ef43dc76e4ee79d761a847718ee70c82446e362868ea1ef35c4029911b0f021c0487b512181da01d288fcebb0d421a543208ee2a23b15ac80c511b8f463aec88cc57d0739445e0188076a22b03840155113811213a2888c57d21a9428638090a10b51443e3018e2ca21b10d427450bd80b642f2730c4f51cc1442e19b82ec8fcb200c3f2444387c213a221fc43f09b2110a884c0d30e13200438450bb8bce1fbe3fc87ee8eef014c08882dd093e42ec86f4721902a1ddc18646fd8e421fc437e510786660b22882c6410d1d14a6294839ca2071c043c087a30735440616890dea02b05ac80a50e7866208ba1c9c36d0725)) (q (ReplayFast.packedGroup 6 0x1c4c3e75219828e1cc63988512a41709d4905521790263f548ee81470bc2030c22252158a0635c4222521388be43e2908c09d02793e4e27a84f714b136de7bc8db7076e3e4a907c3c1077e370a906cf811b5e0f147c3520b834a0982904c0d9075610fa903c5df0c61481686282c084cb069c0ed426184ca0c6c130520381ba17e413c8262a403018c1d751ffa03e3a7a8fec6d523e717dc8f951fb8d160bb25aac30305fa2d528fcc6691e9947de0d282398472097a8fac3430d2947ce1a386d0a3e30d448f7cfcd0d8147b62f081950672097a8f5c75f048947a62ce81b2a15f07a485751e78902045a8f2c3ab0cd5478e03081b0a3c307a40cb8246a3bf405421f51dd89fa1b0a8edc2a70e413a0e2828e82a3b315bc0c7509b8cea0a3c84d86c08ffb1ff435a5037818640da8ebc7210eae08320c6c56f031947560cb8244a3a70a3c17c82b8a3a312bc1d751cf89ea1ea28e6c1e9041d472e2e786b88577197c15d51c988d217e406e8440875b0eb421f409187d2035c04851c7835a42928e2c6830d12470e2ec85d50a95470627c9196a37f193435a51bd90223eba8ddc65f0d6946e60be8299058146c605791b0a36f07d413680dd236b180c1a38262a36705f416051b1815200aa8d7c17d03b546b614b82c489b3136420d51ab8ada0e4a3bcc779101d46a67f786b4a34f19b417751a589fa1ea28d1c3511fc33f8435b44a589f604a433b84a485770aec35a414989f604a433b814905c21dce3b98734a34306cc80d85ff087d467e2cc81b29f6b05c47da519d88fa045a8cdc1bf1df51ece39787b2a32f19cc3605195845e46162b78190a2c3171435b515d82fa0b0a896c3a90a95449e32682c4a243065c16f510980c200aa5b5c6570cb22daa850d0ad041941de3608fd3028d40162ca868e8577401415d50439ff2205a7ddc4c909193ee619082309f6b024c1194faf8cae1ad27d2c49309d13e6e33f86c08f5319d43604211855608421fcc7a907f13e2e377880a8f531ea43954f678ae606327a3c66d05d93c560d2825c9cfb15a40c64d7d831a062c298800f0369359e2d38dc29acb39f46b3805f00ba35926b3ce7d1afa016c6b34e7d809e01440298e7c9dd745ec39e807884b7018412d47718aaa00cc37c86f720761d1c3c6817b0ee207a43b4406980d201da3b4c57f00a21dc40d0828f04921d8c3b44ee18916449a76fc0110116410c0c847f980c21fe23eac4270835103e022840f07210676021818e82571bdc38d87470df2058c8bc82d1022214ac0ce87d502551c167a391610e093a9e3c183549cdb15d476f4e5f83aa064270ec1b51dc606da3dbc7b709413716022838e9a4f15d402383948e1300bc83b452d83fe0cb21cdc5c103fd034603986f90dee419c384839d07360344296912c8e0b1c147534741805e0134890406980d201e2382cd271b8a1d0470e802f0e0a013c03b8e6d1dd637140278d270e8238747da8fbb1f5e15ec38286f905e2405c3ef8e5f1f4a46146948e271f3615342a88f8b1f72011c8ae84990725397e72f8f469dbf011c1c94e5f8dee1c2483387471cda3bac6e2804f1a4e1d0470e87051f6a3d9c72f8edf00fa03b482a8f9b1e2a46542cf81d31dc206d27b3c6f720ce349c7da8fbb1f5e15ec214839d1f3539b66e2804f1a4e1d0470e8fb51f763ebc2bd87050aaa34a47d28e6d1f3643443828d271b8a1d0470e804f005e01da694c02f0af603cc6944e6d9b8a1d0470e8f671f763ebc2aa8dc5009e349c3a08e1d005e3ed42bd87051a53428403a4d279f763ebc7538d271dd615547364d279b8a0ec47dd8faf078a3e941de8f9b07863e2c6948d270aea40f402383fb08060e4c248842509d139b63a08e1d1f763ebc6e283c51f4a0ef47cd9109005e1c1402780711b8a3eec7d783c31f160ef47cd83c51f4a0ec43a08e1d005e1c146948d270df21bdc81d874702f646548cb8e6d233310848244e6d880612541c685711cda0ad47dc51959f763ebc7da8dc500ca018c8ca51979b8a3eec7d783bd1f360f147d283b11f6a1f6421491959e2a466c72f5049895a4122884cdc51ecf03b488447419f763ebc3828dc51ece0ec41e283bd07863e947cd8f8b008a101c3df903d071e15342b88eeb090e3ee40198e6d1d4e0ad4088874102f53d9e6e28f67009e3a9a7b3cfbb1f5e46547758555232e1c146e280770df240ec0bd8f67055e39b28cad1970e0a37148ca8e5f009a01dc8ca8e5f23323d1a8cac0fd008646528cccdc5009a010c7dd8faf1f6a1bdc3a391991e2a466e12187708f7f0f2c3df51999f763ebc11081d3031e15cc7b386a11f71465e6e280311cd9465685482211e8d3eee7dd8f468f331e6439d51938ace0f5c3dfc0450f7d45b60ea916ca323159c8c7510d8862443237dc7af0df5157e158855ea31b15841bc50558b0a00bc07690548abf157c0bd518b876e0e72867c561219d461e2c19185805e03cc83b43e387c6170a8c1c29705d946061f98101130d1d063a08122a2ff0b4455350758b0a01440789055848601d4840819e9f77189c7dd47059b8a1c148bf8faf20ea415470e8043230541d60078013002237147a390751b8a411c8c150559e8e45fc7d7802d001e371482a9184a21310a472f50559b8a43c482a8e5f0476013403e80ed00e6442437b517fa3163712382cfb51b8a) (ReplayFast.packedGroup 6 0x121e7c3cf20d233ea4bfcbf9005e03cc0688c2f0782433c65a879721e21c0464a8051037e01d2295ca8112fd03465fc80c3088e139c04984dd0a56034401c825180ca10f2068c0c3088e139c26e844119a614ac01780ef00fa024c8c780d10376074c0eb874118fa345437c903b20be3122068c251009a462467d8c6106ce0342295cc950a5620060e18cd28a57325402680ef00fa024c4008d21231e1d04840852aa31f111c27384d508360eec1e283c119f634546748567231e003c30880048a5701f40268c9518c2058c01787410df2493c0d0852b0dc20444624524f85a2334a400c2430b0a2002540c09d1501493627e8146a237446c1bc524b8b360eba924c54f038e16a2923c4e709ba10ec8c4c065231149161e28555039a34a2921c13502b948f606c810ca30f0eec8c35237992a318467d8cd31a12162c1dd87ca8a4f04d429347f18fe2048a36fc039181a1b7c61480ed17cd1b7e025806300c22f9c6548c8518aa162c0b18367005e30ec6508111038645e436f8748a1af0dbc21d50c393ba02944cb497f930e02944bf50a38bf2097a83bc327063a04e409a80e9086e097a662c4fd20ed156e1ea855a981300cc0178c088ed31be4038455b89320e32034c02f00d111b62de908480bf15b43b4403980be32c401c902517cd00e602f8cb100721ddc236802d181a00142ad83b117ce0f0c1e283bd194a32b46548047080a31c41c690c302f61d0c17892368ab7017c6588039005a30340028be700d2156c65047778aa61554652804718e1156e37c903b202e00b42ad8ca50aa60dec24387770d3e33023bbc6a1223a32f22adc04718e2417c61d446d807200142b6856f009100e609b813908da00ac29a8139026e11b4015836f195200e402f8cb1000a1ddc65283b517ce014c2be8553181a00ec2ad848721ae0dea2adc03900be32c40028777194a04e409b846d00562f9c6628c0d0cca32f42ad9025839e32822adc36f19520ed45f3803b1876156c770446d800a00e43bb8ca500be32c46068327062a05a4117846d07862f9a236ccb102d231c40b58c850382077c442887b013a0294413846d1111331609b81390a8e428a3bbc56d07aa1da620283908073017c6588c0d000a04dc09c8cad0eee00ac0b4816b18e2321401c85550afe070466290250b521f743ed87df20761d1c178906302f6080c86191ab079a2f9c65491870e821da2861c49918760ad465e5025878a2f9a662ccad181a3294597c3bf21851dde656805f1962303427384d506da0dbc6528417077e0fcc1ee892a8e7f072403b47079942164c0e18c848c7314e42ef455b8f2e1c04034405f800a1864662400580be2cbc652804718e22f9c00281c91941001602f8cb5181a2cbc652804718e208245f3802d02f21cfc3a1870705e2156c6588639195a0fd407983c5014e001403a4639996231c40bc874305e22f9c91b8ca9077a40922adc04718e232d460681790e860bc461d8be7005a005400b8639246e156c65485930b1e3214660877718a918e61ec8c0d196a31c41048c3b062a0c9c11a84e709aa0c8c20d8cad1c560fd424c8cbd05920ad4572455b8ace31c465a81790e860bc439d855b02c248dc654860f06ce32d427384dd09aa138c3e08cb90a9616dc2c18638a46f10a462a8c2901da4902812d23d02f12cbe6068cb500be0c54193823509ce13541ba855907ee107491b820918e22f9c016924524860c9c18e832307860edc1e08cb1195232b473e842720b210a40ea9025197233041798c291942321412182d3165d49165f383150646060c92383c3076e32c46548591248a0b12923cbe7005a490e1bc87970e0202740399239809e315291bc4d509ce0dd420e8c0d196a0fdc2ac805f005a0c54193823524862f9c91b8ca124722b940c18a81039e070c6588c850b26491458183790f2e1c041e983db195232b402980f300e549161d890c6a47330ec91c812116062c2c1e183b7097232c43eb8ca8a46f30ec1ba84d509c632f424d9236a4870dd4024805ea483013c038523f87ee0f0c1bc523d8e860bc4034523b80a601c291cc12109862c2a91bc48b161518e631c86dc915b13dc90c489f809e43ca3eac4af05d9017e91b805e87af0dbc222405f80be0c54193823509ce04dc18e84d5027204d465a8c0d197231c41eb8209083610741b6802b02d6097c642889f048630a423080e880bf0c54193823509ce04dc26a8139196a303491b8c7104120f5c20d841d06da00ac0b58537190a22b40dd87d502f232a439d858b00be1d1c0cf813510ae10b42308c29019620a2456c16b190a21ec0e0860f19610f5e6388209026e04e445683f507ee32b4652836d005605ac29b8c8507220f5c5f381df037e21ea91bcc0d196a0c54193823509ce04dc26a813902d2411c91c802b083a32940dd836f07ee156401d8ca9115e027491d83790f2e2f9c3809236a4770edc5f35239826e04e40c781690a6a00aa456c137027222b4457802a8fab139c26a92390faa0e4291cc3cf03bd48de0298074913f04dc09c889f113a00aa91ac0a5027948ce0d281e2a463174c2eb854aa45f13d43b5522d83f6098a915c36d06e21052914c4f5244f473c912ce2f0a25488e27984f51769488613a81a5214a078c190860d04bd487e908921da026144a90dd21120261452389c51701ee))) (q (q (ReplayFast.packedGroup 6 0x1342058005194a32b42b687be8817013402f80d1000a04e4208800f009632b42058a81017e03ac100822d0eed104602687090e821044026870906de017c0688327063a097c6428cad197201443c6804303be0f442148be3151d1e36002840b01a204dc09c8a81005602fc075816904021dde4008c7088231c2402f804d08221d062138cac88230dbc68a8043064e0c74208826303ca4622208c3972045013602f87090f3201340228411008603446388ca50eee30ec7758ca08823034400280eb01e232946148437197215ec89187dd202e40ec2088741017901363cc870906de017c06880051a2a1e3460d804d17f2302403a4bf9826e04e40258051005605a4636404d80be1e643c68c1b0e120dbc68a80d102e2077c6088075009a2fe260dc005027203ac05b8741201e10425fccbf900e930460028c098df2405c2084bf9826e04e402580510056309407e88268f1b1c241b78d150f32017c0688139017e424c10080eb17f21e343a182f100ea014402680fd18492fe60028139017e08b4638479980be0f3c002470980be034400281391952014c2be8709079e01d437c82f1202e40ec3ef8741082202fc3bb85a888230fac2058411195a4184652474181a20014100822d0f1a31c21e7c139079d1c260298005027203ac384802d006a02e42088ca48e1303ac068800502721c2405c8a81016e0fac2088cad040208b4652906118e21e5c375878c8e1303ac2be80d1008631c43848045194a1ddc2be90da8e1302f410087990f191c1e10080be879f00b401a8033194a31c4208822d017d017e02f8ca90072012c36f80d119620ef42be87090afa0ef486883cf18210f2e2a9837880bf1d0401c80650e0e018c00780d1000a109c02f8bf91909017e1e5805e97f332e4604803900961b7c5f5874f05e201d45faccb1078632925f5c585033e2f8e1218c288e0f00e40318065009603440028741084e1c1c65c8ca5190a30a46588c0d07864152383c3cb0e0d1d0601c806300ca00740688005190a30a46588c0d18aa32b42bf802f078a41d43a08cb90df21bdc17885bd0b2e405c3a387df1c4e432c6528cc10f7a32f45f0c5510b511c1e202903c81a300140688be70e0e25fe8128cb08e0f2f9c38381bb0ac6139c26e86050b6a186c1e9843a902b010c5fc40d1800a06ec311861d12fe2054068497f985e2fd45f181c517d50346273862317c206ec068800f09ba25fa5f0cc1b17d62f8430e8bf49837306c30e8c749837187460d4c618d160bca617cc2f18c131d666781cd18e9306e0e78c1a98c3333c0e38c889893167c80a80650faa0eba617c1cf038632425f0c1cb039e2f8260dcbf5039231e25fcc56f045a063a540c40b2125034611191d8800b32d40028d09026a042c068473d813a22722adc73d20bd09562b8855a82570c9c18a8139017202f4021823081a3148c0ae83611a5500166698a8106da001460d804519d2345464a8bf919f60954617804d01e2034463e803318c2312409580709a2b04dc09c816b00ca00aa540ca8119d3095426e84e7088e10f2540c0d118fa33a42b08a8101d62fe41e08cfb18923bac6694cfb837609540688c7d088e139c26e81bf196a3254032897e9503111c26a84e7082a33a412a8c2f01a231f40028c1b064e0c5426e825121260804118800f17f203c41e0804d100206ec0df8c9512ff1ffc22048018ac2010483d906284ab20040028c1b196a03fc0688c7d088e09545fc8061192a06fc67d8bf9077631847e08cd284ab139c26e8139026a03a412a843a9003001460d8447196a03fc1288139026a018c13780e884a3139c26a8139017a02dc022841481a3001460d844709ce04dc26a813900860344823825081a3034422384e709ba10f40028c1b008604e465a80ff22bd1f2e061843c84a3105412880be81a3018c5fc804b000a306c22380d1100209461108cb481a330bc0788c6104a2034464a897f1a2a15fc3e58cd292ff076465a425181a232540028c1b00860ec4128804b17f20eec1e283c119f634546748c6100c643746178c4901e200c44bf81bb248204ac669497f8ad20c5419182c5032109460028c1b008605a409b8139208e00ac1b78ce9076633ea068c44709ce1374068806104a1200602184e709aa04e405f916708290f3e0e7807881a3001460d804302d2111c273813709ba04e4015836f087a001460d81390086111c26a84e7026e411c20a80fd21250016223809301a230bc1e7897f10023254030800503a620524bfc3cf17f2111c27384d50126106c1d883c1207a33a2400cbf910020f3c5fc80f301a230bc22384e709aa024c20d8137027225fc68a8a81000a411c0ec918119d12a06028819500c648da4bfcbf901e600bc02880750df2405c1e7844709ce1354049841b1c4e33a481e87718986349a1e7cbf9005e03cc0688c7d079e34541e281cd0aaa25fc64a80511a521dc403a497f81a230bc0498139026a0184002824f1d5d205612780610ffe491a1e7c0d1185e024c1e78c9521e2018401c43cf98fa25fc6748815064e024c18a823717f206fc1e748158ace0db45fc844709ce1354049841b09ba0c8c27183b10776463c1c88e2b19f61f0400780150b22416424c8814879f2fe40288567005e03cc0688c2f088e139c26a8093083601d437b9067079e0e44861800f0202) (ReplayFast.packedGroup 6 0x30466792a71672065c77a8f090c42189c7838f050a9e16dc2bd85e70fda1f943e985d10c9e2fd4967d0010d6949d63ad872aa4df17149375129a52e494c8ad912924e94b3619986350c5a088c160527582ba49d48b883550f0a1c9c3c1876f0ebe4acc19985f524ae19b428692cd24c64b1c964819722420c2c12280c315014b361aa878508c60f8421d859b07461a5414d8d2aa4eb0d543c28727242249d2959c30725654b2e890830b04894b265fa8b90a58f2fd45a352c588d64562961c18721294b068e18e2d0a9549de7e59276919f22f42a581e9119d4afe11b8621045d44a623192ab06aa1e14393921122514af61aa8d2b0f094aee6958732a5730d540f491eba3d61e0a894c3550f0a1c9c7ee91fb027a3ebc587809322522c5295bc665058949d657a82fd098649d295ac26f03ea400c2ce917124e14ace17e8aaca5633fc41aa52af89da4972956cfd706a948ce13a92329c5b16bc31845fd852e17dc1a386ab04de07d47f2900309aa137402686df02d638b42e2812b08c617cc91585fd24a94aae14b83550f0a0ccc69552a981be00aa953c7c3254b018454052a386aa1e14950cfdd0e4e458494ed29d253f0c84695529da48208d294dc2971a554a6617e8a4aa52f333c0ae529582d6152a6fec32106260c9c6fe529386420c4c16143d786e20f5a948d27106420c4c162528f8536192a45ec8b9117a152a946c3e70b854a2e14c802aa513091416b8142981b30349085287a4221cbc4088faf09862eba942c5cf0d6e4a0e40786f124694a061f08beaa4ff193416452558d12495293ec6450d2949ee04992798e4e04f2938c25f24e2098a8a1c59b0d2944e6908927484a31354273825108353cf61a386ab0d121a0c6fecff722860cb2047d13903fe023c20d4d8f9e7a363c0798dfca4ef48dc5875275962a49ce7f78faea4e301840db4fc99f922a1273fc5f50a120d0c8e286d285c717d423185091246249c73f90890da218b433683430b5e16ac5c3854b032e1a045d984fb0252051c3b982e2a4df1934359526d868e4082935c29b065949a60658146a4cf14cc2988694a19f433c1645265865a3fdc0fc854aa1af0dc486b526397ea2b12930c6450a95497e1858246a4bb0dfc20a525b811607fa92cc1870465495e28683490da54956341854aa4a72d941aa87851fba3ebc2618b749fc33f841aa525183f20f8a927c45b08313f267e48356a49317dc923c5b304ea18c2920c093027948e627d8146a46f0d4c3c291fb8e4e2fd28c7c45b2069463622d8eca8bfb17f41f1518b9d5e3a7a8c0c27f02fa31d4160517b8f0a0d528b8c5b3211545960219164a2cf0a5c63e515f8252457627d8144a2b7456c32b84c317a9456e5db91559d5e1ad2884c2971a4143f63939210a1db024c76550df830a0792617c27f185d436e9088b1ca1a33f7435b50cf864208da864c5ed0be2152a861c29722a9422e13f908182fa079283dc503088117ce199826f031207d411845ef8bde17cc2a54edf82723b7a694c3c51a5114a61d98528a0ef15fc9244cb587c232d2831c053231541561a191faa04b00c49205023866645727cdc06522b51d960b38764852b059c14a475582ce1d52372c1670dc907ce0b281f287bf0da41ef4f1589fa1b02674c4ff19d1306e2758c1a808301048c64ee1807e3b8272fc5691cbd333e2858cce9a2b0dbc68a4eeb808e459a3ecc0650fb1064e02381929dcf0d4c7f892349d5f2044717c6f306a934ae7ee91270d6934860d290a49a1313e47cd4cfb89be126a674c3e108ba1102669c4fd1faa204c0a282d50d81333e1a280e7029932f621d84e90b3612c41d74cb989ea144a65ad0fd082d32c614c8c6c995b036c5404ca989e6144a16cc8130d7e0b643904ca585f60d5a3f8c07d006e1fc264ac0c3028d32462898c899c5e1b02642c33f1e291b3e28683490d9d31f61a082e898f317d40604c7586420c440be823098db097c1318085221131561998c3b9f720b0a617c33302fa3ee48ae4c2986360c3c13f8c258bb608d260dc3e108ba106a608c13d181b1cbc40886b6837301840dc4c0989762e7a5f5cbeb08811bd637a814697f3117c7654bf5813e04f25f5d09f00c610ea5f1c3470bee1b32540c34921bd10361ff840d09d1200603283cd095e1f623dfc56f0456063a3ccc2cd05a20b5471e8e4d0b3a06da3c6c4ed07c245c23bbc58f0b69102e09b813908151d2e25786928e0f166c8e8404d809a2f9a2b0c5610e0d1d06176901a8e0f0104383470b8bb602e21e7c06320ed034600f908a809b01341e780d109ce137421d860500091c1e1bc900f20c50f3e002861b009903461e7870700c630a41b787411a2a3214028804d01a200143028cb917d6090c3a5870b0eee1b7c7738c0c8eef43b43bb8ca4879f1c1c0318c2906de1d0468a8c8500a2013406880050c0a32e482a8beb181a1d3c1e782f120ea01d465680eb15011c1e1b787411a2a3214028804d01a2001409b8139007200ac1e790ed02d2329463885610eee01dc37c90172076463483183eb0e0d1d060268005001e00e40228ca50e821dde1e0861b19591d0600780391876010c6388045194a00b40688ca12472017e02f8709a1921d0a208c5611dd5017e2b0917a809b001402f804d07623b945fa404d809a32c2205c169008600aa026c05f0e12)) (q (ReplayFast.packedGroup 6 0x8f6169823d22d1025681c827f012a030614b932718f9025613f9323261e09fc55a8b39170e4c3c0cb80c1176e04d44918927066602540c3821524de0a64995526f8a1649ba04ad32d06660b04491892706660c8414c92bf012604f4392872f1026204468491bf176617f404a532d9e1a360c0e48eb281834c3c15280eb0d7603045d0806f05fe35ea995c11709c20cb286dc09321b54ca636c82ff1e194c9e176859d036a4c96030913aa647478c89d53218d8234ac40b531f8bc21b4298ec0eb1dc63c0409c804d0dbe00ac2e280b502554c6e19b82e8a6330a5c1745317818617e413153159dfe478c7275313a33e47a43665311829a0d8a987c34d00b5409e13781f5204d17ce2ec85f2a04f0d14813530d8a060d0c34592fea6170d0c96d5305a33e4c12984c3f50d6d4c1e0f885e3048d4c1680d91e3087d4c0e6bb81c11b8549fe93f86b4a6031a2c36952ff8bea1b4a97ec75b0e6d4bee50d82d715b9409e2fc9026a5af178496b50ed88be43b2898d1310f094be670180ed1c9d4bde87082d6a5eb3c2435f43e38ba60f8a979ceeb058d46360be827f046518062ed82328b7f0f8420e918d1cd907fe2df81fe875b18040158f07075907f60fe928c8b870f9c2fd85c2a5e3032c0cd52efa5622fd2976d0e117e94bae27d8fdaa5d3195454a52e783060b02972ca8102b94b8e1a4850d254d4b86199823725bf0c8416045e78bce1cea96ed0e508314b6e2fa92a8a5b3069463e47eb8a12484a2f3c7eb0bcd4b5e0619212a5ab04f42ed845f09da43b2969c5090bea2faa968ca950196281a748ce9115e932c618c832119613d1e7a38f14a56b142c2fc92b4a45b48b401552cd85324672965c20b02e20b1a95ac0e724254a960b7928aa51309bc0fa83470bee2f8c938859d200549de137813d17ea024c5e785db22e947ee5568cd3140d40de8ee90372499456e7ee9160a22b024c60850dba00204f226ccfdd0e4e04f435b80930b8a45d202dc0eb00b605720c2c4cd09b1016e667805a829b0c641604095a342416a02dc09500b6445486d83550f0a1c9c92983550f063f5416b87850e4e4a1c1aa878310260a5c1a08c7d032a05ac176866d0b3a1b0435f84f109f217840a680c300c24ae40da8b190d0a061286dc3550f0a1c9c86d5115a556016a803c6af03f20cb20cdcfd50ebe4a24390405b80b60d543c287270336494a7b6c50324253a468d28a1a8337016c1aa87850e4e1e0c7ea809521b6066c94382d789fa49a20cdc05b06aa1e14393809521b6066c061850b05ad0b6616c824685af0d543c2872722721e0c40982fd0cea1afc2f0921324ed066e02d809506aa1e1439390db22721e0c3b7875f0db20bf40cd86751e121c8412282d71d2107ce18c830f058901fe0658a7480b740e41aa87851fba016c0618333237e0b1418c913a80b7016c1aa833304021e1488a87271fba04f45fa86b50d6e01fc2ab81f280b70d543c28fdd200e0ccc04a8f6d00b5401e199827f02fa456a02dc3550f0a3f741998b99222a3ebc35b8bd500b619dc25c8bd69edb0d5436c92b31caa3cac8f18f0d1eda08fc88a4f6d8f0a3f743c188131eda1afc30886b50d363d8a7e4d2010881233e19082c484974ac409d40958bea02520cdc3550f061e143af87271fba47ec12582492272058c0cd81e903e222ec35a90070d6d025604a8fc9052e415446783550f0a4a943939252a553142436852a58f061e147ea87272549233e14b925718fa1a24341819502d62a0417180c3030a3f2c56e4185a5720d543c187850ebe3f7469591fb048a1ad435b8313161e19342e283e3058e06144674fc9812a40e4199829724ae1a248d982e2812b03ac04a8fc902b94a96943839924222c62943d21114353f2628683491f92030c0a64fc986aa1e1439391391f92494e9088adca273484457a4fc9a4ae0d543c1866d0fd20d543c28fdd0e4e0bf489c8fc90d6a193416582c702d2494c22f9276a4a70d2428690d724a64674937d1a10299494e14c8a812343038c954515b85820b1c9378c74a25304a427d8cbd869e3f5c0a247e98ede1d7c0cb82fb2595195650383991595025604a903881372fd45334095a4ae0d543c28fdd0136025435b409b86aa1e147ee87270cda1adc2e2809b25923ebc09e845f07c22e54049904c83df484c1f080e31979026e1aa912900b707bc0f8830b02ca17143c28fdd0e4e1e0c3b782010d6a04ec09e8bf50c9a155c04d8c2f0ba24acc3f182e122420b7c02d8111112a1b6a04ac7851fba1c9c19982010d6a04f45fa91150caa02540f9c5b903e61fa42e8512986aa0ccc88ac7850f0634ac14687209e130c2c11f82de9e0f039488a4f01826e0a647f247f3a59e04ea3e9c29b0c82408a2fec187058d169672391e31de9030689480c1250e2bfa060d12924a6456c199917101820a5c1a185fd20aa2ce45d985090bea1b4c3448d2b0e660b8c52b8399819648e2171cc7d254a06d2060d12924a6456c1cc9171156a0b8c0608a56873317d41a392b521ed0b8e5c39171156a0bfc2318b390196065c3f28ef50732189c30e82e2873345c455a82ff0bea3c2423185091e0a15ec2d283990b6e3c1c31086d106324b321ccc92512420ec42f387ed0fe61f4c3d0829302922ecc1cc83a31e011f968f191a081832e1c17f85f50a12080449289210692) (ReplayFast.packedGroup 6 0x6c46508dcf8dae4b6a650cca11ba2373c72685c52335373e7209139032e38fc6e786291c85466e56e9253013a1cac3ad82129ab303cc6ac5139a2722e6497b8a4a83372a14503921103d2066c3924e43832e390c0e78d549c83032c9438a1b0e5602740f4875b0415373e6e78e4101e6355271ec0eb066e0cec0d880e906b232826e8cacf155a281c968933a994338f46508a9515ba02746fc81c31a81328671e8ca1032e2a14968809d1ba132865568a4b01963282726cadd24a61cbc40891cb1c9a2d1a743c58d1d0d40e60fa826904613ca684f800f212901fe03f8ebd2336363203fc07f038e07347554f1d87524b1a78dc321057a08c203fcd6b038235e2036c06d00fe0ce41a29038847f17848ee407f80da01fc19e8349207101fe0368319066646cc11f930f00fe2edc0368ab50db240e41a08b8723d20bfc33a8f70984b19cc662423f847e05f40368333029908fe987807f167201b455a823f068230945c34e4d88be1062612c197265108fe81c807f80da0c6419991b300da0cdc03f901b032a3c6c19981b3233e47a48f181b10b26006400783370676309418d835b047d30965998aad1496032c78e423f8c5e176c31a80eb017208fc7268f1d140e2b3c97b8c249c9b4b44065846314ce297c04f806f1a8108fe5a98a2d1e5213f43928fd5028a04a4726407f9e3646bc78d806d06760cdc18d833300fe2ccc5258b9905ae1ccc393813d047e4b2298ac5db25f3117c31952c7a386498e946854a9e5304f411f92c6984b04f4931823f8126309203fc06d06763c6c1ad831906664be411f8e4f1e5201fc5a94f2980da0d6c77f806d06760c641998197145a13f49908d2b05ba4cf211fc06d06b63c6c19b80c3047e3ca45a9423f818601b41ad833b066e4c540618197047d4be654a8a07159e4aec16b52779e563bfc0e18d949e53065c98a423f945a08fc9264f1b86b201b20a1c60304cd01b60a1806d20713b7e14d869080db333c0364b9781ce099a43ac4fb1929050e036814304d63b7a26cc673172d050e78d806d028606bc0d68151066609ac1b1816b0be61b5c2fc8e8d0186136443a932512cd136698e86ad0d5e152a0a1cf1b00da054413581f525f217e47469271018616747948a751732136493b87330e5e050c40881291f5e2f5c25c8bd49e533ca4992d24d09b21cca794ca0714960bfc33a8f28a5f3180c87b859d24e108fe7ea823ea2cf0ed46d84f1b80da09ac2fc90029c93065c6bc4e2990221ae2385d2f91b29026e385822e812b20144098d0880db025498780eb00da38a4724809b035605741998297026a401c811817d261e248c49381e51e360bb204dc06d01d60574987806d012a38a4724817d013539260758e4902ba4c9489dc2971e474ba40da4e4996722ad40d991e30b262f9c065913b14ad38a6987806d1c522e1c075916702b938a604a91af261e01b459c8095261e4cdc55a4d579df6073c6bc406d812a3b7c036409b83ca164c992902e80db01b404a8151013519566ab8dd101e63922167c4cd09a2111204dc33306c638a414b82ed0cda026c5168d2b102e3c5432a409b86660d8c714829705da0b3c2ce81b500c2462404d8e4b8c4a183421f4e4786664cc204dc66d052e2f9c0658d2b102e391c281868b058a29d432686bf0d6a17844078f230de2026a723c2c50c821b5c3474be79aae392c72342cf8cda0a5c16792d1140e1a2c6628ace92ff25fc5f3533d8e66051299ccbe91946073c6594e29a31206540d9919f23d2478c2c98e29152a2ccc17f8f290cee393690a8b4e9c5338a478e80cb1496485417f8a710cee3ca2714caad25a238a42d282d51c994ba62ce82eca3f7355c6a080ef1b15445633282c29e470f842224f1d9aae1694725c1cf1c9501b604a91af00d93c6e32085650a953b7e0be833305820c8463a8fed1d17171488a4e818b5a152a036d31900d938f66bc8e3d01da37ca167d2bb25d101b604a815100da2ccc5168a9506660d8c17f8d851dea01bc59f82cf1d020b7466286558dae2d4a167c0f108c63c7a11fc3330e4a201409e91bf0d6e024c0a4c2c50b8a0c8411a406d82a20ccc1b18149047e2ab452580cb0caa32845258aad00c60b3c6c28ef51e3a3c8c036806f038e2e348348f210f360f6c1ec90171e3e3c6c2ac83f106f10b3e1998363059e1b5c5cc4e878b1e1b4a167c0cb05ae3314399869d205508fe99c9337140e08fc77a8e8105ba0b3a11fc23f1cf60b54167ccc50dae2b3a11fc2d1059e0b4c0a18cc51d161ccc56786c50ece08fc743414982a20ccc0758149155a292c06586550f32328671e8d570386391a3ccd05d213e08d232ac5c50d6e203c37885db259105260a8933726720ccc0758a070caa32846518e4720ba427c196822f1bf20a3415e809f02923c9c5628acb0cae1e3456446558f32281c19980eb20ba03a484f8139045e08d40c485c50d6e20144078fd523f61bc432a8143159e498c16886ab0f1a3b7c56486571df908f6167823c8f33391c3cc8e28a67719d46625339a5a2032c5259337832e0bfc77a533587464cce281843aa6074c0c6c14095850202526adcd531ab2072c6ad533183121594161532f81861b8a72acd5f1cba073c72a532b8bc210fa993c58f0d2146f609d872f23794c8e24284e8a16f13ec6848129216d45a68d082990659)))) (q (q (q (ReplayFast.packedGroup 6 0x60411953918b623a029c7c303271b19643fe538ba6922fd2928c023003a03a2353c6770d4d1b16362925124a94e26198827b06c54e1e2e28232a70b14242a592550bfe1b4a9c1cfff0f091926324848105454d4e135833906624d4a9c0d38116ca0bf45ad538186060be45c3537f853e0baa85fc4cd217d4df613481a5067e400a81bc483022d207640e86c29c831ab4150832c8d7b3f544099036826713e435e412f851e3902003c133000e04ba317c637085a18ba800d343200246ea7f8c3551fe24d0a9bdc17f03c9207640b881d26f31dcc3c5537782d205ac0ee53758ee645ea9b9c29d05d9390633a8e40a6e30c0c1a9536b9faa204c92691dd01864daa9b7c2070e414db627d8bd6a6d717841335367902e470298bc28503354c061a19300a29716442a5472d8e5a0d52154c2af0552452c1055275a39a49d491a4271a49a4c5c189932884730cfc0d2827126ce1ce440d8f1523ba19b42f08238a6cf09c492680c326ce32129b4c4b916294d9e1908d20a6cb17e4905536383d209143b38195051a31f27fccff922f54d861478b8684b30a74690408b84b2022a9afc7250e561c843ad830b054e082a374c119023a1ba2714c77f1c5106b60d6825ca6bb010c9adc56903214d6614e919ca6af3f5492653559faa204c7a38321206d4d4e0fa8fff102e1ccc81b53519fe63fec8e0534fa69204f29a6c56904654d2e2e284189c73072471c53498e5e20447f9534785ae4d167fc8732a5f317e497c5343824204ea15dc12105753ffe3938fdd1ffd4d0632c8d68a67f195c6b44fff827a3ffc35b533da086469299bc1cd1ec54cc6023916a8ee71c9c7ee813b05661ad2170c12909f60b843b98144a65309dc19c8362a64b159433353218126106298fd31f16b60c045c3531f85ee0bec5b2531d867209ac1b1530f81260a4e149813ca60f008c00a80b89d23010c16044d99d2213645cc4e918cea19dc5eb4e519d221e0a703ce071b3203b472852fb9be60b446f052f5802e01b2978c4fd02894b6623185ab074a0f7267dc4ed19f61072062c5f92425016e02d8ccf01894b3e0e28d8280b703ac0ae80c504ee016a8fdc5690aca0b1a8efceeb0831449e07385f904c135568ef82608a73150429c8694919f05b40b5825e82e307346c2406d858245bc0c7405b82e201b4075805b15fe48443978811018a057474f92ce8d7b19fc35e417182e20a5c8938d54861b4b24854423f902608fc7ea8813249a0b6c061872103ce098a0b8c0c51aaa05c42fc832f018a0ce46b4864d059601b407588cf018642a432680c5013a484460686f11f8e17141628447051a0c84318825f03aa3794102830c82e30cbc06283391aaa05c42fc9211181a1cac2e28711013a0314162832104be098c93880c30b2603dc22386309aab031419c832f00da47ec0cd8b1d02a20a5c50d8f471aaa0b128fdc15100da031419c832f15ea066c58e8675143647ec27e85f901864c841908262a5a30a5c96c52cfa56a2ea2893c32f224e35a216dc4fd1e2a0b6c0a248cf865e0ce44678262a4d71ab493552c980860b1a8fdcb1d26762bd2822c26304ba16640db439b89da4112045c08b073519568fd865501da03c46fd41efa4ae143435581eea50f120427452538ebe09140ca82e88c870b148b786430cc9472e0b4816f058544b6220843f07ce44b28cdc943128e00aa0ced16f033a0b027a3c8131e8d45be1608573058944e628485f507c2117c5f5510b8cda12ca856c3e70bbd1d563aa852e841f083c85686b8a0ab081c3b34fd38142173c1094f238cea032c6624e9190263c5216cc75f05b1031698780c49cab1714726c45f22dd3906409876f25ea1c825f3c1e9041516962c9902e818b031403685a516722bfc908809d03d21cac3ad92ca8b4b05dc1978e4102a203142d282c5051a39322d2c06d0b4a0a5c5f34e4d83d21c84724c7252421390619780c500da494c5a9872510260b1414b8b33234a054451640c5818a3902721d09f001e42a2720c64d00da016c6b48afe9c7f0fc40204e3d89da1052719d189087d3746285921284933f543af8147049213c498f4dcf852e442a6c0c33d25b503160a880c49af70a5c82a41718c9a35a2062c0c5065e1934142819b02e20a5c2d28d69a59e48420cdc33d0dae0d8a0b8c1710c9a01b489c8be7033607a49788d55900a46fa5f3cb1d25f63f4c74845a580da2c7495d92fa82e3193403681708a5b065c17f85a485271cbc71440c582a203120b8d2cf24a503160b8832f22920312148d2f72421066e9679286818b03140bbc33d1b9d05d692d832c818f139404683e70a5903160b8806d018a030c14891390336478c06383612272030c0cd8197265903266bd8d6903963602062c17100da03141489139033603240d9859317ce0d8472a40c9832e0a4c6aa40c7832e392475581c91de9031603692d1018a390489c80cb0192031c0ba40c5945a03140bb43e38bd60f8a149c1971c7e0724719429196a628b492990e1249905de03692d11ba2390489c80cb019205d60b08197143621cc53a928703d205d40bb87250e421d7c1488293260e091c37485e50a5d37460368b3316a628b492987251943204c8d2417182a205c42b9806d031e004400780431c7a0af4791931882e303ac2b9806d031e004400780e9008638f477581710c9a) (ReplayFast.packedGroup 6 0x17d492b86210a12435c99a802707020e0c36291a1277a4f5414c8641042a0b22013c13506663fdc20c8f05016a4eba004c59b0862038c06f80e7026a030c86b82a50a1e13bc88684b10c8a0ebc9de848507620a5c009802701724edc98c8313043e462494682c70376263c32687bd0a9a002401e805f00f3145c034d02b0f8d017e02f8069082235147028de91bb2156c03c441187e237b46ee8d4d0822382a034cdeb1bb6352c70784111c11017e1fa83f31f123a5c7c18da9009e34a201ed15513a5002600485170e261bfc3e4803d02f61c443a180f905e201a2004c44d0ac2002402f8d451bc638146f48dd9009e417c019870880bf017c6a68d3b1a8634f482f900f1c7d017e01a90610f2e1c04375807702f6013c6ef40099bd6376c6a58e0f1c1200cc004805e8ac303cc2b08d631ac2365c6b78da91b56417c2db857b0bcd358e5978e270af61e5c6ba8d9d1ac61bac82f45619b4e36fc2b08d7288271b5c20990569b1f17d4284930d06860ebc34486d28f7f06242b28c548a5b18642d883930831104e28485f50a5a0f8421d9257095e17d4284852d07c210ec92b859b069204d403190d70d560ebc71684130666176c7fb92fb0d8a1a549ea829b0c82086416444138bea14b428483e10876018c92b859b075e38b40738349026a435c36b86ab278e4a9c29c869524b6152432293d5131e4f6c30c840d0826078c2cd86950c82018c1d783b11aae171416387bf005a3c946c78de11cf63bdc77d8d791be63be402785531a5137866c785851bc236346a08d87165e362a6f0c05100ee3bd437b87471bc13c967f089829bc3363c2c291791d0a03cc6f04ef59e423c7c7928df91e4e15446944d57a7ba355c77a53dda7ba36340e28d84a7bb071c0e18f20a7b70f4c31853c79c5a495c2cd8683278d38b62eb8e2ca78f0a5c332830d25f648c40b58c7ca5f718c420c85b321c914b636b852d20ad4a0e1d7853b090930ee031859b007212c41d74ad78a96233c71c47d3879e4432296c50f09de14242fa90d70d5604d41a4925715ae0ccc7fb852d0d0e1a0425891c31f7e18c42a585690aca30ea296c3490d5604d456b83331fee14b4284928301c6037c2fa92570a1e13bc86b853924ce263c21d84df06921aac09a83331fee495c3e98631223a17f4960c02b1bf70a6408b47d3a4ce3a1c34a87d30b691ff632b87fc96874f1c55c4ad78a5a142494180e70bea495c07180df026a143c27790d70d562b5c343868109623efc59591fb0c6244742b782c69657152c3328169058d12c6258910c95af0d2495392570a72499c2ef86311d0e16d434a85490536191492f8117005514b62fa9257069204d4941850921ae1aac29683331fee2b5c1d186870d023efc9604ad786921aac09a83331fee17d492b850921ae499c19993b7053243142fe926e931f10c4403452d897a142494180e70bea495c29c834924ce177c31886d70b664a9c33680c307b22b5c296898f134e462c4d4452d817a4f6c2968b431fc24f746fd452d8dae2cac29689829687414c7f084f307ea272c97d8df895af3cec9ed8ad7267e2d0a79dc44d278e3cec9eec3f71e5d4f6e36b93db165614b455853dba0a60d54279878315861fa45c752838dae4a0c82b53d980c24c629e8c4f70cae1ac2941c5f50a120d0c36986890d060a5c86b8135250602f484a93070666401c0c391c324aa4f441645283826a17d428483430da61a24341829721ae1aac9418333200e3fdc8e19255269a18c2941c0e70bea14241a186d30d120a5c98690d705c64c640b592830fb23efc92a85b121bd4a0e1a186d701ce17d428486d30d120a5c17180c30b664a0c31853ad8cae13cc35852838b8a4f5c9ec93ad132a4a0c4e953d9a7b2027c9e353d9981a2be29ebc5c51fc1087610e82c106324f56369926b22854a2e945832ca7930d1c87b93c904c54f4e74892c9218a15ac9e8c5650c614f3e29d85310cc944560b4816f22294f36268843aa797288c520852d13fd4f2619093b69e833d0479c869f1e3d4f1e2268712a78b289c522852d140544562a4853722293f6e27b8fdaa7873ebc53553c193fe0bfc52053bf85fa283a59ec44f089a2cf29dec463266a450c21d53bb889a2ae23c5c78b0f9d486627d9218a773137c22253b7858a19049d953b5a59a46829d9d16f256d4ec63c08516a75f0a648d048c595fa3a7c5d348a789e6128241bc8c5114e24548578836a75b3ebc4ea4b2b9656270c5c090af15dd4eae9a193a9a1c2457a9d3c3e10166118482647d18fa247029d2ceeb031a4e8e8598418a743118488f53878e4e3f7409e86b701264e1a9cfcffb0d6d4e762b986669033196440c52a986864aa2928d05105cd38e69288e390a954e6e0768e18a63f4c7c5568aa305ea2ad22b0c2090ac14d5677a93551d694e66198833d06c549867f5926109d13c161f0845b082a106426a82169ca73c140df8d9a9c73034401280e89ab7356c0e78e389c6f38dc72981cd1ab54d7e151832ca6ab06fc6c2525f8306076a323c64705453fbe0cb82ff24be4482154cfef237504fe9af82a9027d38a619f93549033195c5ba42a78ce6470440c86ef0d45080e10182b1054e38a277fc2431dfd16262c285890d7d449e1d58066900f166c40345c1834a09d4893408f8b82023a9cbc1e90ecd4e567fc8ab4a727)) (q (ReplayFast.packedGroup 6 0x363c8e487c301b6030c36b805f0c32053645687091aae36147908f1f078a280202fd2dd0c61009e2fa800708d2142400483e108760e9490980d701b2472486b86d7020203f471692fb0c32174c01381e503c64ddc0c1901b0056152c14b9036804f17d42348509242604041f0843b0746036c0618f9b074e22b46ab8709004e27fa004c00700be00240a682870bea1424234844107d210fc08681f300ca1f0c1a3920306264f220a6c5f5000e11a402f814d0506002421f86d70ff92316858870914063b9c4fc47fd995a142428784c7095e1b4c18c830f058a1cee3269155118a1c6e5288a11014a173c14943a786864c620a6c05f001217d40038469087e142422083e907ce139c86b810d074e18c440a871b06661cec0a686d28e771764364859b0e751c6e2fa86310bbe02fc2b592c8874f18642c885b50ad2159438d40098bea1424003846900be11041f38009050e16cc318908b21be177a004c5f5000e11a402f843f0746142422084df0dae0e9c369925706320c3c1a180090c9a4a3c9d9400980121ff4462c4f7094301a428943a7800e17d4234805f087e0e8c1d383970dae19b43648a4104f20a0c3f29319029e00243fe84f70a261f143e38fd50f6a3f7446284a122be11d45c14009a1621c24858800894831b2400385f508d2017c21f83a70a1211041f483e709ce435c35583d30c6244743ca82c68f87363c80d41f3a4be46bc05f405f80be001c28784ef0a1217d423486ab03e61b4c18e84c7131e1ac66b8843a83e7017c00381f3050e036406e85090bea11a486b850f0d92131c98684af0d0e1a043e18fbf03c6076c2d8907c8c8b05ac0ed405f800e07cc14380d901ba17d428486450686017c36946458b6607940f18d2725b240ba02fc00703e60a1c23485f50b6618c42e2804d01ae036428490d70d561b2402f8fbf0f2a079202fc00708d217d40f982870b6618c488e80dd0b8a013406d80c30a1e13bc36b86ab08620e8c358910d052e19148118195148222b402f4b2b8e4e48d202fcb2b1422029402f4b4394324eb450b4b2ba0a6462c2798a18948322b450a8a27257229423f2c5090fca451c1a186d283e7001c08081f2931f10c438f479582d215bc3ca85de8ffb1c2452a8a410cee1ff452947bd802a02fa38fd049098d1ac6886859b096249f20f9c00708d217d40f986310e3e1cc406b80d90a12435c28780fd0d6210ec7df84df0f7a177c19984c7222a12cc340868723851ef629b856f00924b023cac3330436061c945473b86661aac3698ff72032470c935821b25251ac628785f50c62171402684ef0a121aac2188c3b0d611cc62b6838c8e3f001c0f9850f08d217d431880dd09de142438f8fbf07ba349c2b685df058e0ccc902471f8bea18c42e2804d0a121aac2189189221a1914358c6d306320c3c32141f38d6207ca38dd2c918aa02fa0f9c50923f616d429d8e870cca07ca358c619000e17d423486d70b5616bc1e986b08e134f0418382fd13f91ac6284843b09be3efc06e80d9036a035c06d80c321ae03f43848233097a1ac45954709836a05a42a5829b097a045c01581870d631b1445693cb0d62009a362c3430d064dfa358d3c523164efa322c5f50a121b2432293192779001e36b80071502415a2f3c42120920eac09580388a9b153480a4527866646340be90391e51001e00384230a1e117c27784630dae17d428486ab02ba149c92b84e90956131a2b0c5cf0d61001e003855b8a1e1b5c972454da61a1f62209c96927a22622208c4f70e620512003c6d70a1e001c0ae42e38d560a5c899405f88222952013c8ad00130d5c3c287891fba1e0465493c2800f104c31386210a1217d436b834901ce001c21d80270012017c17192a703c10b8e287930d098d017e26f850921ae05a40c18dfb2341002635585090bea435c1a480e70516017c013843b07c2030c00487e525c2024c0648217042a145c38987c7205a262210bcb431309032610b854d05c607040e680c88a9b085c0e781c501910b8e6b681c71d59085e10b8e53037a072406442179d9a3ac40e18d72842b113c224898680bf04d41998ff7042a061c8b440278bea142421d83e11f7e039c92b834921ae009c1ee8217254e3f7c02f42179a4e1a0c34482c70ae22caa013c5f50a1210ec1f08fbf24ae0a2c19983dd1a4e009c10b86410ae2199210bcd270082017e1ca84bd24cd01061998045219d009e09a86ab06923fdc14b868900bd00262fa9257052e1a24171400781c617d492b83490826189c31086d70a121aac35d859b0012009c8e8827f0d761aac28485f50692495c004859b0862039c0038381070640642fa92570a12435c02093bd0a92454c8d0404186921a0c020929303c20f8c94a404183a64c62003c3b103760fac92b834902821aec1528419012642a401680432592078432092a70cca0b342a68411042e05ec39d874320761c6c3ca87dd000e010474a803d1d31085e2ad821707963b647398edb000e16dc2bd90bb0e3d085e3c790170e361f7400382168ab73b5c73b837921fe001a208c4f30a26087e93c87c6842f39dc73c803d8af616a2013c5f524ae166c0738349026a188428490d70dae1aac14583331fee009c01e84191cda08dc19081f900bf1ef4161403d826a0ccc7fb80b5275e085a013c1350d560d241998ff70862) (ReplayFast.packedGroup 6 0x2141ee81e51a4e0f8421d933509e2142c06185130f8a1f1c7ea8fdd086a2a349268ab19f5e25da21ac5130f8e1c9c3e28fd504ae493490f8b4284af051c0a6d2111439021601385b308c618c42e2804d0a1e0dbc2188435074a14ac197864503c602142e99231029a49ac12b925a829b0cdc19c901a810b0e8c19784ef03e501060238040804f02142318027029a14ac1408ab107ba18c48ac912e956314ac0a68281004e118c04280070c3220dc0a88ab107c20f6420a4ab18666030c84a8235064212f4543ca8714f62a364fa921912f92a1e4c08a838a26145c27b84f3089a2992462c8ad141116fe1998f1a8ac301843cc414d804e118c04280070a1e15841ee86d9029a0d8461d4561804e001c28785af029b1b64197814c870b435c9524027810a118c0138333030e0e1469483dc870b009c0c383330c4e1864063d2df0461009e2878007010a118c06383dd070a011c36c832f004d031e2878007010a005400b84630c3216ac2d780c703fa152c14d86d9065e158402382c08ac3118c042850f000e18642d585af018e20dc0fe86d9065e005c00a854b0536039c31380c3058a0b049e9864d0b7e23142b08a7d89ea144c3e287c71faa1c9c92682168ac325f44d089eb09ee1582462cf3b118a29ee27a8513130334ac3e348c59ad22c42063c015002e004409a850b08763efc2a5829b0db20cbc19d80c6906f13349e647d394f62a1c54190b713f1021604280070a1e083a3e1c4790ab72634914898088f311e427a84a088f335a454343cf89ea3242107c3610db102161d184350862118c287820f0a560cbc1e780850c3207cc27792c51c5a05360c7814c810b0f3c1d18063086a10c41b784630c62439404243cf9a2a0f3a042c32f06b605440f984d309de106404290a9213e4a947f241f383e6190a107c3a3074a018c21a843106de118c1d8850f0a560cbc9e98039041e18c42e28479276e4ecc0318039065e00b41ad815124d6004412b823b1aae3d04209855b1b1a361434f8d928ab703cc6fc8df321823802107c619041d14ae003850f0db107ce14c81f288f30054009829b03e648c4277420f80264f4c02f84ef0c8607ce192829b2645053603690c5058d009e90282c6800f001c0a68027041e17d4284846908820fa41f3843f050e0f5c909810d098614ac0f986450a1217d41eb80650fb21f0c23c8dfb068e48b2107c55b004f053400380270c4218ac143827f041e1ef61f084ed1c7a106c1c490a8841f0534013828704fe02f428485f50c56435c31380070dae143c0ae820f276a1c1e0b4816b03c10c362799052804f001c0a68027098614242fa846921ae035c06c80dd09721914186843b1f7e137c960852b8c8a060c16581e50cc61984740430d8f861f5c0f14027829a001c2fa8509004e0f8422f843b00c60c3429587bd0e0e43da3dec5f508be14241f0843b00c613b43558beb0f86447c24887d28a5714242fa845f21ae0f8421d85b3206a38b49628631227217142e9834721ee233c026852a861b17d422f850907c210ec03184ed0d5604d492b81ef0ffa416481a92c50619009e0a680070dae009c223861f0c4a108c3de4217842e25aa3ded0570a121aac09a80e701be038c3fe81e5185e4b340b48183005620dc39dce9b0a2d009e013814d000e1b5c2fa850f02ba142486b813524ae039c06f84b9259a19148d0925f0596083c97187d90b3a198c7df87bc8c8b05a4322420f841e1264165421da07a0b1a10bd23512e9083e0c18048829b001c36b85f50a12085c234814d2426110421f84df09a208743138279050632b4107454d9d2202fa107d189074e153416380c90c9a23145588a7d151a02942e781e9041d1536775873b0935087610b814d000e130c23485f50a1210fc22084df09a234f4318854d07ce139c90984b9074e043477288150936198c2ef8333043934f62c890e5218e126a0a6c2170202053269dca510e3748d450840b1816200aa0a6c21708d217d438d802701ba1f9406d80c30dae0e9c0a6471b804e17d410b846901b6142400386d70c321c6c1f08e3d21ca10ea38dc0c301fa47ec3bb86d306320c3c18d88ad058a08d432691550e351ef6355829706861b4c341925500121ef24ffc5370a8a177a31cc5310c71085e36b850f042e05724d2c2330462425c1908e90930726948af89ac8fcb01843f2452b8bbe13b440340118022003c0744217950217d492b82170c56333c312861f08be111c09a80070dae142435584230ffa038c8a3852b058d1ff624b8fa48a5705a428b87cf0de6030c09a8d570a561c4c1458093066608d41908187058a4ed424b8fea8a570d544c1428b8e26027c2954217950217d428486d7000e009c4ff843b07c23efc3fe80e301ce1f9406190d724ae0d2409a86ab259a085c81e828b06663fdc9378d29808a4b7c95f4a41889a2e6a145c28b148230ee2b68630842f4b3421d83e109a2137c7df90d709361934331866109724c6434a853f24de29040c380c90092024c10b821500f12906145920693ff17d4071870724ad1ff6071850924ae0d2474385b50cc6159c82c843b09be134424d40278986001a004c33324c9001e00385090bea002490980d907c24724234843b004e1f0c08080fd0ffa497c29681e28ffb001c28485f50012484c07e810101b211a41f0843b004e))) (q (q (ReplayFast.packedGroup 6 0x364c1ca419d87ba0db41c0854a804f0674013845f0c56187c6ec8256875b27f49148a0884af0674013862b0c4a420430f844706663774003879900c2355c28786d906661e64061835b27b2145c3e28fd5118a095c92682998cea27f212bc3cf1189009e013819d0666001c28786d90502095c0fa85f30672097c14c83e10bb6456471e82310b260dfc3584299804e143c0ce80070db2095c140833903ea0ccc6ec85c50c3217548408299058e264c95f42998b8a01340fa825f01c2039425c84c30fb206d470e853d0f29095e0ce850f004e001c36c828104ae186484085c50bb60d6c261828b1aae01846ba428b842a36fa12bc19d0a1e009c00386d905020ccc6ee879900c620dc12b83e11c7a2fe41bf80930a1e1b64061835b27b2278c145844f043f087c28b428b915a290c9148a6084af143c00386d905020ccc0618f29046a0c8425c8a86836b136c272843a833b37740138007033a117c231862b0856187c21180c30a1e1b64197825701ca0ce41078661017a00e425c87fd036a0c9485282ed035e1a3a107c0c3041d095e28786d9065e030c1ad820f0cc619842498497036a1f0414b931925d238e2107c2c5052e06d20cecddd004e030c003850f041e0a2c31885c504ae0394070815d065e0d6c26184b90f7a0f84276819d0c860c8414c825f0fb210ec26b83ad03ca0af4823849a875b0f8421d84d709da233c938853d075a0e2488f849b1327024c32682928c8713b41628499223e3a44854419d852e3484160819d1dd6105a12bc50f000e009c107828b0c6217140268ddd018600440ae8e43065e0d6c26184b90f7a0f8427684170922126416382c523b20c9414b81e3081a065427889e31326145c3e287c71faa1c9c12b924d2422190a4f1c8ad0709264e2278513165a1f143e38fd50ebe1c9c12b924d048a07a432147bd8c7206d414b82ed058a1984347428b804e18643de850f000e009c30c86d906b60cbc1078ddd01860a2c0fe899313c648840da49e3a3f616d42c9858f209606d24c9c5ab0b5e491c4b882c50cc24bd456b497186420a5c938428b8a1e001c36c835b065e377406189710b6606d414b931903aa0b020dac1b50a2e1f1c393828a92e3377428791fb0c32004400386d9065e083c061917300da0b1c19082970536193494691e31c7216ac3e18d63036b06d407c47bf830e0122145c28b242222b4321ca1d2452283a1c2c971245225f207cc0f91ac21c4a07cc9e32452271202fc9a12452264a013c0f9004e14ac1c2845f0bb60a048ac833306b6017c3df864303ea400c11885930d6305f42da464388be45642ed83e100221e645a18063106d017e22f915907c20ccc28580e701be038c86b843b00be05f42d881db1ae6406a02fd1590b22176c199805f0b6a4f4c9528e46870b14ac07c82810666143c6ee84ef070a10ac30f84231bb23ca411a852786420c9c32143858a56009c07c833306b60a04287852701ca03840fa8ddb257e00e40c3926b098e4ecc28183848a4f37742958f290a1e13bc07c8333222a0d6c14080270186001c26385030a4e18c42e285d9009a1ac40318061087646bc26f84b30cda0f3c6ab88c48d63140c86b833320ba42ac9358f1c8a4f0ccc30c87bf0a4e08d43bb832706521ac26eec1510a55376e9e980b89bb30ccc07081f522ea08c402180b89b530ccc0c385fd0b7e0b026b7c691096532b60b6823096832dfc9148ba2965b2cb49148b40931f39b420c471393d611244f1452d83c618c431c902e81f3009c003850f01f21c4c36c832f050a054422f835b1ade32b4296898f0c6235c62e2804c995b060c97382cb009215c4862498f8c8a117c296863103c646ac828915724d60dbc6d44481890237ea389c007131e111c28786d902a2030c4c285170f8e3f7439387132422027c6b8498f81f2143c00386d9065e0a1465681510376009c06184ef130a1b7c6ce80c30a1e06d46c58caf1e3e3cbc74286b1131e4edc79a829705360edc7e086910b3a3be24c2c985250a22b44b54985915a25d20dac44f089a22b452d40f98a1e001c01380f90db20d8422f832f1ade26142e285d70c3205441ad81b49b53167c91841b5809a143c0da84131b5236fe28b8daba1a21f1a6d4c44f181a29fa0dad3391aae01840da905124d60cb43328297252240542ce88370d61261622f83e10836017c41b40f9804e2614223800701f135d689d91e281f3030c28786d902a2145c3e3872701f20a2a6b8cfaf16150a2e456821681f3145c3e487110f8e1c9c14580f900de3f1c5fa8b029923030c6488a7d9aae23141458a7c992301840da4985800e143c36c8361004e143c00386d9065e13bc4c286310b8a18e4694804d058a0c9414b829b0d221ac6263898f0a061ac24c2c50f000e1b6401384ef065e32441918325098e263c28191fb08761ddc6b84215842a4eec4c2448389064eca0dac1b50a7635d26ced03d071a364e2b882c69aeb01840da91e30a620a5c95b4d73852e4c6417681d520320b0a6b7d3d32151358e78f8d8b03863be26b0c4491a9b48a44e34d3d8b5a40ba694c56b21a6177a656d3d32139324661d85b5058a14ec3324c3b8aca15a41614b438c321054042c5670725009e01385b321160212546cbab013e276a21ac4f520a502160138085050a14aa042c0270b66118c31885c5000e) (ReplayFast.packedGroup 6 0x1a84698498599be1a7c69c49838b2e32ea4c0c6af0d5a05a41b685750a9525c62be857f191d233e67c8ce7076e2fda22cc3f10ab2446c22c45998b1a16640ef48c580ba127c1d046f581961bd2401c4f71d391bd627b86f48fa71e243c085128f9b0bf41a747c387c241023cac323063a0ba238fd32d038606f46bb47079102220c17a887e8cd7162c843464389f247bc1aa45f3861e0c443ec82e88a2306f46bf420f89ea083a034c0690a2117b63e387271fba04f435b80932695179e35a869d06a5175614d85ef196116fe2d686308ab70c0c3e8452d8be610fa295cd5b1c6d149e29383c3077a3cb2250c327009a171418a8234892f233c636449389fa485a23cc4490a2d10ae09b8e40882713d47188512875b166c88243a589ea13dc5044387861e0bb2167c7272482043215ec187058109466d58512804f001c28780270db1069e732813c811f362c0df8ef8804f055c013406789ea13dc2798a7280bf3cbc6c583b71e69009e295836100ce17c42fc86130c1a17846ee8027000e143c0d3805f0a0619ac36c83ab082640bc6ab81e30ab60eb427b85130f8a204c8ee83a51189017e6ee850f02ba019c3038ddd000e0cbc167808f00bd067624c82c480bf0e1415e85130f8e1c9c1458d2b027a017c1469054811f019c167832f034e17c42fc860d1bba001c1ad808f210206cc6ab842a811f019c2f685f10bf2184c30686071bba009c003850f04a20e1c88a84c7011e0b1414d819d2036355c0f1842b875a10ac1ebc0cb1159023e32683d721be078c332901b24d61f3404743d78366355c23c438787c217e42768e3d011e48ac24c838724d6472c86441a79bba143c0d3815c870b13d427b897c834f019c2fc86130c1a181c6ee8027000e0e1425c84bd08260f5c0d3441389720cbc14b81fd866e27f20d3c1fd2102467c0d343d7865e0d6c1eb829713f90f5e1eb9081233e355c10a851705161f1a1c2c0670bf2184c30686071bba009c00382cf08260e12167c32f066e0b3a1c2c1fd070a0a2c27b906a88270cbc2f08a8306b61f1440982cf07ae42048cf8d57075a10ac8ee80cb11890f5e05e8654859f0a5c176912b05890af635b880f0f02144c65484f513e90a2e393813d01260ccc94f823483fb0e140fe84f7243907f602f92351a9a27aa0d3cd570ab503464c1896c810f1f6421f406780ce12842878ddd03ca060c0f190df21021c1c013815d065e0d6c06881a7087e18c41b7859f00ca3454209914103fa42fc1e683e12462105c043926a83fb18c48408d29235a14b20d3c4630c3e131c281848107ae069c0fe92152306406a0fed3b70b3a1752068c4b909861f6421f82cf09ae111c22f821d0a2e0af44c040679bba128401380070516111c22f84630c3e145c3e287c71faa14ac197835b00ce12e40688e8d03fa355c98c855b075a13dc934842b95262a5c85b8a8a83fb125c81e85170f8e1f6416784d7093616fc69540d18e4e179c3ec82cf09ae0874326866309321984068859d230607f494f826283fb1f6439381b10f86003c036828d03fa0e1402f9397130507f69088493085503463479183036e06cc0fe80d08bcf355c98c855b24221f4a033c52b06b60cbc145861f08c6117c223850f1bba12840138007098e4454277850309020f5c38f86431b52125c0c485e7088a019c40145e788be179c1d486ad09a91c7e281871f09ae12cc9db859d052e3b7a38fc3a912e1190e28b87c70e4e355c13093190ab60eb453e9211019629da1d2c0cb152d0a2e2878ddd0942009c003843f0c6217140ae832f06b60e9420984b90fb2355c13093190c86278c8ac828a88271ff42e2804d1fee10fc1b790bf098e1c7c24083ab07ce0fa41f089851bb61e543988048874b009c3fe850f000e3774250863102ba0cbc2e2804d06b63fdc21f836f074a130c1d189710826470c14d926b04360b024b8d189202a25c44fed3b705d9104e6ab93190826278e1d687d3134b13dc90f49938c8a16d2250c0271c960f4c2c8836f0c4a44fc30c8ddd0a1e47ec2ea85b5022e19140ae832f058a4b9c3268985098e1f5c33080d107ce110427884a0930b0dbc83d83ab10051ff626d84e508811f063e3851489af135c9dc47bd8032003c05b41a7834e48b2358c59f0a9517560b785d48c87462498c855a8be741ec1d745d586420a6c931452b9bba415a293cf31076e3cda020c041071d13562a581f9258d125e19989a4885710ac584449380de10e66c68d87076a3622215d22915e1087610e849a872b14c41d7420f99121452063c4f50d81022e27a8e9c804f009c30385f90be217b430a808b0666031c6ee839518aa062471c829b0589031e0138615000e181c30686130bf217c42f6808b0a5642043fc8d570666095c21c84370866030c1ad8151041e124c0638333031239b471c8415083213542154493833a0a6c53d88c4841f0ccc287820f09de149a215c21924d5095e0b48cac841f0ccc11892c30469022e12b80270bda17c42fc86130c0e001c04584330a1e1b64197835b02a20e54261820f04a238f41c3842a872b198c3308e3884af009c04586150bda17c421b85f90c26183430380070a560cbc1ad8ddd1c86095c128841924d638e42ba8d9284af390c008808b0186095c4c283950dbe437c215d26b1c710e563fc8d57042a324212bc3dd1a4e)) (q (ReplayFast.packedGroup 6 0x65a187dd0fb61f7c80b906705e200046778bff14fb15f48314001a0ce015c53e800118822fbc029911697bf419c35786ad110e152c2ce9069191900062b980570d5a1994243837b000244625a1c57d00ae2d0c2d48a7d8ae615f42bf80570d5a2d5466d8cc9187e00fc332848706f61e3c8338bdf14fa316424e805d073d2f7e64581c717d92d560e781c517ca15cc3568c010cca12e453e4b4380ae33642d481cf17fd2a1e55d865f153915fe2bf819d00062a1c668866d072e136c18f832509c2317c25982ed093e0b545554a87833a4ce4315819d1a3d15fe5a1819d150e2d540e7857f26712d5666f862b19452a1e02b858722461f6c8338a8720c6300a543c0570c562fa42c38a86968733d43158ca6965b08846114b09864a0b1253dc1c32119068e8339062833b18a43128cc680af0ec40d1819d207a015c53d8625120129ee53d83bb076e339253dcbf307662fba02bc3b1033a40f402b81a317e233841e08cf713c71894682419d8346015c1d8819d1cda278c3fac00309ca134c20b8815082906760d18003062e0c943fa935d033a068c00187f5102a015c27284d3082a278e31289e28feb000c27284d30fea3bac20b861b08391fd619484e5062e134c2ed841b0c5208d20d1c7f500ae0ec40018317064a068c46747f580ae0ec40018595266239b43fa85958b2a2fc41da8bee94ef41cc5f983bd19ed015e53b8057076225c63a88e6d00064cc43fac317064a06723a8c6ad0d561d4453d8cf08ea31a7c66441a392e24cc20cfcceb0c3e33d202bc1690d5a1abc1b781a30a96165c2bc86b114ee0efc1e18bf317ca2ff42148bdb0486015c5f4862317f616dc2f487f50ea2067c578c1c517d915fe3158c02834729dc1df83c307622fcc0d0c5730ade154c1b2831f064a10a4578804b00ca2f7c5f28bfb17fe2f6c2bf842717fa16dc12181a318020ba40d041a382c618ec16e852f0ea2068a578c531075e15cc5ff84af0d36300253bcad714ee2fda56bc1690ad223ea53bc3b103a7334400186ad063e1aac1928c5f1892324c17481c305a22abc0d08d1d0d3a19cc68d8aab0ae612e433241a18d5a1aac0d0402f8c263412001c02f14ee000c0e981d502d21ac42b98a8b19652a4e027874c9517328c3508cbe94ef000c0e98caa930300d489b46b18d5e1ab41b786b0805f000c0e98be90006074c0ea802f196501de8818076805f000c53b89810b3a2a2c350869f005e34c2545c00303a6328a53bca8b0006074c5498cbf00a606ec35685730e9a1be480b8665090e29da549c00303a6329a545ca8b0d423322545c1bb077a15f4543c05321aa2a0a53ec6ad0d5629f2541c57d224529f62ce868e94f7166c257868e94ef154c1e190e294872d545bf82f916b9278e4808d0491f71abc356836f22951f8602182210e9f03fc84e402f8aea1ab44864003837623ec0ec800317da322c66880510afe00bc66d874f0fc2332489187df05e21d323f0cbed03b233443a780510d5e139419584db09a605a41b68575100e332c8888bed03b233443a781bb0d5a278c66c87e102fa4e724f1c57f17c11f860c98317064a12649db474f87860ef46648ccb0b362602017c00317da322c0288c5911f6076466881bb062e0c94865874f05e200bc3f083b1078633240c98971833a39b23f0d117187d00be47d81d90006334464581bb18b2432c3a4901717da088c1108cd5182600bc66487e1076239b424c869b19b11f862a78c8b18b2432c3a387db0afe16a2017c02f0a9e48fa3d0c3f706f1000e47d81d90376000c3d087e119260144846874f05e225c4673803500ee0f04683862b1a3d25c60ec86ad0aea1a7468d890d893219923f0c69f00051eee64c8615193d1e860ec869f17ed16862138bfc800723ec0ec8325063e0ba40dd86ad0d56000c2d081a11801168635686ab0b4232740d0c59b0341168602886990b36347463487e10e9e0bc43a68cf10b420ec4736849913c51d361e190cc8d330dbc35786ad0d5605a42a585730d3206844f146998d5a1aac68e81a1895e1a62001c8fb03b20c9418f82e903761ab435581a11302000c521890d119e1a644b8849d14f616561de83c319c1000e6b286ad0d56000c3488c0080071d3400185948e9b1ab4355869118d1000e16880030f761f8467c40038d5a1aac3a6874f21720bc40018077093a00d434c8cf08b2b1ab43558691193906866b288fb03b20c9418f82e903761aac2bc81a119262f946478c9d077a165437b9067073e12743494595877a01dc0188c388343359447d81d9037606842ca8d1d180231a468083bd0fc21d3c17885a180ee00c462841a19aca23ec0ec8325063e0ba435585a103420b445ef8c5f0d2631741de85310af21ab424e839f0f36405c3508c670cca12642438c5b0aa6438a0d0c57903b206ec0d0874f0f4229dc24e8a7d18ba42f46214a7d83760e7c53d83bd18be42f46234a7b83762f7c85e8bdc94ef1aac34948fb83c616b447d490199ea0edc60148fb82d20c9418f82e903c615a44fe86af0d5a26042a581e309b613841b784b3064a0c7c17485b311f624344808a43980234041db8cf092031aac48082d305ba3162486cbe5191e0edc6464901921a19cc48048fb89b613841b784b3064a0c7c17486ab11f624c449b867f19b632741688c6893fb1ab4355932693c7) (q (ReplayFast.packedGroup 6 0xbc02b800317ee2fbc2bd8be900762f645978e270f261ebc1698bdb15e22f941279188807700bc2f084470fea1f843fe402f800200bc01d8bf700b32b5c5f8403b805e0164000803b19f200044f1403b805e016456b83d103a500be01d8059005e00042d08bf0805f00ec02c805d000200bc67f405d8076016421383d10b46015c001831f064a335c0e7805d18920ba46328aa705aa1a6202ec59b0d3e34ba01dc05900ba153c2d180570af600ec6538be9267216a43ef82f11526315a01dc059033a15ec02e854f00ae000c0c881a1202e0f4408481cf0c5625c401a803b0796173c5968a7e821301742a78057199200d401d83cb0212304a0d0c57b0b6e153c02b80030fba1fb42d49077039e0684645419180ba153c02b8bed03221f742d486a10d3e2d545ff419197de01742a780570006405c01d8bd9032245920d0d0fb2311067e83b8c86833b01740008ce119562fc401a857b0a9e015c66581cf22461f7480b803b0796305c084c3eb02122d0a0c8c3d10341017602e86230c5634b203bca9318c5017665b861f198d01660008cf715ae341c02e80591a1901760008cf715ae341c1b786af09ca0cac26d84d302d215cc4038d0f0d3e333202cc6a119990006000805d00b201dc6838ccd039e2fca03bc001072e06d402c80010c1a344a02cc37b00b218443068cc680b30dec00087f50006016403b881502c630640c8819d180901de1bd80770c2a32cc1bd80770c2a00041cb84e509b610f40cec0030ff2321c0ce805c80ef01641bd805d00021fd41cb800309ca136c31b819f00ee064411087e11816071c5ec4221984e071c5ed4191872e139426d87ca80ef0e5c27284db1832010c110874f087901661bd807700ba00041cb80570006139426d819100b2067c1cf8d17192615643c8803a873f136c2728003072e00041bd819f00ee389c3c7906700ae1ab43558c9f0cd61274802898480b301640018615196630ac3fc8c87033b071c5f4419186f6181c00087f502c6331a02cc05901de14a203bc001072e01dc6738191033a33aa0c8c19106f70e5c00081b48323171403b8ce70ad2000c35783290d5a0c5c0b4858d0a96005c0c781910c2208d20c8c00300ee339c2b4819085a70fd4077845282c71abc2b782230bbd01de02e8cc9039e2fba039c05922310176000805d00e633ac03b860719e901ce000805d19ca1fd402b80030d5e1ab435581690b8a01cc673857d0a9e16a43ed82d3110e2ae42e783f514fe3054110863106f62f7c8428cf102c632321bdc0570006134c27085730312126c5438cee85a701cc000839707b9067e3fc843c82c7419c3a3836702c642d4335867b0cfe1b742e38ac680e701740008072832345946534073872e33d430681b480bb00043fa805700061abc356816900e606442b4805d07e22ae444585aa80bb06442b480730ab2017401f800100ae000c0b4819f05a6121c1bd87970e0243bc5f942d38d5a19920cfc6af0d5a134c270849b1a1a0b4c245888d0b550646039805d007e00043fa80570006134c27081910ae6126c0cf857d073e34342459082873f44dc8048a82833f341c68d83f109162b020c8c0730ab2017401f800100ae1ab40cf857d0b52420c3ee84870916405c89b8190833f01cc00087f5072e015c0018d0707e20f7455c407380ba000402b86ad00e6342c2b7819f1a0e15f48418487091606463328d0c80e7017400087f500ae000c2a8857f0c2e01cc1cf848b1576223432f81911a2d197e00186af0d5a05a440a856f183216ae2d5854a80e7000c1f98ac1091601cc68d46178afa2cbc02e80010aa215fc2d1839700ae000c1cf848b07ba2aea2bfc6ad0ae619922a8c05d00021fd402b84d309c2126c2a8816909b61ab427286af0006015c1cb85730afe12dc443854b0be210ea2bfc573072e000c35784e50d5a136c18f86ab064a15fc336861711222b3433a8aab05d6421421d46178cda1abc356831f0d560c94339867711362abc1759085036915fe2b986af0afe177c1118cc30d564494659457f8d56345c89287048aa3121c2be9082873f000c6928815183d0b4e32b8aba807700ec3d0419f8c32344a0cec605036906462b48003183a459465b4077872e06d2039ccd90006222c35786ad063e0c940b485690a96164c2c782eb193634c41698aa880bb01740008c4503221fd402b800309a6138424d857300ee01cc623419180060fc41f98c4b102a301a03bc6ab15722b1c25b8ac3224a19cc62840738afa01cc5978c0680e7000c8b28c3c80bb00043fa8c4500ba1ab43328001188a0e5c02b80030d5e1ab418b832502d2313c1628a870322005c021854b17ba0f7460391870b1a313202ec003062e134c19284e10ade15cc8b78c4b189e126c1f88ac10cbe2a7a000c05d000201cc3508cde80e7000402e819d00ae154431593390afa16a43ed9067194e29f45f4405d8afe067468e8ce700021ab4355819f0a6215bc3478d17093a317c5fb805d00ae00d4039933900ed01ce03986171a3101ce01a805d0aba015c2c1839f0f361e8c80b870106f201cc1f583f701d630645a1c2210179067e2bf819d1a3a00046688ce70c9a000c35786ad062e134c19284e102d20b1424d8c4703220acc24580171542152c5fb859d0386324a000c0010afe1a8c7c586b4800300042a9854f033d) (ReplayFast.packedGroup 6 0x145c81687c680eb09bc8ba405da00211a40cf405782c60b4c0d089512002067c02e846500ae06840b182d312a201a43fd807500ba14d41b7854706da0cac24584bd07ba19944ad8ea10b463e5424f86a28657058c16981a1237a2542169c0750443148c29285190a3e34446898fea8343130c02e416380ea145c0d0816300ba0db43e387271fba04f435b80930b8a493a0d0c05703421f1c0f9c7271fba04f41fb86b6834301d428b416380ea145c02b805d0f8e01a41694077813e0fe202bc07500ee015c10f40798b8a0a2a02bc09300ea068403b81f300f201d402b807706da06846718ce51f0214f42a386570cb2058c27788e71fd6001c281868f12aa25343398f7e82c7068403a807706de088486b883709e2058c3e0422180ea0db40d08f8100ba151c25b8ebb0c1a3dfc34d8f7883e70db47c0836f0832181c8ab41d38e4e40a20d0c46300b901de03a805d00ae01dc232819f2002130c4a8407780ba01d402b84c30a6a151c1b689510cca195c7be405786da015c2928f8080eb01740d084c500ea074c2238059205a01da0e9c19d00ea01dc26184c512a101de25e85350a8e121c33287fb0f8e0db432b8f8f19de33b429281f280eb01d40ce87c7097a01da03ac2210f8e1fec0e9807484431c9c7ee844706da04f404986b70b8a10647d782d283430174223836d021208840d0805900ea1f1c3938fdd027a1adc04985c508320b4e261893a80eb111c1b7851300ee13dc27a84b710de255403a893a8343111c25f81a1127501664a8894709da0162110c10900ba01a43e387fb03a7121c29a85470cca1314223836d1f5e203c378813d0126074c02c906509a612f40f9c6572002111c1b7801f002e0db403b88f312b60f742d186a30cda19cc33b82c712ce24248b68343209501de03b851283a700a400f8017004a466c65484bd128106862758058833f213c02d88f280ef13d427984f1088e0dbc1b8807712c106763938fdd03234c2409e410987e60fc460840698e4e3f7409d848b0d69017600b802500ba24ac0848069107202e404f8bf50e4e1cbc3e3881119521adc49a852506da38441f885231c3101a60ac806882c70db41b98fdd0d6a193424d406980ba24ac03489350a261f1c3938fdd246a1ad435b88ab0b8a0a0c32c828b11b5042602e892b00d224c425d89350a261f1c3938fdd027604f435a86b707de1dac24484b9125d01a61b7837109e201a40b18931097624d427a810882c713c41b7837109f2042649b80778bea10ea034c05d1256058c22385170f8e1c9c5fa8469107101760348077088e0424432852300ba24d2084c4f708ba24d203bc36f00b213ac49a84f709ea219449b80758bea3b72034c077088e01d429189350a2601a408487c709da1c9c497848b0275058e291893482130db41b9851300d21f1c32687270276122c24d892e80eb01d403bc36d00b213ac49a85ed0a2501d603a893500af148428e805680eb111c1b6851700d21f1c32687271fba04f435b80930b8a33ec32b892e80bb145c3e786f302a20d54488405986e20db49158e8b082d015e1b68cf319ea146c7f5403d89160df201dc04f00661cfa017c5270871000e02d898a8003000401d802f00064cc4272832b062e136c269803d06fe07ca01ec0010ee200ee18b80011cda12640018b09266100be00084bd097239b2000c003005e111c000803b23120194084800115ae32cc0b4800100761ac42b98a8a80770164653802f007a015c01d800115ae01646598981202e1f740cf4059807a000456b803b005e015c02c8ce7192600d42ac83f100a20de43cb870100ba01d40e18cd080bb000456b803b005e111c3fa80f101e630b43f08c1880b301643a8800080b300bc01e803b00ae260480b87dd20ee01640e78c8a80b3015c01d803d005e260480b87dd20ee448c2bd87ba807b000456b836f007600bc22387f500ae1abc3568169007a01646758d17006a0fcc60e805d1a46165c2a585731a4a01dc64b81c700a232dc3f08c3101e201d437c90171dc2312a03bc05900020174691800300ca1ffc65b405d80b232dc02c802f000201dc64b800323121784223805c80ef0164017803d19d60fcc60e800115ae345c01d8035088e1fd402b81c720ea30c43f08cb680b300f401784470fea000c40a816300b20fcc6074059805e111c3fa819c807b00bc22387f50342000456b802f088e1fd40c8803b006a000401780570aa641843cb90170e021f7402c8077007a074a03bc05900ee00ea02cc03b005e111c3fa8059039e058c66a405980022b5c01d8169196632dc0e3856f0d62321a000c02f088e1fd40008059044233f202cc00119c2016467c802f088e00ec1ee87f500ae000c1f88ab9039e332a02cc03b0002338401a802f00ae016467e855907e20de43c987e706f6080487a82d319fd0dee0008ce1005e016467e83f1007600d402b855906f21e3c3a3856900061abc356816922e6005c2a5858f0b2634046478a7b19950b4e3068d0480b3000456b86191a0900ee01d800100b100ee000803b17e108860b18caa807700bc22387f500762fec0b18be883a70dbc01784470fea1abc35681690ade058c4c1854a834333ac0cec163194d064668b8163196504263ff805d849e1ff201dc03b06de1abc356816917ee2ff42cb854b0ae62ffc3508bec8077)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31fc1598c3680a341c415882b5187d013e0008c73181e082465b403b96de40045e040339966000463d8cd102f62fdc0e480330076324c028804f0a8e01c468e807b0e9240ec2af8d1b0aa60f042a88ce680e31ab418f86ab064a166c1748690809f05ec01d8c93000207846688c7b17ee072418f832518be0ba48bf403b802e000463d8bf7006633440e486af0d5a05ac62f804f00e200ec37c86f7202e40ec833862b0abe341c68d824f0d62152c67c85790739093e0008c7b0ae215ac6738e3f1a2d01c65fb854700e2339c1e0855280e305ac3588cd118be013c0008c7b0066072418f83250ae2346c2af874305e201c43158d0701e230b4400824f0e81151e31585468aa718ac68345518d5a15c4486454794ee341c5fb83bb19f10abe6598caf077232aa0ebc00106520c5c1178ee506e506d63068625036905ee0bd8cdf03ae27f469c869d0aa234d20ebccdf00021ab418b86ab064a347c35089851a6a1a44298854682f7154c0bd8d050fb20c7c19287d482f7005c2a9816b0d5e1ab40bd8d1f0b26152c2ac81d7198d05ee66f80011906300c0e48033077a1554635803b0df240ec157817a8ab3337c0008c831806072418b83250aca159c61d8d3512020ac454e4553863e0c94174455180021ab418b832505824c922a7ca9905fa2a6a2a3c2c1214d0abe0008c83055e314a2a1c5310d1d07be2fa81ee8a7b0d547eb82d6835b005c19f81f5052e3b8c780813909423a4401593d9035914d619083130581084e0238eeb22ea45aa058c173042502ae00b80ab016111b600b856f08d914a600b840b0071149e8098ca88a3b19b41e7451b8f1632e225fc1f504da098a24fc3430da1114e7278eff1e9510e619c826b2005015e27a8056839b4c0c0df81cd1e25109e1b08ebd1b1a072479043f986c207921f9c4f524350f2e0e781cb1aed0ed680f8ff2873f0374130437386520dca195c3b90655023e04786fe86f736bc1bd8db486ff178420940fd820203f401c437d86fa0dfc7d9869d1ec50dfe34d86a11ee10df67b78fbd0d3e3ec21bdc3b51b850de6061809302190dce000823086e3483c906436f8b2a233a1b6c2f522510b861de8da48517001c96d4221838239720f9c65b1fd1067e183834e82f34d0c3d9848e80d30cbc8d6405f8bc2030c336921480bb17d43194059851e0be433b82e080af113428a402f84d64032014cffb1f5d00962c388c4802f015c00b802506de0dc41b982210a4a146428f83b31a063414274402586da149428c851f19ea33cc7f5401780ae0dbc145801707820ecc1df8db51b66189c6c44017851601740178179005e015c1b7836d002e024c09e872f1022007c6db8025076e36f47f9819f01fa392a012c057005e0dbc1b68f970c4e017a00fc3c322cd005e01780570052007c00b836d004a01648008377033e466c20c85c50d6e203c378813b0916055c8aa892680b300bc034878500ae0dbc02c81f30e5e204435b83f71c260edc6a441f3805e016402e85430a7a14d42a3923517ea22f4427827d03e623cc169c17d06664b7c7f641f382ae4dc4493406980d207cc02c41798376015c1b7836d0a2e1f1c3938fdd03e604ec09e86b50d6e00dc049855d0b8a106401e87970dd605e437f865911c205f44579211107a0a1c02f428b86da00bc1458f8106de3dcc02b8da5077a3de43138f2e8517015c1b7836d05160b4c7ba832b878a368a169c36f06da0a2c7bb86271e590a2e02b836d077636bc02b83b907760db46d380570776189c1b68d8680bb00bc02b828b076214f429a836f06da0b4c6d28db1076a0172169c3b10a7a14d41b782d307660efc2da8db285a70ec429e853506de0db46d183b90b6a369a145c02f00ae0ec429e853506de0db4169828b0f8e145c1e083bb078a16d47ba428b80ae0db43938fdd051604f435b80930b8a1064445806f107a053c0ab886b21622452169c02f00ae0db444b806f109e055c49383550f0a1c9c7ee813d0d6e171414580930832251a145c057076214f429a836f06da06740f98f73077a01762da8db6805f00bc145889700ba11a400b8029004a007c8cd805706de0db442780b9013e01bc6a38d511a8a0ed43128d4a80bb00bc02e895108e2067c15285350a8e199c1b6837306550a2e02e802f12a20db41b9828b05a6251c195c4ed09350b4e145802f0a8614f429a854705a61adc74f8ff30b8a22f40cf88f3020e4632169c02f0a8614f429a8547101e204437886f317ea48d442788bd02ae249c1a987cd06062424479833323590a2e01785430a7a14d4014801f002e151c012864d0cce1ad4152880f1022067c37886f302ae1184493919b0f9a48d448488bd03a70a5c19991b2805f111c02e802f0a2e1f1c393813d01263f7435b85c506da1ad43268cfb08d2210c90888b300ae0ec429e853503a6223403785b51fe6169c4738dc30c560a2a0e9c6b70b8a46347f988e6805f005c01284690172015c1d884470a7a14d401781d3065620f490888af0a2e1f1c7ee86b71fe617141698027231a16d4445806f1acd0cae0f9902883a7111c0e9402f888e00bc814407780ee2fd2017c7271fba00bc7f982d2805f015c1b7836d004e3ddc6d783bd1f0e18a401742d390622fd447040799fba01e435b402f86de0db47998625005d06860b281670ecd0176223805d02c7) (ReplayFast.packedGroup 6 0x13dc1a981a70f061e240498fd50f02051c28a80c3088e0432229cff311d10cee35583491fed0c9663c88be864739441a9401d8646007418780388647007419b85370a9205a419186450cce0c9445188d3110205cc76143258c8a007419c833d064a23d422988be864b14dc2a48667003a0cf419b853f0d2219141918339067605a4192889d118221f40b986751de10c9629b85490cce11ac42a887b10fe13f4192446b82d6065c77e445391a222640b58169032e05cc75544018bc2114a191c01d064610042e2833d066e0cec351846f0cb223d427e939f0f51100619e83370d0e023c18f831d08d61004335846f2452196447a446f8cb2234a200c46f183644d427f849108011a8e32c885a8d0f023c276846ba50a0d7e32c88dc864b07a484d404f88d6497200ec01d06be1a1c0ab8325006614dc2a4866709ca005401180b7009e02744ff8c1f08d640d404743258a6e152433381690cbe20b463f803302e60c94413468786be14dc2a4801d0cce0c8c65f435f803a0c5c01cc16f02d20b0200ec039003a0cbc32286a306be056c343435f865e1914351801500460d7a351c5370a92199c0b5816910f60c8c33d435f86be1a640ab80b686bf05ac0b4820906bd1a660b581691be635040df8de48d0f05ac0b6889302ae209c90887251faa054442a84f724d2428c43e401d82da05bc19681570039023e32c865711c500e60268ff70072023a33dcec305633bf40df8d90811f0cbc04782b102d205ac0ab882902e60d7e6b58eb503863aaa158c1571059023e0b5816903b6055c4134039809a3fdc01c89ff08be005401180eb016e0cbc0b581690c8a023c6f28df31bf206f443f82b10525023e322816b02d2098404780f31b0a35ac0de8d7880730d7c7a4401d802a007401180b70071095e0b6816f0662095c6b8832c8cd71964477465f8cb220b204dc331002a05b40b480230502026c12b46239146462c47e461782d605a49aa45fb86aa17be3c2854b8e4e3f742a545ed82d605bc98d45d585ee0c0447b457ba6862462271ccdf1fed0c962d993768647196445042998cb221fa133c68b21ed098e19f826684c3027443d425d85d61c62116c6870af507860bf81da81c327dc33a89cc802f005c250832506723c040fa832f06463a441318363058a0b040be860d04c209740b481ad213233044bf81e10c060c8c09a832f01c228245578acd2576457a0f0c4dd09c612ca070c13526a60a6200bc0e106720c947f2832f1fee07d40f08fd10312010c00b41e181c208b4163864d0b8a4c3a070c3251dc60ce47f281f5065e3fb4117818703c2136c0709044884f016c4f041e1865e07d41178339064a45d42b7926b1fee0784746806108710976031806504b905c621385d5039605c22eacd6b0b57073c75a4325865e0c9400082c08b53006400780b88b434ab4934459786421af22cac4611d95161e27b926888db07d425f826d04ba3fd4236822e8aff44c41a9457b8a0a1b2a115c5c5049d05e609081788437086c115832c8af30ee42289079223115ae1638eeb19f5157e20c81930dfd1566402880f1faa1bc40a3855582761fc409e455389fa151a2a8c725100a152e09e86b70126171460d45479faa204c92686c30186178467445218a120f9c2fd8440802f005c2ea4009802e002226ac01709a9136e00b92a4892f005c9c24445802e44b221ec0172191102e00b926e880f005c783436f802e4682178c0171bf90bae00b925485d3005c8e242c3802e3cf2157c0171cfd098e00b849684c3005c2054251802e470a0f0c0170bdd077600b9230836b005c8d8417b802e423a081c0170a9500ae00b802a80e70cbc988407184f20982028c3b9206201ca019c17b036a0c94355831f0206094413181e1006601c42d1800103ba29dc83980510b29098e174874a84a30784019817b036a09445f483c5195d094601981e104a2098c34f8bed077a10a466542638066078460083bd08523402128c17b036a078408180330b4605ec0008329063e077412e825104c6321c2d186ad1856090c65d86131d7612bc15742638066040c03886ab152e19b40bd83cf0a4a2a52128cca30d3e330a0f0c1030066168c00081e10066040c038817b04a21aac019810300e22afc18f832504c619b41759229154d098e3558033020601c41e78abe84a3149455e424f89ea09420d8c4f520d5040e12780330b4600040f2810302f606c427284db063e0c9403d8061088a184c21e424f82f600cc0d884e509b618ac30a843a80a3075c0bd852100020c5c35583250aa2187c1618051154a29e4551804f09ea101c8ff8a9e820705ec01981b10b4600041948317063e0c940da933903ca093c53b836f0c26187c2a881d704c60b0c081805114f2013c20380bc849f05ec01981b50b4600040f2933906520c7c3558abf0a4a1a5c55e84f50a261f1435e8151140106d629283610d2d06c619287d9095e0c7c176901b189209d4192831f1892168c00081e480f7451c17681b080e3000403d807118ed01ee00081cb038a31ba038c1cb0382322a019c03302f6189c019817b0d5e1ab403d93250c4a093c0008ca318e601c45f48caf039206d2127c0170c8a4e420daca9d07820eec65390e5195501ee18b8325187601ec47d81b480f714fc4c940718002328c63982b1197d0146000805118ee)) (q (ReplayFast.packedGroup 6 0x42dc48e40a1801209dc137815f114a09d444188350a8a14dc0b5801502d2008c2ef80bb1226173c0508ded1c3e37d431381c11c35057e0a1800902be09bc1aa87850e4e07440b786b083a317e410183550f0a3f743c1816b02da0744102936b067e32843114205917e462c4a4420382d605b41a28b9683a3219c74f885682df0d543c2872702be002413792b502de484442b416f88be0f841aa878302be00242fc826f04ea05ac0b6936b0aa60cfc129907b03a242dc0b788b483a310d4482416f86aa1e0c4098f1509fa3f540a2924d0f121e043c3875319a642dc16d82dd12ae223c39085151fc2081407881d082bf00242fc814304de05ac0b6885110520d543c187851fba3a7c41d92b507c2117c412936b067e094c419907b216e211a0a1c00904ee14040ae80e702d605b41a38142818f143c1a69296811f06fc6d04009818e1aac101827f050214fc29b854902de023c461888302be04d41a48009044223dc0cb852f11ae14dc0b585490cce196478542218e32057e101827f0502023c44188c3106a031c2a2853f0a6e15240b48e3910c2032c0af819711ee0d0c0ae84ff0daa1b4471d86110441057e140816b1c8a1b540ae414b82d605a49818d831abe18441218dc8811f031c101827f05020b240ae833b0666089c112865f011e114c726829906020d5c3c287271fba2fd41af86b4818f080c14080c7125221441aa87850e4e3f742ea85db027a1ad4049864d0e02393404740c784060a0406388c3050220d40af814b10c205740c8c2d71faa15420afc83502da05a4489930717ea027c3978c111022171411b83331fe6235a0a5c2810bb6052c40b87271fba04f435a80930c9a1c0446b8e4d0af5052e0a581531245052e285816b02de13d436186c10bc219b4909814b05e6473c47b40c785920d543c28fdd0e4e1e0c409820303220804977813d02761ad435b80930c9a155c2e2870108a6023c32982ad0e4216e42e887e31c9a057c4a18823018e11b42c086dc8323080c100815f103e20ac1aa87830f0a1e2440987271fba1e04164884b09ea031c35a86c31fc214542c085570c76178c36e87e303221742101c5450a7e14dc0b58549064a38e4269836106b20d743dd84d51056080c3a084e31fee214464f823d0bda20ca101c829002a05a40118c8119ba02dc6108039040620b226ac4d306ba0d641b0801500461f0426a8ff7016e1cf461044d582d6327c26a8cdf037a0a1443e47c1864a152429b85450a7e38e4269836106b20d743dd816b01961f042718ff7193e13540de828510a91f0642b8015004602dc04e8c208f7730cc61a8ff689a70c942a485370a8a14fc71c80150046057405b82c910c220d445288c30196484404e8dd70e4a1b547ea82d712510c9619284d3002a008c05b8151114a35a49428c0d1226171472687a38cae2462269c15110690c963d184d3086a0c9463c8850864b1e8c26984351f960c923d1c2c910963f2c45c44d38a1e005401180b709a61eec42544d386c21854310862b22a2134c3e087bb0f451f067268559011d134e2859243106a229446190af1226484c765814b09a63fdc2ac83348f770d8436c86bb000e39d43dd833506751eee43085490a6e151429f8e3910ae21dc8c588670f6717d43f547a38a8a14fc29b85491096232c45e90af1285138e1b0835906ba138a3d0cfd50b0d0a6614c915485c70ccc171473f9eaa3d841df8f5c8cbf20b432f873e8f37204c8d38f148b7b18d42de86368f2f044402a86da81a7015403e80d28f270a748f3479180ca1e2a23dc78d0fb10b9e23d87c2845308a410c82e688db13d440e4373862e0cfc356846d012609b41b987078b8a30420f7c13503dd013e276804e8437000410d41f389ea465a01fc12103e500f601f803c803f0efc00f452f8a5e1c1a3c5c00122d9180614186008ee30cc498e42f186360bc21b9c31706e51d460008c7289ab000464142038412080a11ec243047907be22f81ee888b140c22240418e62010224bc43d09a90ca61a1849685e30ca4178413988c21e3489e8139026e0eac055802b071241923a7c3e108c241ea3a4c29f0c951d1e28180c48e871e2c2894601816618023a0c16d02de1aac19e832c84af095c00e46a389ee200c1aa80ef1fb1175697789488ab3009c02d452f8baa235c17d88d284c30984701426382d605b4131446f8cba194c2974453859223bc047846f11a61f343c287891fba1e0465484b908a511be38c82c911de023c243846f21621a8a237c82102be1fcc35a880510223f5437987cd11a61c6442d84f7028e3f0c02a81110ab1023e164808f0e8223bc35a880f102210d43c086f311ea32a428987cd11d213dc469846f10b51d06047873f860646a238cc16b02de31f2382c09320650b2625d82c90daa14fc2a4908923ea4b6a380c16f02d2441a37cc47502f11bae19980388d63484445f42c98a7e152434782c902d60bba164c16f02d21bac4ae890b0d621f348d487830f0a193432c8fd50e4e23d48af887705920ccc45f921102aa2142375c16f02d21bac1a987830f0a204c3938fdd2382468c8d4813d1fe61714326809311d20b2460d8333127e029445a46eb85fa23fc321c6730c851ac617e890a8d231b5463c45018a0247f2343d01119510cee09a833a8cd7154c3c1446f868205ac0b78c6088d7) (ReplayFast.packedGroup 6 0x10dc5404317871e03f4431836904ae0dac43884970f0a1e243938fdd0f0204f435b851701261714223930910d20f848268316892f0e3c07e835510c50dae1c780fd10c60da443c825706d60d9c2798ca90e861f143e787b50de6128c453866d05aa217c1a1918326e2217207ec177071e0da407e445b88b60dbe1b7825680ef095c2268076871f0e3c12b436984ae0dac1b484f50f59116e12b84f309ea257a21ec0930b8a1652174c46121f1095e05d825712ca10f449282e909fa21cc0a7884d00b63fe447842e9817610f4174441d87c2463a203c3430d061b4a15dc28f05f20aea12bc0bb080e213402d88f104ae116c4a2843d124a0f841a4850d026a1aac1aa8fe120021e142e2894f0e4e13b43e1813d08fa024c20e846d871206ca22dc0bb087a249420392ef1099101e0a78257817610f449286ab10e6095c27d8959080e49cc8d491a3034e253c32686590b8a23c402d884d0012251494283f511764c346178469236e0a0c4838895260a23340cb8ef885d30ba4492425786d20dac3bd88050f0602ec21e892506a6179c203825712b110f605d843d12b20dac1b4815110e613ec3bd880502ae213402d8ff311e110f605d843d0972253a21ec0bb200210f4478445387460f8422d9332888b112428a443d80b6055c42644278f1a12dc019440ba21a12ca203c0bb05fa0c0c4838d7b11e10e56472878d11bd0e3e1b5836909ee1eb21b8c34920b50dbe1b4836b0f590d163438ff286771f0c23e816a84af0dac1b3825681fb054443c40bb817613142608344817702ec0a984c105ba21b2062c689240102ee05d82dd01f902ee29284c10976131427f833b028202ec06285f901ca04e41d787d70b364f3c1be40bb81d60f8422e84eb09fe0dbc8199135017618145f5436f81d60d9422e836f072601140088c1b19d2182c32a436f8a6614c42b385710d1e0df21b2c3e108ba13ac80e87b325a600448198cb507250cee0ac833a86bb154c2a8433b89820cea07ec35d098224e2004c78d0012036407e435f801e0e421aec4c1098a056419d835d0689095e12b87b686bb112c03b434585ba24b219dc2dd10810ca61c7838d001e0e52192c65b02f10c5e43c886d1f5e4004408885d0de61f346bd885e85e70bf4939407786ca0da403b42eb8cae4552174c36b06d238bc26542dd86ca0dac16cc65720de3eba164c50925fd0ac613f81810b620792157c05b13b1070e7b18dc303863c4a14cc2991f0e0edc7cc429987860ef47bb426397aa40045be426180ae09768098bf484af0da41b5876a84a7151c3c1425188ba1fda121c33f23ed08f603187d68347068c37b4227a086473a112c4f509ee29ba110c5db005d08162138b6c827313fc22e8ed48013002409c4203801209720d6c009035902ae00480aa83bb002447d41d18012125a0e6c00924c107060048328837b002422241b5801210f20d9c009081505b6004840682d700241b7416980120baa0aac00905d1040e00482ae81370024128403980120772015c0090369008e0048102803b00240154015868e0d0c0d94009802a002430b8154802b00541838154802b00540ab801d007200240b5815502d201fc0dd853f0a6e1524187831704ae16d426186650f4619ea00ac01501360054375801d801205ac0aa816900fe152446b932502da0c140de8ed0802b055400480150046007445280b7106a027434c41bd82aa00240b582b082ab0024322815482db196446b415582da053c0aa416f800e31e20aac155110605bc413816d037a226419d815511060b244498009002a008c05b8335000e09820dec15511060b2421a889282db21540aa8883059242c44494155801205b40b4801d02aa0cc40498707046105be004816906aa4e1c3c24155801205b40b490e70039052e18e84dd0da1050e0529274817f38347af83f51ed102ee90683711f460f0c6de40a1822200dc069408f8e3e3c340478ed2801302840828008814302fc0e6815503820024234816b02d202ec05085950c2242fa05fc02300120a0c00a80bf028607340aa816b02d237dc6f881bd1c19050e004828304f2050c44e80a5118d050e01180090506005405f81cd02aa0704004846904f205ac0b480bb0142052c308816f028606fc0e48f0c839b189c0b4815502d603220a1c16b02d238ec75981430486231a0aac00905120a1c4418ea7039a002414381c10406002414381cd1026074463c88990a1609e443e828310f607a40e084690a8a14dc16c8d090bc2223c21f9213074622242ef8155110a173c44984491f4d07460e6850b00120a1c1448883050621ec0e0861524260742101c6e3110107360048287050621ec144888308d207040e68615217e1884082859503a10736004828710aa0a24441827910fa0a0c43d81c108d205ac0b4810506aa1e0c7ea8813039a080c44c924d019e090c6c18eb31e2237dc10492451e2e1874789420391061ecc0e8d18b111107360e6887b0a8a14dc0b48eef1c42477410488991f6e1ecc2ef41cd8bc217d48ee889883830404004416f82d605a478c8eef037e37220afce9f0b9e42820a1c6ff1be20fd477640bb82d605a4310861d014307349818eb3038e3ba2004c16b02da002413b826f028617e4101815f10c220d4452892901420f8422f80bb04a64dac72440bb84062184131907b11ee))) (q (q (ReplayFast.packedGroup 6 0x333c12980a100b62de402b835525de40047f0878517962f442e2861684a7015c0ae80a104a63f841aa85c50f0a3f743938fcb072a04f40498e4d1f5e2c4a129c0a104023f841aa85c50f0a1c9c977813d012611b41c0825306aa1e14393813d01263f842e28e4d06aa125c3c4878119722f4a24bd0010fa613d45bd438186920dac2fa87b317f2117c1648edd01c6133c20c859b075e0e0c1c081b321d60742236c3550f0a1c9c09e809325de3f842e29155040205bc1298e4d0f121e0465c84e284a7125c129438f8aa243d21b5cff916e1094e0458bcc84831aac28687c308fa0d24236419b8bba199202bc0a100ae094c0cd805b16f209049a08b188483066c0a88a7104824d4c5eb42418dae09020cdc0a10ba2066c227815106d6028490f8b0505ba130c589419b814209dc19c815106d614543e287c70e4e3f741c7832f033648446958b1b0b2e28621c7d211071d174605080170ba2111c226815103ea0cc413b85d50bb6088411880b50bf23f9c72f84388bab29940bb935317991746198827702a20dac12b851486d713c403386d723e509761a3828a84a74a5c02b40f784ba145202bc05701ee054412980a100b62de432c815114e22d3c1b58d6916310dae02d8b7906620a040cd934717ad094e050825306d628ac4d28ada86d717541b5844f05ba0f5c53584c314b9094e05083310bb60a040cd80670ba228ac5a885e704a620144078fd50de21e04926813d01de14522f3c3310bce02ec40b87a91661174619882810336019c2ed80a10bd20b74311863b07ae29ac2e890db1c9918ee31d8ff3044e20143d08a488c7728ec7918b588c4729cc5bd93450b0d185e39385ed88be0f84920904c8bd3176c83585e78e4e4a722eac17700cd0dae28a921b0f8a1e8450c40f781422cdc5d980f707ae295207bc057014203dc57e8bb308be0f846b48c0d0cae17145d6836b255e488c5cf844f243503de2ed8bb30a160dac5da922305ba03dc5d6436b87c2117c5d983490f6617d414582c901c63b745b1859b075e40049578bac81ef176c1f084ed009e0dac07b45d18d6a3fcc32691ad1475172e87092108b2b073c9674057814216540a88057169e2f2c5388bf50e4a3f540bb82d717ad015e050817700ae2d141eb8a648b8f4bdc5fa4057889a097402b8a7316a2027c0658fc48b73027c04e8b0c8b2b02845d98b37174e11342ca86f514a916560508bb317ea1c9c39787c71022015c7f98bb516c6156463c457b89fa3f848aa83550b96171c3c188130d8247742c0863b0bd21fbc29f45558d5a413a2a9c33f0d7915463f3853e80ef01dc3cb40d380ee034a237c07708dd152603b85548a8f01dc374400d80ee00322a2c0770db514fe03b877c8a6f01dc3d3452f80ee1b82271c65717a513765a28bcd0a7a299226ac4910f85134e60d91ab2065132e140819a89470d0c36a92da892f01dc2268b45179a24f41aa84f522aa3f843c1855710261b0c36085e50bc643d431d8fce81ef145473087c70f9217847ee871124261adc06185c521da03da22dc7c726f21f3a1cad21117ea2c321c7cff315d10dbe06187b286d7113c5cf43378d461cb212bcfff0f8d094e7f98b248293029471241438b9e050a050c0a112f2054c4f982530292095c4eb425384a602844bc89f509ea054c4f9425384a627cc050815312f10c5e3768ff285bb1bb47d74257814225e41a4828b1ff226f2129c257029302840a88978814302844f9814913ae13048aa865713d909062fb814b068e09bc801926d17c61aac198938924a24a22050c50f014205040bb815c847f32543d9414982ee02864fa80a1135a13f4422814913ae0d5475787830f0a3f5440992f1249a1b0436180cf0b0209042f182db0ece045431f80770d6a1adc12985570ea9052605089ad13ea13f40a48fd510264934361824105b9052611f828106621c94402813d1fe61ad435b8093137a19340a4423f93ea02844d6899d03d208fc4eb83550f063f5439082db25e2493408a80cf019a01dc1aa87850e4e211412590f3027a1c7405186e085b73f5440982db0e4108fe4ce80a1135a07a44fa84fd250a279c11f82dd9faa204c39082db051a272c19b8f46847f1f142a8851313e502ee19782971a5602ea08ec7a91f9a1f32050c077014226f411d89f5108a08fc4eb83550f061e147ea872725e2493409d813d02320474069425380ee0d543c2872722aa3f8409e813b0b6e01f4374846e847f08fc0ad89f2814327d427e80a1133a08fc4f9815b13ae462c1aa825313cd08fe4fa84fd047e09dc12bd05313ad08fe4fa84fd20a6275c19c8cb90f8a38a411f89ca814308ec422801713ae0d543c187851faa1c9c978924d027a01dc050813a802f09ac00b40fd861e3d1a06dc0770cb201547f987f3101e044408e86f1026204f4880871c8177205c78a866d1b9d01de18b80bb069203f412b82c90cda0dbc2798077123e1a2c47c828b11b20be49c6407784ae0dbc27980bb062e0d24164866d271e01dc14588ea80ef095c05d831706920b24336938f05ba01dc1458a8101b620ba16ec0bb062e0d2416482570cda4e3c16e86ab026a0a2c1ca43698f1211249d8436786d6495a05dc36901760b744a940bb86d202ec4a5836900ee214c0a78316817703f405d86d9062e04d41b3845b0f1a00cc1d18d0486d7) (ReplayFast.packedGroup 6 0xbb43428022845b09ec31282b10ab219a40f181ab03a2075623f8598811300940a88021088e09ec28786d70c4a184c2ac851703c61f143e3901b10263f7410f92150cda010c37a8f151fe62ca2021c09f09610086012827b0042195404984bd0dae176c32d821f089e00ec281837f21f10086012835b04f60cc428784bd0caa00840218e4b011102e617782ed03aa3ee2044c02504f619546e280330a1e4dec84080b90cd202241164043897a00cc25684a9095e010c176937b02fe0c8430c82308aef145c93d87c6804312f4019802504f6143c0f08e4b0b5209ec0f18021043314ec81741e1895a12a480d81e1008500861ad827b06624dec1fc9081212602e410c802126bd08b683d822d0c0e18340c08576845b140c83d804308fe06d20bdc233046a05f40c0832102f608b408b45998d0a1d222a8c3cf177914460ef8599205d010e27780b92126444a017c02f008608c2200c4011cc22a5a0e3c6ff038e36640df8f02838f072428841c3838615446d081c71e1917fe8c48d568ae301840f1455384d607d41989195005d13960a8802489c30af427444018dea1004504446da036478c8cf91e9242910062008e6087c70f8c37a8a05237627ea1f1ca9123762a221bbc36100490b5611a856f045d0af6270864906590a662729335006508b623f8649200e008a0cdc0110ca903e64e189d5057626d2020c5ff0459009625c850f02ba03e402083e3004a0af463c89c32452276a020c50f02ba0f8c02080f9004a0af463c819b089e12f45a0419b87c631e401280f90ae239842f0819b1ed90106287815d07c6009415e80f9097a11b40208033090231e409a850f09de15c42a983cf1cc219b42f082d523320a6490a861b0c5236a40b542d59d4a3e047af82d506ed15c60b18bb08aa71a8c5d145078a1e4a5a1f1c02700490dde5c18b8106ee2dfa1c6c503211217d425781b081f303e428780250972057424085070666066c82d831909c60b041d581870c750a6e0fc83e281f312e4287815d0536009407c84470a2e05bc15e87cf0de6154c2b840f9897a0a6c07c866d079e0e34389816313e103e628784bd004a36740ae829b071a430c07c85170f9e1bcc3258571079e009c7528f5f1f020b5430b465b866646022b8c7cd139d0e36287865b02b901061c6857100810a6e25c850f0536057232fcd7b14890dee264851285370a6c1aa42bd86660a5c1a091e7057a06ca14dc7850e4e04f4049802506f6176c22f8419097a0a6a1bdc65b0f121e0428b84bd06f5196e0b78024853739b4970419b81be038c1998481003a061c05a85fd05824b8414d819a88a717d4229463f97624d0c5b345e98ee61f1a211cb9d26862d721b3c4af06cd06c61f0845f087505e67a18e4f01e23652012c4b9004901ae13f85b10c61009682b84bd004a1a1c3c287c70a26132427a8645261a192c035859702f226d2035c65f0e5e20442f44025804a19a422f85db0a1e01ac36c81b10b2e108c35e41b18a1e1b6433481b106063dbc32d851b0d6106c633481b1086a195c01d8423889e3eaa0d8c43516ed01ae012845f0bea3b7425792568087010c84a40258a1e05742118c79004a1a1c0d88644804b12f42118c79026a19a428784ef093a00cc31f85970d321a8c2368fab23320f3c7b78e6f1b963e7c75482d500d643cc3cf80248c7f108c63c873b06f710d41bd44238a1e108c0ae44b194c6400451b44238a1e1b6498684bd08461a1c31f86650f0a145c289864b0892132483f81791371108e28784ef0d2e04d436c83710bea495c258930d204e4b8c3348503093a12ac27484230da2165c35e846d1cd63d747ca8fa91e1e3a846dc858300de42f2368c6d1089e1cea368ca4306a61e147ee8b6b0d691af65ce900116b91a6634c8bb08d6300ec2278b770496455415982b5034e1bfc049898e8d4709845cd4699a0022d9a322c64513e11a2e92692d723b91a1e7ee85e88ccb1f1c3e787270de6192c32f93431369197e9a187cd1365192e4ea87cd1391191680089c08c7f277c80089b68c7705ac0564623826e4a1a24bc96f200225da056c497015a007211bce6d235608da30bc9c506ee271a2f4d07f0d69179e31586251aad03b670b8dbb01da39622eecfaf145117560be827f1fa117463fc904a8b2f196432b8b608547181c92b41b7854614ec0db45959f5e27c22a9d229086a270a24bc497003915462ca81c289c74ecc9db847f0965123e32b848e85c336dc00f82e11ee50dee227844d17790a6614c837a89bb36f49cd8e5a892f05ec86c446d889e2902134c47f0c950996134817d04c90e5617f9120871f0a048a6401b80360eba1b5d2fd05ad04c609890b90019094e72887cc8323155c1c7405780ae056c02b80a10322140412985fb02a64bbc8aa8fcb179a0dac532864d161a13f4199811d235a2e3a129c057032214045da825300ae06442808bb501422e9c0a98a5517ea13f4392928510262bf43d481f504de154c5c2425382a60d7452a419180ae02840c8825325de0d543c281530a961372129c4c102a61b5405084c506ca4bbc8aa8657178d06461298bb5166e015c050815314aa064416b92ed174d094e02b86d504a61304262815306c9094e0508057166e2e9c04f869114aa032c7e2844b098a2e7a02bc253069a015a129c25302b90e062d8923284a7)) (q (ReplayFast.packedGroup 6 0x87e0888548835f0f3c3bf86790cfa06ba10ac331099504ce39c881b026508462ef924883870a5c0e14189826a0b8c0c4929283c3040454041c39fba49fa0c4c17d06660d0c14b8135200e06240b492570ba22a020dec343051506be3728536835b48d44ca41ab8db218d2044c673079d01c613c80dd0bf210fc7f3808900e1036e7f988051faa4bc406d924c835316c42ef417f81ba4d920bdc0dd0bf235520bcc469036a18ca0b6c5cf246a0294392872b05261c843ad821082571124226899681d30e8c409850309263c5426f910a80d7176403540e5826a090205cc333237102d635682e6815b005c02b40899a2a1e4201ec55d007901ce19981ac809b48d45804043836a06f2017c717001900960158fec802f0094198801704d60ce41b18025002e00bc135833103ea176c1188221016a17e422f81af02da10e431880e5026e1e2a017c025002e0ce413581f50662013403985550086026c01781ae80e7009400b850f04d6013436b85f91d1a05fc017404d809a04ac25040178972005a02fd2a10f8d005e01282810662017c00b8151229a01cc056846d24ed01ce012828100be02240be80728113005c012805f050219a483f8f4c80bf009c0128151002e03a4140850f0cd2191424b805f07560ea41d1803308260f3c456907f0bc219b40618f6d02f2189429684e7011202b48c485b50ad219ea044c61906b60a0419880b9011207840bd4179802e0094074864502a2125c02f828102f217fc0564179804a0a049bd82b103c600940a88017092e03a4322835b0662017c80d859f1a2a0dfc2aa81d080bf104c1e7805f115903a60bb8024815b26244b4803b89ee0b72010d0bf0935005e00b80210ee20092010c021007606a400b8025066213942ed80ad0c5e1e646c0845f262a17c41c7806301d212f42da40e98a0614cc2b38ffd01d244d2056c0210076005c0d4802506621c2c0bc8cc707fa10248a6850308da188c056403b897a06a400b802504f64c540d48025002e0f84198827b06c60c74281831f07360cf418d85e10bb630a42ea8093043e113c209803a835300940a884bd045208540128151002e08b40d485031e5200847a18429066245342368e8303560d8c0e1831b0c3608d20d5c15103560d8c25c831909c508b601283310042054400b93890636085479482d51fda453411681e30ae206e4817853b0cce0df2116c02502a2005c9c4831b00420cc410a8f29046a12f430d8f43045311342278b3d07ae296a10ac021002e05e438584470aed06de1e58dc2835312f40128017036e008410a8151035216342da8f29045106a600b81b7004208b4219842d0a0617c431b809b0d5a11fc274850f03510856198914d04b6054400883630636425411a860503c506de0db8021002e183c0bc41b7804a0cc400b8021229a06dc2368269004a05440108017042a111c6ab846d0bc210020dbc021002e00942f881e3205e16a40db86090ca909a60128021002e4e6210ac01702f106de198823506364e22010c2810049005e0128331004207d41358017036e08842ed80b50462085421c8e5f08be3f9a10ac5f9004106de0128021067209ac0fa8331045a08542aa8043036e026c0174215804a0084135822d0a1e08540db802f0c0e05fe30f833903ea0cc414c832d02fe06a625c84ee82ff0cc400b81f506720af4281910d09d210cc21c817f212a004c323840a82ff03942818017067209ac0fa8331045e05fc0b68553085606a46b741b7804a00840d7c5f91d19010e0d7804282ff004c0bf81b6805f09ac0fa8331005d08b602686df0257171409542298ac64d320b8c505260103a626784b2804312f40748171088e009401083770662143c10a85590c3e05443cc81ab00c2179a0b8c229089e143c012802101d21564281837706620544008822d04d205c46ab91850ac109a630c860d26b608cc9409096845b2a3c1eb8a008453143c012802101d208542ac850306ee05440d58d6323121fe403090aa842b1b5c01241cf8ff21f92074c5030042009428786d70ab203a42238613039e179c8c4846d09ae1b8c28b87c50f8e3f544098fdd097212cc336822d07f23c540b18b4c839f05440d5c3a50a2a1f1c7ee8ff315121bd44fd40e98a1e156401286d706ee00cc0108655012603a4226844f0356073c3068e4b0b224d747b691890b6a2da42b286590cf5073e281897f1aae05c48c4846d101208a425941ab842a2afc7b6927909ea17848a240e986ee008478f81ab1ac603a48c48e4b1e7106ae01280210a1e156436b84e5074a14543e38fdd09720f8a056c0b5224e02b2074c1cf1b15010e34682ee804312e4010802504f60cc402181510a06176c3cc80630ae218340d8408d84b6078a021c4bd004200941ad827b0662054479486df0562010c258857103c641743cc81ab0b0d010e012850f066209ec1ad802102a23ca436f85590cd213bc15886d7006602342b886190b5a08d40e8832104d219b42568043089a113c2a840438a2e087c3e287c71faa3f7411680431e2a027c5a4408d8a0603a482e808d09c1161e2aa809a896318642d6837f046912b640b881b1fba1ce43c0822d167a145a010c4b900410fe67f98a1e845b161c1e78ff3147d022613d800f02fe0fe469e81da8043022422f802081130084012850f045a02221bfc32103f2) (ReplayFast.packedGroup 6 0x32a42cb84b916c50aa67d78b82818305bc0a7819302a20302107c677139d030606089db079e48a433690c31385030610782a9015a32a43e287c70e4e0b2c55b82ab01822e22155c67705550b2e199827f25410aae3b7875f1fde0aac2f080c3027a374454642ab8ede1d7c17f8fef1e124752154c20f1602484439387c71952015c28b844f097a2e8a107c20f04f70224056420f841e1474861420f89ea48a410740c186820302107d21f15dd07ce1e784130cf219f42f181f2841b3f74393813d0d6e024c2e2856a84070ccc94d41f389ea144c3e38727243e2fd40c8c4f50a261f1c7ee8413049e1ad40d08190835f07a46548413079e093c3e287c70f9e178c33f85cd0e421c9c0d081af022604ea0c9c14f0325078617e8b56839f02cc2ed898f0c01072e03c87c683870a1c92f4197979a19dc5c941938326065c4d184351652070c56880ad09e632a416e87c716461c9c7ee86b70d6a17143268bf5027a2c8404980e581ca33ea0e1c193032e268c21a8b2923162c846b48c0d0cae17141f081cb1645065e0cb8193086a05bc4d841b38ce6083a0cbc19302de065c056833319521f143e387cf10261bcc0f9819f0f9a2a5c59a817d0385065e7e5843515bd064e0c981b3039e065c4c841cf886a270494291551fc226e483f85c507c2072e22f84ed01ca10520d9c197032606cc1aa87890f02145c226844f1f9632a45718ae508a6015a0d9cfcb086a2bb20c9c19306aa45543c187850f1219347ee878105d610d465480570902072c1a483711af60b240d980c30cda0b2c25c89890fd227220e5c4b90b29064e0cb83550f121e040c983550f0a1c9c21a84b905d605bc9088b1680bf017c6544197861a02b20c9cca900ad06161479397083d05c675391a326de069a047c47127490056144801480a31bfc0c6855e802b014400a8141071d00560288b65011e2df400a8a3d27ae11c49588ea7027a02fe7ea8813012606143454051811e09e400a8471050e0a0c1f580eb00a22bfc4908b39176e2ad40b980bf074a2edc36c865926a23bcc5d984b90cd102fe0f485c50c1618840c6820d1dde1d6c2f185e5101a02fa028c279002a0a1c1418051150a4dd454a81e905520d4456487830f0a13b439087591fba0f1c15586b480a30c0414183510f0a3f7439380150552014458a80ffa2c217b205fc5c5031a1acc37f86530cba11543d7853e80a30c0414183510f0a0054238828721a217141d28173060200542388ed30c4e0142047c1e1011e2d9413c8b2705062bac1438015147a0dbc07f8615017e0d6c0b8878316f23f5491c40ff802a023c13c8b2706de0a0c5758287261602fe0f48b6515464c7c5ad834f032e47aa047c287272a09e400a8471050e0a0c0f0808f15fe2ce40b981e903260e9405f930b050e4c7c07f41938b8a182c31085d70ba6475c1019360811f005423882870506023c1d28193017f189c13c801508e20a1c05f4193a616023c1808283050e03fc0b9802105ea2bd207fc01508e20a1c14183a51da5023e180835122b61e1200ac279050e0a2414180150c4e187473e808f150a2a8c5628a9503263a7c2e781e9100a476c776408f85060a1c00a8e7d0c22189c3148279011e43c4719401584f20a1c1448283002a03fc0e58a8515462b1454a827b1d3d072e0e781cb03921b646e141cf839e0c045758b7302be2c9a07fc283050e09e4144832d03263fe41724051850e09e4064918901d63b4c7668d6d0dfe014476486210a56014c07f8de706fe15e2172caff02e6073e57f840117510186030843e83272a1455a8ee7158900561448105002902fe06485f5039d00b60858f5e80430f9450d4015802a0a0c14380210c52189c73e82e508120c1476980bf02e62c3a010c10b04f20a1c141801501d617d417281cf08120c1406481931ece062c016840b1032040489f802088173d947ae873f08b23d520e7d189039e10fa204cb6502ce0cb2028c0510dfd100659c815f83d2057a172ca8505ca2b12196caeb16e63b9c5b242e58b9e10020ffca1b07ca28f200ac2830029014676680511d910056143818d0c42187413c860b0c72171420081ff002a03220ffc14b0d9a063435580c92626451c1728019066a07fc1964401956a3f8c55143fd90323dba057c0af24b10fe6234923c80e311a403841b583a206d42df439f84f217e41cf43a583264e8a1b6c0ab07490bd617a836d069e2c643c2872726864da21f2c173140d0f8e1c48416878f083421e820a848f091c0ca83a6874b106420d838907ca00721d1c111023e034a1cdc4fd26d90ba628480dd05d1059e181816685d3180c174438f829e28f21bfc6ff07ea3b3a1bbc297257902e626187d8804b02e401241f983f2170a1b1c81923f10d6e0cf8aa284f707a413d402584da07d401242658686460a0fbc3c700a614bc3b4402584ca0092048c1f701210cf6973801c863f09f462a42d384fa0b4a173c0a515fd0b8e17e912882cf0c1c551416582ca059c39042d588ea123a15ec4750ef23eba14cc6e5001900a601491c085270c1c3e8427b82be476c4024269867e480a12dd38306a504ce099915e84a71fa43c18ca48483044c14a86e70245033e8e080ce846b0c1c9394231899a13448e4422da312030c995413184e63212067d2f1249a3c5408880cf0cea04c2114c67504a5)))) (q (q (q (ReplayFast.packedGroup 6 0x10465484110f8e1f3c0948fdd0de60d540ab82a9035e06f41b84109854a009c020849d195210443e381291fba031c1e381bd2162058a063c15700cd01c61e786790811019e1528027008213cc060806700e2487c16e897680e30a9401380c10211019e1528027008213cc02f8067052e01c40638ca90f9e1bcc1aa8115065e07f2063c5cb073101c665483d70f8e40b44cd406787ae32a420887c702523f747d789c8804f01c406381910972035413980270326333c94281fb00ce083483541fb94ca07ec501419184e6009c0638193199e064417d9285086a29141748a4c85f71f3417e8ee70f121e046548a6500ce144a139c0270326333c21a83e4818f031c013c19300e2333c013815714224a14528825d8972295412ccca9049f03fc3e34145900a203c7ea86f10289064e0c9807083f7067c7498ca8832713dc15284870a261f143e38fd50e4e3f0c27b8131229d05be3c187850e4e04c20a2c14502633f540a3816502dd03561398297034a09648e3925f003a03540fd8130832312e403841639602022457e4071999e01c40b18a1704ba287427a92250d861b042c084f5244a1b0c289824f0f8e16dc3938fdd027604f435a84890ca248bc1f7819082c701c417d823b054a034427b819302ae058a0c9c2dd1335058e16e8afa81a313dc28988ad08221f1c39381a101a205ba038c193199e4a140b1825d00e23a6c65c8a69074a144a205c43514dd0e9627883e1239101c612e816302ae4a140c98ccf14a229647c98471049e144c2e287c70e4e3f7409e86b50126193420c82c71dd6060c038416383260bec667850f02ba0e940b14193854a009c0ab8192881313dc28987c70f8a104445681a10e42015414c4193a16200ec48b8192874b0cbc1d2440182de4bc217dc0eb004d042650b8faf05ba042440784f509e62854378814d05f6015a1f2c25d14390f8e97880d3249908367ee91bf04190f2e25c8056878f3ebc57941c985ba294a0dbc1c9036e36820e4c1c9266e3b4a0e4c1c907963ba21d2c6d72651009e667850f207e141c013932887471264979404d809a2eaa0d6c1ad13a505360a6897c80cf13cc03382e900ad0e360558418809f0f84027438589da0f8406c80d701560f8c00e41f38d5614242214041808207cc0ab805685eb487491a426184c225aa0f9c04102ae07ca112c16f028907ce0f982cb097200ec1eb883f032507ce02080c102ae05dc00b84b903e608940b141f383e62872112cd69243e195c11241f389ea48a428987c71fba1ad416e864d00d2291a0b1c977070a0b7205ac32f262d010606080b50082015c0f9816321620bd21adc5f50c690bd68c58a1906660a0c95141f394aa2e9c27b8057250a2bf41998283254241aa0b1c041016a030453290b1174d010602090b1097202d402084f702c613dc45684110a261f1c393810903e5058e16e8ba4822b0b744ea4041818202d408a84b90081026e3c28789033a4ec2020c16302960bd421a8041021229ba020c28308d2001c2fa9089008218cc340809a85eb298c21a927314d20bf432f414b8296462c0848a1682c70d543c287891fba1e04558814b089a145a0a5c2eb14c5045606080b50972294452981099f5e202c3d8865702c60b740848fba816b0bd4858835b05ea0b2c48d84f707d60b745d680b5176a0f3c20981150ce219bc2f18190822b07a427b8513082248a41e78413049e1f14338866f0bc617343908537022a1b9205ac5f50516001c284814b03621b2c1a180b522850236046863486ff07a48ea435b85ea42c417a84b906b6140c27b85130f8a1f1c7ea88131fba1a2c1b8cfaf17610d6e3d98337818622b217ac0c105ea295419b835186aa1e1407fc7271fba03fa19bc2eb14d50cb6033905285eb12e417a9057065a414c1758224865b117c00387b30bea422402086810072040431942fb800e0e3217ac4b914a6195c0b18faf05ba111c405880f09923e4c3d886f1091a001c8448041027a0dd434080392641064e27b8411032622b2172c50308c24792165c2cb00be0b940ab8b1e85cb017c06090b1143d0b2e02f89a305ca2b4405682cb163e32a43e288132382085459442cb80be268c06082ca85cb017c06089a5143d0b2e19b8a1e85570bec89440e5840e04f2068c4f70f8a1f1c7ea872704963f0c0a383a30279017e072815701ca0cbc02f80c101ca0aac19782cb09ee144c3e287c71faa34ac14b84b901a10b2e27b82cb05ba2b62165c4f705ba487c4d542ab82ae0cbc1558a0b00bf0a0402f80ac85570aac90f896c855713d40bb8a2e81cb0304072821f89ee453c7ea8fc3028e0b7428987c70e4e07ce0d0816e81cb288c0f98435145e087c65485130a2e28ac0728a27096e1124512421f886a28bc10f830f0515087e3e387cf1fba1bcc35a87cd0c9a46b451041f3886a28bc51485dd05ba204427986f314561f346bd8a20832748740b7c055043e04ea068c4f701a2487c56d915f15a503962798a2b05160c7421340c1829e03040c980e502a22c7a072c151134e05bc59d84f5243e09ec56a40c1829e03040c982cb02a2030415581f3015a064c65487c70e4e3f745fa813d0d6e1ad45af80930b8a1934072859683e70aac00b80c1032605445b381f316c50aae060819305560b2e0a889b4855703040c9815115c2484439387c71ad2) (ReplayFast.packedGroup 6 0x1f1c393802b0686009c141813d012611a42fa810303f20b2431882330ad205a2028c0511466019c1a2819080a301f4224805080fb145c3e387c90f9e1c9c7ee87a50de604ec09e803708b6216451b8faf033e026435b86b514720d4c1fb83ef09721a8451d814d09e611dc3d6402b82ae00ac03e814f047603ac0678ba314c23fe406840cf804e07d413484f5244e10d45bf407d82ae00ac0a7807d174642c4530407d8056053c044804100fa033c21a8b5c819f022421a890f01b501f621a8a4e8057009c141846900fa07d42fc839f01ba480c21f913f06321f641d5810d022e00aa03ec15700fa143c36c802708d20a0c0a780cf043e034e51f817b09e60102067c4f50826144c2f087c722b618ca03ec02701ee11a4141814f01d601f406784f70a2622b43e380c3059d033e52c8a6906d24dc203ec4f50a261f143e387cf1faa204c39386f3027a04ec9b88037023203f492692f1034201f406780d281fb03f48e0819082f7414c52c413f88d20a0c2fc80dd097e0cfc09f85b3035503de2ed93a701ed05c6276836c829705f418f413f84f205ea01dc50b007503de23881ce80e313b403840a981b20b92048c4f7073501a61658b2680830a94020404d81520242024c6d506c900ee09a833a804f009c0a5804d009200ec09f806902e213dc07b8317132105c60bb817080d3052c01d8049004e2b940348a1482e328541308a1c807704fc01d83cb04b200ea06dd33d01b5052e0a5816b89ee0c5c10f414d83ee0f2205cc0dd0171052e01d84c3009a05dc0138049027e052c7f9880f00921bc43c0814d0a25052e51f8a35029625ba0a6c4f50299052e22783f2807701340a5803b02ee2c5c01d814b0092285c458802715ce0d140b5403b8076052c0248027200228320a5c027009204fc0a58171134a009c024813f029605c427b8317137505c64bb93411471052e99f814a82c71bc4908414b827e0124013803b200225ba09fc1570099022e5288b5f00d313dc18b40519ff228da026c04d018622b409f80510092022c0348ca9032104fe026833700a2012412e808a826f11841c24051809a030c7ed80490296012401380511ff22832028c0510092009c1aa878505d603fc51c4051a2f61c9c09d8fdd0ee6014435a40f7889a03da026c0490a1e01340ae4051855a05c2026c02700a204fc026813709ee1ecc0b18af915c20d147f98afd101e12dc3c0844515ed058e27b802720d61c9c7ee92351fe62d7a09bc04d027e012450887b3250a2942026c13f00a201247c98193009a04dc17a8162826f022409b404d80923e4c90e804c82c712e40b14193809204fc7c98051049e144a0c8c4b914a905ae11380da827f42c409f80490297009c7fc8a0d250a28da09fc7b30092014425c832c817311c41cf85f90e8e02e421f413789722e9a045c049004e04fa028c049004e0144045813f09ee144c3e38727026d04fe519811514a504de09b8afb26862b8209bd23502762e940908b5e811742c40288049029501463d9805080cf28cc8008a5280a301240138051088e022c7c985130f8a1f1c40987270c7e019c07e91dd0bc204f404983e1217e08ac20d406790263f54075802714662d8457088d523ba4934978813b027a1784088811f01a61d3c0f48b6305b6019a045c08b2162012409f8ff114dd022e02490b1026d014601384710a2e1f1c393808b0e764d0c09e809300a2023e143810c80a32bec559817300a1022e01380490a2e1f1c39387c5102611c40458a3316ce477409e85e10126043413c8287011e2a6c71981c6826f009c095c435147d03f69a18a52811701240138803011628fa024c151004e03f40a7812b1502039c06080e3066a064c05e85f506920b242868135098612e402b8191088e01240b5919d26b211f415092670d2a429c1c8859b106e126a024c5f505921aac00981371b1e1a24341883708763efc01184df0716126c2b98048832703f409584ed098607ba0bac2a30d9d04de29c864702e904ae07e812b029e0f2a095c0fd026e064c0d6812b089a113c2618b028257053c4cc812b098603f20d6c4f3243e05440d78137035a149c91a41ad829e009c0d689b8835f064c09b81af089a3f2c80541af829e04dc4f581512316276a0c9c193026e13cc0a781b3134203dc588419382a213cc0c941ad8ab6274a0c9d21b026e053c28a87c70e4e06b491a808b13d5064627983b4826f0d1409b413f997217a428d4137a56a0302084c1e9027d03f60a780fd199e030409b810902a24d0457d4137999e3fe406040fda00203f208ad3430e4e1f1c1bd8324821305444ea40fd999e030205ac7b9094901c609b847d03e501a63e387cf0e4e1bcc1aa8d3a80cf104409288ad019a01c202fc0fd2535009e152802701820424033804119521f1c3e787270de60d5402f871b01fe294202fc157054a009c0608109008232a43e387270f8a204c8e0814d00be019c279921f016a083410b405f854a009c0608109008232a43e387cf1fba1bcc35a864d00be0d54508405f82120a9401380c1008232a402f87c51026470450e876f065e01a41628a0f051a19dc1ca80b513f104261528027008213cc28987c70e4e10443e28067090e0a9409840c7a37e46b2033c2a5004e010427980c100ce32a43e786f306aa031c0e4406782120a94013805f00ce)) (q (ReplayFast.packedGroup 6 0x43e0ab804d016600ac06c80dd0666128426d801d0582053c73693a726b201c41a5821a814f013405982830056118406c83e10103105c26787bf1bf60072004c0b3029e040404084ed083a04dc9d081d726b201c4004833b034207da040c0d901ba053c16580d701860e7c300831703f203ac10083eb056239b482384bd021e0b9408184fb08ea48e40be87330e6e08b4393876b0ec604ec09e8081023e029c38183df0a8a16ec0f8819904990176234805c873f02cc2ed84710831059e1e0839e800f001c0b34021800e008200ac00700290ed6003929885cf001c17343a5800e2062131c00704c5081600382048007001c00140e1800e03821cfc00708b10e6e00393808733001c9594395800e240a1c8c007116d0e3e00388488717001c4e64389800e26ba1c3c00715b90e160038a2c8703001c464437b800e258a1bcc00713b10dc600389e886db001c22b4369800e2f421b2c00716650d8e0038b5a868f001c5c84345800e2e3219dc007170d0cde0038b98866b001c5df432f800e27ba196c00717910c960038a6c863f001c5ca4317800e2eba188c00716950c360038bd485f7001c58c42f5800e2f0a178c00717950b960038bb285c7001c5eb42dd800e297a16dc00714cd0b560038a4a859f001c51e42cb800e295a15ec00712f50ac60038920855f001c5d442ad800e2e82154c00711d90a8e0038aea8543001c5b9429d800e26fa146c00716e90a2e0038b7884f7001c5b24275800e2df2139c007133d09ae0038af484d3001c50d4261800e2c3a12fc00715fd09760038b1484b3001c5654257800e2a52127c0071509090e0038a068477001c556422d800e2ad2115c007159d089e0038ac8843f001c5624217800e262a107c00715790836003845483ff001c22841fd800e2d1a0fdc007169d07e60038b3883ef001c5db41f5800e29d20f9c007179d07be00389f683cb001c5a941cf800e2c720e5c007178907260038932838f001c5dd41bd800e27820dac00716d906ce0038b3e835f001c58341ad8bb24e4a0d5c5f926f906a631a863307ce06a20d0c00714ae42dc5d941358d5a1abc01140e3a7522fd206fc6e301c6037c9bd801d053a31f41a093730b3a0d0409a81e50562086c0e8862f0d061b6208bc6d9022d061681e847b1cd905b621890488207001c03e814f034201ac57f8b3914ae2ecc5b28103170e4e040c24103800e01f459c814f034201ac57f81e917662d947f9816d10162ea43d8803f175e4d64068c1370f6501ae0038b65176603440038b650cb23fcc40586ef000e0d0c16486830d1219b400a81030bea11a40e8863100d6168c09f86a4834301f40038b651766064e0039351176d06460038b79147a42dc5ad407d800e01f40ac8ff916f101f603e81590322053c7fc8192830b19dc09481848327001c51e8ea7250a3f545b9836f247106460ac8ff9000e190c5be407d9ff2001c03e815916f101f6003819102b22df4575838f08d2001c27d80150326206403e86b48327001c1718b5b09f60054243814502de1adc09f85c5056214242fa8407036905be1a9816f197906467fc800702b22de4476867309f24704014881710361c9c39c838f044a33120bdc6590cae28e20b5c0070cd20ff20a6c00703fd04fe003816716ca0c1455a412f800e26fc18189d880c3406c030902e8257195c32c8aa08233001c5b28a57170e4cf45db4117800e0d8a08ac4ff09d103f627d82bc81a717dc1a38275034a090c362825f0d120e0417840d1800e2e1c02c8a56819f41b416a4095812a1ad202dc00700b5030600382ae809f0be409740278ce6083a00bc4d9000f001c0608017004e013c135833104ae32a2060c507002d02b61f090e8809f001c068403ba26a013c1c480330075005e0568017018102b60038115019e03f401380ad068a32a43e380d3147e0a0403c411584f6009a07ec0fd199e045207ec007002e030407e4115800e03f60bb9056802f001c0138017068a015a068c0ad004d033e013801700ae0d1410f409b81260882045ce550d71022606e8746810f0c441c340678ce619dc5c440518bf20e7c06e808680833f54409879b249a08b48ee402b88c20432003c157004e001c8db8027000e00ac287813e800f001c033821e800f055c0138283005611940138067029e01442fa8089011628cc020800719524c543e38f43033a2942045c02701160d4c3c287891fba1e04654804114763ebc25b8a3881170bf438491711461019e0338027050600ac23284f700fa3fca044c5f50a12040c20381f90c6216bc0e0407d900a203c7ea86f1028e0de409e406782ae00ac1a2814f097a3fe452a405182ae014410f80510056009c141811500ce01f45d884b9068a2ed203ec089097a246c06d4067860611aa028c15700ce053c028812b061a0102033c2a5022a053c03e84b90816019a03ecff914b2022452a405194b228cc04480408057009c01591b700fa087c0288157022a3fe45ce834509722e7a03ec157004e0a0c028808b029e01f451a408b80a2053c7fc8a4e80a300ac01391b702ae014203ec041039632a2028c027050601440208ca90f8e01e4013405182d6053c028802700fa28cc7f9880f01ee1e0423c808a80fb009c07b8ff9146228dc04d87cc80a300ac1a1828b029e009c075807d01ee014203ec4f70a26) (ReplayFast.packedGroup 6 0xaf4050819503de06749a8829c833b07bc05d90b7071506560bb8188814b02940c4c07502b9029603a82bd014a0a741c786d703de061e9a880da814b02941c58075057a1b5c05d81ee81cf12e419740a580ea0af4166838f0dae07bc070933d004b00948d2407582a20de4052827300ea000c1a787831026039c0c381ee81cf000c1bc8ff923520a743268188814b05441bc80a51ff20a72052c075068205441bc800321864c643368195014a06740f740a582a20de454080e701864ae41c4407582a20de4001838b0f9a1e143939273027a0cbc03a827301fe029203ac15106f20e2c3e687850e4e04f4049800323461714939832f1ff20a740d08075231a030c1c48217035a094a0d0ca81034106b633b83ca8343054400181a0830f47040c341a585ce0aba0ccc0eb033106861bc81ef01c206768f884f9030d066604f80a504c1061e00b80a0830307bc06581e482eb025c2a2407b80f60e9a0b7c26f204105ae02d810882c7016c06f415580b62fd49a4827a829714cc2a14145a6a60a8c74f82a0822b13ac1f08114825f093c942821e825b0a8c94282a0814b02740528370822f0e943f9401782a2053c25d84b90006005c02d837924e60cba00bc11706ce2a040a8814f0976000c25c8ccf0282127400b930d0bea0e9433481b91ed63d647478e691e1635942c283a1022204b208bc151029e12ec00184b9020d042613d833b05760c5a083c6d902d5037e13d9001062d007e06f82e1003e0caa07bc4af079a492a074d0492505037e17080df07820ecc6d940df9b4e0eec7ba40d582b2002202fc05f06a9034625a8056818313ec112405f852e1e0c02f878480ab09dc140838700aa05dc0f2405581820a141448389013a0e2402a80c782c61d7202ac38902a20e14908805b00d2095c0b9820b03da07ac18584fd07021c943948fd510261db4978924d00aa031c2a380d1057211bc78a85810d85034602d8069060a095a063c7250e521db402d806904ae05cc105830b056e0bdc2e7836503fa117c02040c185020a241c48c0d070d02be275913480e7055c15e822101264d3c02d82ce80e30b3c10a81f520024d441e5832480470b1c04991de800f0c1c001814f067e09e4003826701a601f412c8243052e13ec7538fd5028e030c8da918306260c9c8b782c2800f0c1c0a7833f000e035414b822b04863d1c7534007829e001c06880c7034a1e6c753400380e60b3403880af00460a9402d83070006034c1c480c104e603760f48ea706aa0bac8aa87210f0a193c393813d0276028c12040d98dce0a52060c65b02ba05540ba402380e201cc057812f25de03641aa878521fa030414d8773000e09fc7ee93871f5e45540c0828d0c9a1a74350816921223d142d6802281b30c0c15040d186060b3a060c303054502be0398071015e030413d813f06f2196435a8d69101e097c378827f17ea04f41578093053606b40b440af80e601c41a182c880f34d0412f4073873601e4060407180e201cc03cc39b05fa016c1c5407380e201e4003924302ba17040578073025e01c4003827f018e0c0c1aa92ef05421e0c40991c100ae109c08b40c7860609d2057c30300d101ce038807902ba0d543c187850ebe0c0c03982a280f3016c0388307042e0574968838900f2074c139407986aa1e0c3c2875f00e74cbc9b1407186f201c402d813e80e30de4038805b073501c603885c102b901c61bc805b04f601c4039834104f601e413f80df0b5a16c40e84079853e0bb4342819305c901ce0fc81f706f24d1c165407183f20de412f809d021101ae1578065a50a097a030c07101a1013601c838c805b159c2b68636802f0d241644009805a3abc0358009005a1ad435b864d0b8a052c1cc8353002e1e12004c00900d60ccc14b916f06860b24344868303a100b6004806b0666053c0ab82cb005a35ec14b834305ca0b2427d80c7054a051424393b6805b055c03580170e6600248db814f0596013419d915f05ca1204016880f0de204f404982d3045a11b414183f9015e0072016c1571f5e036200bc28300f100260358333054a053c0ab804d00120ac416581f709fa005c19d87a90cea009640b881b198a1c9c7ee87391f5e100200bc2971a56205c3998f1523ba4704926866d0bc20b94061917705de4854240918900ca0cf2004c009029e01ac0ab86d90666005c16d802506ee0b5200bc00900d6055c36c8333002e07cc0128377066d00963e682fd0f0a01e40ce802c802f01ac01281570db20ccc15284fd257a0c8414b806107320d4c8d481a70afe0c8c0b787830c9a122c0498017090e03a42fe82371ead018614b832104fa42048d78fed18ea164c083860500c10096035833304da0374012825b07320dcc039406b829e055c07b82cb04f601ac087c1f70562064c06d406b82ae03dc13d9001062e053c25c806a81ef00540ab807d01ee0e9435a88110de6043c9868116826f409437e889e821f0e6c1a940f782ae12e403e40d989720c5a059c2ff067502be1998283030e02bc117831b25b6186403f40a7802e1a4c7a740818c6218dc2fa86d880571084274400981ee00ac14180b308c212f40ab810d00fa0022015c283016611841f0804d00560364040804d01660a0c01580a709860364199838309b600742418dfa814f02cc1418333014e043c0238535045d))) (q (q (ReplayFast.packedGroup 6 0x1d7c37791e106fe1a9c2f080c322c60b92082c47103d2008e7f0835522aa17143c2864d0046002a080c0d505120a1c036825f046a093a02fc05f04d1038e0fc82b101d60ba41f181f680db0a1c036814f064a035412e8227002a0a2413c831706220c1c1a78ee70f060cb4409875f01c60c7c8d2837f06de0c32071c317064a030407183691af60c32036c14f00d901ee17291c103ed01b625c80d505120414097827900f601b40b48101055e07cc14982f082d3097c17d80c104d1040674f85cf101a20443ad86f3033e040203dc0b3033a01ec74f85cf101a468c085c75b020307e40d291cc80f7097c13582fb225209a2036c01501aa04bc03691ad058e3bac261807b23f6042c2f9801e80f7035400a8279031e003c1a1829700f501b600a827901aa198c330806d08e6040429081c080db198c14b81b5036601b4007850904ca05a434485eb0b6a0ebc24f862b003d06d63318343057e06d48c186c70d1216d40db41b584ca17cc0b486890bd616d424f80c90c56451c1af801e820b13b400a80d5074604149d040b3873202cc11641b39dd645220d7c1cf250a07ca0d6c03705310686192831f044e0aac1b4419d843e0abc1a382db05560bc2059c3990165065625d802483230ec41b6418987620e720c2c3b103fd001e1e1800680df01bc00341818896001a0b6c3c1000d059e1df8006828b0ef400341438776001a0a0c3b9000d04d61db800682670ecc0034131878a001a094c5a7000d00ee276803a806b00d40b3407d869a01f2028c46900a101263488048823b04d40e6407180e201a2023c3031365000600080471a2a0f340c240e78b2205b41d7409b9c0e026c6ac8dd281c3002401240db841a1bec81240b982ee09d2058c6570cb22dda014c98d0052262204dc0f101de350a00fc3dd003e001a03ac0090149002e3ac92ca800f001c03a82ad1812001c03a800b17460ab4251809b01720fac03a8007055a02c406d80e0817301d40038b9b00ea001c15680b9173a195c7d784751016203c3d886f1091a04f41ba87048017002c05cc075000e1304156400b80ea001c156800b02a6293a058c00700ea054c156400b800e01d40058b9f09760ab2005d36700ea001c5ce800b013602c44e8872724222bdc00380750e4e080c211400b88ea13f403a8007016227440a082ad0cfe457c09481330e6a178400584a7072e04e406d40b1800e01d40ac82ac80eb056c0ab81bd00ea027405892790e6502c60ad80b902b6039c058820f050a054416e8157037a0b5c0d9833904e1039e0ad815105ba055c10281c90dae061c0e540b181ce056c0ab8205037a01d40b9809d027a1cac3ad80b117ce3f4c2e281b325f2071a08cc36b17cd039e0ad807502ae08140b981bd013a054416e805506b245445f381e901961d5c7ea824905ae072a05cc177039501d602781ae800f04c405c8075000e0bac4ef84b500ae03040a140b9a5de039c04d80b9000e128c5de40e785fa001c1a787850e4e2fd426082eb177103061aa878302ca3fe43c287271faa030497540b9823a039c08c8fcb0172284a08ec11901ce001c29e835d1f962c0c454857a823301d40738997000e4a142fd89dc81cf039c08e809b000e08a43e687850e4e152c08c411da5563fe40738007023a054c51a40e79ff201d400380e70287054c4b940e78286026c0038075216e039a0a1c075255626da098c5fb000d02e60a9800680eb0564003c0071ff20812003c00701360bf43e692730f060cd47ea84b905ea053c03a4007801206bc1a681310366001c9398353066a1e147ee8e9f0172071a098c009035e050c1aa81c705d61e1407f833481a3204c8e080d0823b06d497783550cd62da208ccbf514b62fd40a981c681cf12ec02b40e386a61e0c27e8cbd0f0a1c9c9398ff9026103860ac89d081b72e6c0718a4e817709d4090830c8137026c5bf815b0689026e05d809b171502ee1aa85ef0689026e1a292ef02b2271203ad15f05b901c6038807382ee01cc1c280e103c901ce0a880719ff207e2027c04f0dae02ec0398157004a01c413a8ff3101e1bc45fa813d013607ca039c0bb00e2055c012815126a601cc06d407182a2055c05d807102ae02ec012807504ea07941318ff3100a3f5493484b9012101d60a880bb02ae009403a80e705ae1ccc7ee80ff074a1ad203ac0db00ea039e03480e18702061a06dc2cf27160b6a03ac2d70e663f747f980748177055c052c05b0049013e04a80eb02a20cc4140914d02ee013a04ac157004901d616785c705410166027802500b2054402d83631ff20cea02cc04f004a016c02c80750cb209d413d811d09f2005c145407580b2009400180750972015c8d4809503ed01d68d4816280b30544027c02500b6016416781f505aa3fcc7fc8805059619d417c828f10261dbc02787210d7e0b7c1c2805503ce47b202cc02500b601641ca8337030e0d8a02cc075004a4cec02d827526760aec186805909720b8a03ac0250196030c02d8075018620144078fd510261bc48af91a517ea015c0c0874703e501d67f9827500d208a40c88747028a0462012c38f00ea0af4052838b01760a940ca81ef01c2009205dc19d014a0e2c14e82bb01cd02960ce849d014a01d415e838f1d4607bc05d80db053902ee052819d1d4607bc0c4807501760af20cec18900ea) (ReplayFast.packedGroup 6 0x540bf8098801b029400a805b054a00c4753800d22f500c603a803b1d4e00fc0e782690a06029400a82971faa204c92691dd018617843a7846908820fa40188f47061e1532006c46902ca4a1416687271fba04ec09e86b50d6e00dc04b8209040e19343c9802b0e420754089863d0eca1b943c787ab001a00f4106804b1e5e411c2ba80d7008500ee036803b00eb053c052403b840200ec0a7802525de01fa01dc45f0bb61b8c01d83a522a901b6062803f00ea01b42ed845f06aa092c3c187850e4e03fc09e80bf017501b6167900106a201b2062c0c501b600fc03a8071067e03842fc816f06aa4bbc061878326ae07ca06dc0c505b60e140d5824300ea0b3c1808009246e0092062c0c505b64bbc07040c5807e0384977853d03e500fe01f80c5029e0024986807d01b60ba423082a501d60b3406f80e505f6008c030825c81cb142407281fb1d4e3f542fa8875242503961f082970a120d0c1aa81e90f061d7c92980c30882178412340df870a037413440db818a00fc9868009029e035206cd28504b90356175816923160b6c06082f0818b00fc0128003018a0d5c3c2872717ea43f403f40c581aa12e4261850906860b242fa81b1018a484a06ac003014a00fc7fc80d3a4e60a3201fc03f014a09ec0128ff301be055403c880f055e031e37892d4807f031c01f930d020500fe13d8ff310161bbc3d8865904ce034c172813f045a00fc18b80d1898604a435440c7818e46dc174806a819f1adc7d78e9f0b8a0c5c157935902e1031e0a782cb03f235ec17284fb054a0b34032800904be07a405e8733047d02f63938fdd0ece04ec09e86b51f5e00dc08981230c9e0362032c2af00120192058c14f004902766de81351f2d02661aa8fe10f0a1714393813d0126082420c8213005501fe05e82ae80e7196413a40698df22aca029c07300d100d633980b0806319540868024805f163c320912525521a52015c02f1d7a00ac01883d107aa35ac75c8eb700a600d43a6857d034500d66b5802f0b563af2018c02b005e12f42618ebd1d6a1a7c3508ec71d8a3b0c895911d0c6100ae0178ebd00561bfc0988d6a8057148c0178ebd00563ae40a28d6a805731c40188eb700560fec201875120921f6401781df00fe3aac75e8e711d6a1a841688ec30476437407b82ee806300bc75e80071ad500ae6b5802f1d7a051400381311d723adc37f82551d8600ac19484af0d363b12015c75118e212542488425005500be6b580350dfe031c75c83db026a3adc8c9802f080a08cc7318e710222033c0188de500a6026404e866908e2029204eceb51cc63b0c16382b305460274238802481333ad424384991d860b1c15982a902460a8c0ba8714805f031c75c80350dfe0f6c09a8eb71cc639c40888eb5019e00c48c98de500a638ac12a8487092a124410e8ec305660aa41508123013200ba067c0d1006b031c75c814307b23adc2d980351c6a033c831879d0f5e06141f88ebf0c323b1a067c5830b163b043fc8eaa806b050c02980f1006a064475f87ab0c0a419c76085830311031e1e98d6b018e1bfc0b680cf21ca3ada063c523018d033e06383d3019d034629186fe819f076c25d87d8818f034471a80c70dfe39c41e98d6b019e05b407883eb1d6e439473181bb01b5034606386ff1ce20f4c3a88c7100c6039c6b5816d1d6e159c8728495081e398c0dd8e2b1bca0fac07980da819f030c37f8d6b02da03c475b80252322011408640c78c4a3b1a05ec09f00ea3fe4150409f817a285404f899904c20d543c28fdd0e4e3ebc09e80c1161612d42dc40bd82a6098205cc0d10f05027e0ac826081070a24041808b82b60092041c15b0041015607780f31aa5008602a802101720a0404f8151072209a40bb8187039d008614280830502093c04f81510042015406581e906c20d6405e8e48810705441428281013e00840b98055010605dc0e782d70e661c9c7ee813d02764d0c04982b50116097205ecfd50492493411540b9813a031c5f3409f80aa0a0414480a5054648443928fd501720b5c0a882ce810705440ad80cf0502020c04f8289017a45446f8828504ee0a0414480bd0106027c067805501aa02946be818b1cfa0044072806f1a7e350c0e28d4a81cb0a240528281017a118c04d8305025903560af824e819f05dc0678281050a056c02a824f04860a4411540cf82b60a04041828500aa016c0a680cb019e06fc06a8bf50e4a05dc7ea82d7039d03560f4824516561d82067c05505020a1402d814d0196020c04f80f50e1a1c3c7ea872705ae05dc91a81ce8107020c140828502b6016c130821f054205cc0bb81f30332054408c82da8107056c02a407780da294c0ad832480db0c94036897725de0d542f78a6280db0564192402389f63ebc06780fd08ea2014407811f05b23f540b286f122ba051c09e808300ee0fb48be40158202008c00a806d01aa173c1438235043d03567f08023802a03541448279055e097c2e78e9f0216203200ac0d5051211c413c8287002a04140fc83871fc20d543c2872701ca008a067c0cf1f5d041600a80d5051211c413c828700da0404082818f029e067417582ca833b0a5c0f480231f5e201402081f70f660d0c0619252831f07a423880230675041608080d5051211c4143806d002a0b34082822d0166195c7d788051016)) (q (ReplayFast.packedGroup 6 0x3627580008017146400040078016001c6dd81671b81001e003816d1f41002e7c28dad02623dfa004c5230001000e292800180060094004805100c2000c012800102ae0192004c00900160072004c003012a0022005c00301290026004800104be00340fb8003002e0b2c0128469002a002c087827b052e471c7148805019d002e004800104be07e40f4800d059a002c172807b032602f440b400d82ee00fa004c00301c100060018025001200341a6801f003a3fe40008274803f007c001802500a2005c1a684b901a9007e001802500c20142006c00d069a000c35d801d004a000403e400d869a1aec006801d80061b640128015003a02cc795401d8006009400486d90056140c01d801d0006009423480150bf206a48e4401d897a000c01284690012005400e80810c6a16f42ef802d0ade007c1d58510803b12e471580312036000c0128031075600cc00a803703b60e6c29481830902007427783e9209100ee001802508d2005404480a9097201d424080ab011e035c046801d0b4a070a015c0030db2009400a80a68043371c7d381431f39005e058800380060544027800302ee005c02d802100b2010c02f805300560584026803b0e4a38a4020405381d606348598e7d03163f9c0cd404f809e002c02c404f81d6015c0018177002e016c02780731ad2073a027c04f0006016402d823900a6032c612404f809e010a02cc00302ee03ac02c404f82a2000a021c01704d2016c9a082ce8077005c02d818724220a8a00bc04f0007016c075815d000609ec02e86590676005c0aa86b500f20abc405880f04fe176c3b686f123a63ed409e40178076000e07580032352196400b403b84f608b47f9880b0dde03ac001865901a200ea00bc0eb00760d54977878501fe0a82005c4bd0015003625e84bb00170034052800b010612e41d28669001a0094005804f069a12741668f271b223a240378e67113e1c8c3ba8309024235a412e400d82ae002e01984b9002e1274166815d007e03ac004804300e201fc14b800b001a01dc03584ab276e0c54056407f8cd2041c1d2813f1d52372c0dd813680ef021c01982970016460c9d9800d063a11fc056806a80e3055c08b800d237a0c5a021c0510db100c6018804280db01b404589d280db01c4036897500ee26e4114807f138e0c1c4c3910903a626a406e899880e300944f584a300da25d44e382fd225201c203fc02524e60d4c05c89e480ef022c7fc89d28047008c038c1950141008e011808b1329008e036896b00460302036c1530049017e234806d08ce117c02f8025009e016c231844703323f1409e80c301961cac03887110bf203ec0378059009e482c097405f88ce017a036c46702ee017e2348e7480bb01740a8803e80bb054402f814f004a0174052827b00da3fcc03c80c7101d01b60a78025055e2fd43928813002e01ea02fc14f004a000c02e8353246e1e1439391a3034e48442e280931c9a01fa02ec0b101d6054401dc03b014a017a01dc0a5004a01b402e827b1f9600ec151406d862e3f2c01d825c80bb4d0c393878506aa058c012405180da01dc2fa8469002a02740bb80990b8a024402890890c32171404b82c906860c3c18c8509221e0054608809327660fe410c81e280a301b4004817708d201dc01f853924ce0174174821100a10176004807702ee00fc933853900da017496d85f50a1211a400a809f0c32177c0f181b921f1027e03680770bea11a400a809d8c6216cc263406d813205dc03b806d007e0e6493981a0812300fc04e405d801202642fa850908d2005403b83430d9214e4933809100ba177c2e290f9036208f42d9809d8732468a04cc17700ee0b9418b806d059605dc01f8faf016a0cea04bc17700ee01b401f807d06760b2c18b82e5275609ea048c01508d20d6a03bc09702ee00fc048806d01320b2c03b83b52351026604e8099205a1cca04ec03f05d60cea04cc2f3014a11a42fa92090012120400a803f0a0a097c7d78805101e1d7c378813d02760694051811b05d23db40d880e30186035c80d837f003a497c1164097812205dc0528015007e0c5c18f82fd034e468c04985c5001211a412e80d904120cb4015841908a639b203bc65700ed02460bb803f00eb01d47fc810880eb0e6c069827a80db05dc0a780a5007e017e0128003074a46a40b5404d839e08ac0b9827480973df470a83f7007b082401e4043813a3e0201ec09f15f100e601e803902da059c6cd403d9ea236640038f5a8073365c0988f52806f36847ab816d1ebd00560ac8014806300c409981431b5d00c66da816d1eed002e25d80a5001635ec00a81570db2120414b84d108d20ea41d580310c6a18cc83d856301ae16d400e92e7095e0c3c8c1403180160eac2348231090210dc25784b905de13bc8c480ab011d002e00a81571af61b6424084cd099e12cc3468685097213bc238803902f202a4016804c800300fc01d8075001a002c0528469002a016c15282cd00be3a9c0b28813250a0d548aa8fe10f0a155c2e48727027604f401b8209040e00ac39081130c7a1d9437286f70f1e1eac29b803d041a16247978ef91dd600040dd8d8b24763cd2005c0a5054a0b341bd81cf03ea0b8c0d78ea701223f540a3915d024e049401881e506aa07a4066915504961e14390864d001618f40d6403188d2) (q (ReplayFast.packedGroup 5 0x34032800f000e1f5c11e85a9001600fc844804f25b6005c18c830f058a004c002801b1eba367c0b68f54800b016402981d90c3a09fc02a8005009600840788d4e80170094001802d006e0024000800d0fb2003c00385910fae00ac2d4823d003e015c00582ef002a00447de4015802a0b1c8fd85b503b205f432a806d0046009c0a44015a0fe165c01a809b01da060402d400b805a00ac0008025006e0024001800d000e1f5c2d48591047a003c03287d9003e015c00e814b0e961ddc2f9868f053e42948d6800b002741fc2cb817b09f6026c18184dd0b420604590400b8b46002c02c81d90c3a09fc02a800500960084711400b854e1912003c00f0002009401680370012000c00680650fb200ac00f8057002a002c01c8013000e166c0a5874b0be61a3c1d78795235a150403185a9023a10bc3168635215a088c13f80c9005204ac7c78fb102ce1372009c00d0fb2422402792db0bea00f49338319061e18b431a82c5215a088c13f80c90a9e04ac1818068801f0004012802d006e0024001800d00ca007c015800f002642240278744802700b41d68007804a019401687d900ae0bbc003805d0ce6065c9778026801f00343ec80570fae08f42d4800f224a0bbc0088fad1f2205b46e640118ce6065c013818109b9003e84485f5005d00360188e2b0075000600a800b00060074004802d0056009401b80130002010402180310022021401d400180ae00349e783af0032003c86e804d016e176c000400d801a447c00085db0f7a0ebc3eb859b06f9003601987d91cda003416387951a661a4c01a8d36807b002400590890bea166c7e4401b81f20bf40234013806e00940158048801b003400d840d235600f4009800f01d100f61ff8730802317e4008403b807a017c01d81431b8500f67d18f97028a36f201dc14100bd00861fa803c802f499c3bb4005800a00240018020800b00240018dc7000a05b40018fa6800b001401d8051008a005c00083e10016003426a90490035014668b8ceb0ace0772022c06500063e3201dc03b0006371a01dc0610262001403280091a1600ec25480508077001403280091a16006c2488050803700ec0288045072614cc298801b0909019601b802d0651018609880091ef5017e7cc81311b6901763498067000d016e18181e080ab1bfc02a8dee80b337fc79f80f31b21014e6ea8e5701e63572000c0af0001014608a8000809f128c000404d89a60002024c0490001010e09c800080830944000403f8a02000201dcc1b000100de2608000805b12ec000402b82b20002012c4c50001007e0ad8000803b054c000401788ba000200ac51f0001) (ReplayFast.packedGroup 0 0x1005a00ac00f8057000600740048025006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31361 : (runProg 6 (evenMask 217) (s31361,get4 s31361 0) p31361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h60 h62 h64 h76 h80 h103 h108 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u14 Z1510 14) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z5198,Z1095,Z1095⟩,⟨Z1957,(R Z6024 u68 68),Z1957,Z1957⟩,⟨(R u103 Z2832 103),(R Z6980 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z201 1),Z4266,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u120 Z1242 120),Z5318,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2122 109),(R Z6398 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3037,(R (R (R Z7332 u24 24) u75 75) u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u80 Z387 80),Z4492,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1424,Z5463,Z1424,Z1424⟩,⟨(R u109 Z2411 109),Z6596,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3359,(R Z7579 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z922,Z4787,Z922,Z922⟩,⟨Z1750,Z5654,Z1750,Z1750⟩,⟨(R u49 Z2586 49),(R Z6812 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,(R Z7747 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,Z5223,Z1133,Z1133⟩,⟨(R u103 Z2004 103),(R Z6098 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2881 120),(R Z7033 u64 64),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z263,Z4318,Z263,Z263⟩,⟨(R u93 Z1299 93),Z5345,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2210 u44 44),(R (R Z6450 u24 24) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3067 60),(R Z7374 u75 75),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4533,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),Z5512,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2478 108),Z6674,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3427,(R (R Z7637 u24 24) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z960,Z4812,Z960,Z960⟩,⟨(R Z1791 u39 39),Z5712,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2626,Z2626⟩,⟨Z3649,Z7806,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1164,Z5247,Z1164,Z1164⟩,⟨(R u103 Z2027 103),(R Z6196 u74 74),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2921 113),Z7099,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4370,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5383,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6486 u24 24),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z7508 u24 24),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5550,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,(R Z7665 u24 24),Z3493,Z3493⟩⟩,⟨⟨Z993,Z4837,Z993,Z993⟩,⟨Z1831,Z5773,Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R Z6872 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1197,Z5276,Z1197,Z1197⟩,⟨(R u103 Z2060 103),(R Z6274 u75 75),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2982,(R (R Z7180 u74 74) u75 75),Z2982,Z2982⟩⟩,⟨⟨(R u103 Z342 103),Z4436,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1383 u31 31),Z5432,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3320,Z7542,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1652 80),Z5601,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2532 49),(R (R Z6754 u68 68) u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3538,(R Z7720 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4863,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5974 u68 68),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R (R Z6920 u24 24) u75 75),Z2787,Z2787⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1114,Z5207,Z1114,Z1114⟩,⟨Z1965,Z6046,Z1965,Z1965⟩,⟨(R u120 Z2869 120),(R Z6986 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4278,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u120 Z1247 120),Z5327,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2146,(R Z6406 u92 92),Z2146,Z2146⟩,⟨Z3043,(R (R Z7340 u24 24) u75 75),Z3043,Z3043⟩⟩,⟨⟨Z395,Z4496,Z395,Z395⟩,⟨(R Z1434 u12 12),Z5472,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6610,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3382,(R Z7584 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z927,Z4792,Z927,Z927⟩,⟨Z1756,Z5662,Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R (R Z6820 u24 24) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3618,Z7759,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,Z5228,Z1138,Z1138⟩,⟨(R u103 Z2010 103),(R Z6122 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2885 120),(R (R Z7056 u24 24) u75 75),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z276,Z4329,Z276,Z276⟩,⟨Z1310,Z5354,Z1310,Z1310⟩,⟨(R u108 Z2217 108),(R Z6458 u24 24),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7396 u64 64) u75 75),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z531,Z4550,Z531,Z531⟩,⟨(R u93 Z1497 93),Z5520,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6684,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,(R (R Z7641 u24 24) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z969,Z4817,Z969,Z969⟩,⟨(R u103 Z1808 103),Z5720,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u56 56),(R Z6843 u68 68),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3675,Z7812,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4029,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R Z1172 u24 24) u31 31),Z5252,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2041,(R Z6214 u74 74),Z2041,Z2041⟩,⟨(R u113 Z2939 113),(R Z7110 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z306,Z4401,Z306,Z306⟩,⟨(R Z1358 u74 74),Z5398,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2302 45),(R Z6496 u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3244,(R Z7513 u92 92),Z3244,Z3244⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4618,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u93 Z1595 93),Z5558,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R Z6723 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R (R Z7681 u24 24) u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1003,Z4842,Z1003,Z1003⟩,⟨(R Z1844 u44 44),Z5797,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2743 62),(R (R Z6880 u64 64) u68 68),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3761⟩⟩,⟨⟨⟨Z147,Z4219,Z147,Z147⟩,⟨Z1228,Z5284,Z1228,Z1228⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6288 u75 75),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7245 u74 74) u92 92),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z347,Z4446,Z347,Z347⟩,⟨(R (R Z1407 u75 75) u92 92),Z5437,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2328 109),Z6550,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3327,(R Z7556 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4768,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5608,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6793 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3560,(R (R Z7726 u64 64) u92 92),Z3560,Z3560⟩⟩,⟨⟨(R u29 Z1044 29),Z4871,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5984 u24 24) u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6949,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1120 u30 30),Z5211,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z1969,(R Z6058 u92 92),Z1969,Z1969⟩,⟨(R u120 Z2873 120),(R Z7000 u64 64),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z244,Z4292,Z244,Z244⟩,⟨(R u29 Z1266 29),Z5333,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 Z2164 108),Z6426,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3047 u124 124),(R (R (R Z7352 u64 64) u75 75) u92 92),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4516,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5480,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6626 u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3395,(R Z7611 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z933,Z4800,Z933,Z933⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R (R Z6826 u24 24) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,(R Z7768 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4000,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,Z5235,Z1143,Z1143⟩,⟨(R u103 Z2016 103),Z6152,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2889 120),(R Z7066 u75 75),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z286,Z4341,Z286,Z286⟩,⟨Z1322,Z5364,Z1322,Z1322⟩,⟨Z2229,(R Z6470 u24 24),Z2229,Z2229⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z7495,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4568,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),Z5526,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z6704,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,(R Z7646 u24 24),Z3460,Z3460⟩⟩,⟨⟨Z983,Z4825,Z983,Z983⟩,⟨Z1818,Z5737,Z1818,Z1818⟩,⟨(R u120 Z2667 120),(R Z6848 u68 68),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3710,(R Z7841 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z5259,Z1181,Z1181⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6228 u74 74),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u62 Z2952 62),(R Z7120 u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z322 u39 39),Z4418,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1368,Z5418,Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R Z6512 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3261,(R Z7519 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4656,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z5576,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6730 u64 64) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R Z7689 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R Z1010 u24 24),Z4849,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u108 Z1849 108),Z5838,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2757 u56 56),(R Z6889 u24 24),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3765⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4231,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1232,Z5298,Z1232,Z1232⟩,⟨(R u120 Z2072 120),(R Z6354 u24 24),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u60 Z3004 60),(R (R Z7308 u24 24) u75 75),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z360,Z4451,Z360,Z360⟩,⟨(R (R Z1411 u75 75) u92 92),Z5444,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2382,Z6564,Z2382,Z2382⟩,⟨Z3337,Z7564,Z3337,Z3337⟩⟩,⟨⟨Z883,Z4772,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5619,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6798 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3574,(R (R Z7732 u64 64) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u29 Z1057 29),Z4888,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,(R Z5996 u68 68),Z1936,Z1936⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6958 u64 64),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,Z5216,Z1127,Z1127⟩,⟨Z1973,Z6080,Z1973,Z1973⟩,⟨(R u120 Z2877 120),(R Z7015 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u14 Z256 14),Z4310,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1286 93),Z5340,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2176 108),Z6436,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3051,(R Z7358 u75 75),Z3051,Z3051⟩⟩,⟨⟨(R u14 Z465 14),Z4526,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6660,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3418,(R Z7629 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z942,Z4804,Z942,Z942⟩,⟨(R Z1786 u39 39),Z5701,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6831 u68 68) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3642,(R Z7786 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,Z5240,Z1147,Z1147⟩,⟨(R u103 Z2023 103),(R Z6184 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2893,Z7089,Z2893,Z2893⟩⟩,⟨⟨(R Z295 u78 78),Z4350,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1329 u30 30),Z5373,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6478 u24 24),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z7503 u24 24),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4595,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z6712 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R Z7661 u24 24),Z3465,Z3465⟩⟩,⟨⟨Z988,Z4829,Z988,Z988⟩,⟨Z1824,Z5754,Z1824,Z1824⟩,⟨(R u49 Z2688 49),(R Z6860 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3719,Z7846,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4201,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,Z5267,Z1190,Z1190⟩,⟨(R Z2056 u56 56),(R (R Z6252 u75 75) u92 92),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7150,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4427,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1375,Z5424,Z1375,Z1375⟩,⟨(R u109 Z2319 109),(R Z6524 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7526,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4675,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1640 80),Z5592,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2528 49),(R (R Z6737 u68 68) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,(R Z7702 u92 92),Z3528,Z3528⟩⟩,⟨⟨Z1028,Z4854,Z1028,Z1028⟩,⟨(R u108 Z1858 108),(R Z5956 u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2773 120),(R Z6907 u74 74),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3774⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4251,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u120 Z1237 120),Z5314,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u109 Z2110 109),Z6378,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3011,(R Z7316 u75 75),Z3011,Z3011⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4471,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u60 Z1417 60),Z5455,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2394 45),Z6580,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R Z7570 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z906,Z4778,Z906,Z906⟩,⟨Z1735,Z5638,Z1735,Z1735⟩,⟨Z2575,(R (R Z6806 u24 24) u68 68),Z2575,Z2575⟩,⟨Z3591,Z7742,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1077 93),Z5193,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u46 46),(R Z6010 u68 68),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6971 u24 24) u92 92),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,Z5199,Z1101,Z1101⟩,⟨Z1961,(R (R Z6028 u64 64) u68 68),Z1961,Z1961⟩,⟨(R u103 Z2833 103),(R (R Z6981 u24 24) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z207 1),Z4270,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u120 Z1243 120),Z5321,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 Z2128 109),(R Z6400 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3038,(R (R Z7334 u24 24) u75 75),Z3038,Z3038⟩⟩,⟨⟨(R u80 Z388 80),Z4493,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u60 Z1426 60),Z5464,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6598 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3372,(R Z7580 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z923,Z4788,Z923,Z923⟩,⟨Z1751,Z5656,Z1751,Z1751⟩,⟨(R u49 Z2587 49),(R (R Z6817 u64 64) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,Z7754,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,Z5224,Z1134,Z1134⟩,⟨(R u103 Z2007 103),(R Z6100 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2882 120),(R Z7035 u64 64),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4322,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1304,Z5347,Z1304,Z1304⟩,⟨(R Z2211 u44 44),(R (R Z6452 u24 24) u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7375 u75 75),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4534,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1494 93),Z5514,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6676,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3428,(R (R Z7638 u24 24) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z962,Z4813,Z962,Z962⟩,⟨(R u103 Z1796 103),Z5716,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R Z6839 u68 68),Z2628,Z2628⟩,⟨Z3651,(R Z7807 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5248,Z1167,Z1167⟩,⟨(R u103 Z2028 103),(R Z6200 u74 74),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2927 113),Z7101,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z300,Z4378,Z300,Z300⟩,⟨(R Z1355 u92 92),Z5384,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6488 u24 24),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z7509 u24 24),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4602,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1592 93),Z5552,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),(R (R Z6720 u68 68) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R (R Z7666 u24 24) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z997,Z4838,Z997,Z997⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨Z2731,(R (R Z6873 u64 64) u68 68),Z2731,Z2731⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1198,Z5278,Z1198,Z1198⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6276 u75 75),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2992,(R (R Z7203 u24 24) u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u103 Z344 103),Z4442,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1385 u31 31),Z5433,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2324 109),Z6538,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,Z7543,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4705,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u92 92),Z5602,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2549 113),(R (R Z6760 u68 68) u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,(R (R Z7722 u64 64) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4867,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u109 Z1905 109),(R Z5978 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2802,(R Z6922 u75 75),Z2802,Z2802⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1116 u24 24) u30 30),Z5208,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨(R u120 Z2870 120),(R Z6987 u92 92),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4280,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1248,Z5328,Z1248,Z1248⟩,⟨Z2156,(R Z6408 u92 92),Z2156,Z2156⟩,⟨Z3044,(R (R Z7341 u24 24) u75 75),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z399 80),Z4510,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u29 Z1477 29),Z5474,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6612,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3385,(R Z7585 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z930,Z4794,Z930,Z930⟩,⟨Z1758,Z5663,Z1758,Z1758⟩,⟨(R u49 Z2591 49),(R (R Z6821 u24 24) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3619,Z7761,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3994,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,Z5229,Z1139,Z1139⟩,⟨(R u103 Z2012 103),(R Z6124 u24 24),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2886 120),(R (R Z7057 u75 75) u92 92),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z277,Z4332,Z277,Z277⟩,⟨Z1316,Z5357,Z1316,Z1316⟩,⟨(R u108 Z2218 108),(R Z6460 u24 24),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7489 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),Z4556,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1498 93),Z5521,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R Z6686 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3455,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z971,Z4819,Z971,Z971⟩,⟨(R u103 Z1809 103),Z5724,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2660 120),(R Z6844 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3689,(R Z7816 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,⟨(R (R Z1173 u24 24) u31 31),Z5253,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2043,(R Z6216 u74 74),Z2043,Z2043⟩,⟨Z2942,(R Z7112 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z308,Z4402,Z308,Z308⟩,⟨(R (R Z1359 u74 74) u92 92),Z5403,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z6500 u92 92),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3258,(R Z7514 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z758 80),Z4619,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1604,Z5567,Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R Z6725 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,(R (R Z7684 u24 24) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1004,Z4843,Z1004,Z1004⟩,⟨Z1845,Z5802,Z1845,Z1845⟩,⟨(R u62 Z2751 62),(R (R Z6882 u64 64) u68 68),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3762⟩⟩,⟨⟨⟨Z148,Z4220,Z148,Z148⟩,⟨Z1229,Z5292,Z1229,Z1229⟩,⟨(R u120 Z2068 120),(R (R Z6292 u64 64) u75 75),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7269 u74 74),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z353,Z4447,Z353,Z353⟩,⟨(R Z1408 u92 92),Z5438,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2357 109),Z6552,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z7559,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4769,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5610,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6794 u24 24) u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3561,(R Z7727 u92 92),Z3561,Z3561⟩⟩,⟨⟨(R u29 Z1050 29),Z4875,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1924,(R (R Z5986 u68 68) u92 92),Z1924,Z1924⟩,⟨(R u120 Z2815 120),Z6953,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1121 u24 24) u30 30),Z5212,(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z1970,(R Z6060 u92 92),Z1970,Z1970⟩,⟨(R u120 Z2874 120),Z7001,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z247,Z4294,Z247,Z247⟩,⟨(R u29 Z1267 29),Z5334,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2165 108),Z6428,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3048 u124 124),(R Z7354 u75 75),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4518,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1486 93),Z5488,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6628 u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3399,(R Z7622 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z934,Z4801,Z934,Z934⟩,⟨Z1762,Z5679,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R (R Z6827 u24 24) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,Z7770,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,Z5236,Z1144,Z1144⟩,⟨(R u103 Z2019 103),(R Z6166 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 Z2890 120),Z7082,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z289,Z4344,Z289,Z289⟩,⟨Z1323,Z5366,Z1323,Z1323⟩,⟨(R Z2241 u75 75),(R Z6472 u24 24),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z7500 u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4569,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6706 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R (R Z7651 u24 24) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z984,Z4826,Z984,Z984⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R u120 Z2673 120),(R Z6850 u68 68),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3715,(R Z7842 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6232 u64 64) u74 74),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u62 Z2953 62),(R Z7122 u92 92),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z323 u39 39),Z4422,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1369,Z5419,Z1369,Z1369⟩,⟨(R u109 Z2316 109),(R Z6514 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,(R (R Z7521 u64 64) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4671,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z5580,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6734 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3512,(R Z7691 u92 92),Z3512,Z3512⟩⟩,⟨⟨Z1016,Z4850,Z1016,Z1016⟩,⟨(R u108 Z1852 108),Z5842,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u120 Z2763 120),(R Z6890 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3767⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4235,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1233,Z5302,Z1233,Z1233⟩,⟨(R u120 Z2075 120),(R Z6356 u24 24),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u60 Z3005 60),(R Z7310 u75 75),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z366,Z4452,Z366,Z366⟩,⟨(R Z1412 u75 75),Z5447,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2383 45),(R Z6566 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z7565 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z894,Z4774,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5620,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6800 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3575,Z7733,Z3575,Z3575⟩⟩,⟨⟨Z1065,Z4889,Z1065,Z1065⟩,⟨Z1937,(R Z6000 u68 68),Z1937,Z1937⟩,⟨(R u120 Z2820 120),(R Z6959 u24 24),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,Z5217,Z1128,Z1128⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R u120 Z2878 120),Z7022,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u14 Z258 14),Z4312,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1287 93),Z5341,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2187 u74 74),Z6440,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u60 Z3054 60),(R Z7362 u75 75),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4529,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1490 93),Z5498,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2470 80),Z6664,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3422,(R (R Z7633 u24 24) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z954,Z4806,Z954,Z954⟩,⟨(R Z1787 u39 39),Z5708,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z6833 u68 68) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,Z7789,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4014,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5241,Z1148,Z1148⟩,⟨(R u103 Z2024 103),(R (R Z6186 u24 24) u74 74),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u49 Z2895 49),(R Z7094 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z296,Z4351,Z296,Z296⟩,⟨(R Z1330 u30 30),Z5375,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6480 u24 24),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3211,(R Z7504 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4596,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1582 93),Z5541,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),(R (R Z6714 u68 68) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,(R Z7662 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z989,Z4831,Z989,Z989⟩,⟨Z1825,Z5756,Z1825,Z1825⟩,⟨(R u49 Z2693 49),(R Z6861 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3733,(R Z7848 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4202,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,Z5268,Z1193,Z1193⟩,⟨(R u103 Z2057 103),(R Z6256 u75 75),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z2962 60),(R Z7151 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u103 Z335 103),Z4432,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1376,Z5425,Z1376,Z1376⟩,⟨(R u109 Z2320 109),(R Z6528 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3317,Z7527,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4676,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1642 80),Z5593,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2529 49),(R Z6742 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,(R Z7706 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4858,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R u108 Z1861 108),(R Z5960 u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2776 120),(R Z6911 u74 74),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3793⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4254,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1238,Z5315,Z1238,Z1238⟩,⟨(R u109 Z2115 109),Z6380,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3015,(R (R Z7320 u24 24) u75 75),Z3015,Z3015⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4476,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1418,Z5457,Z1418,Z1418⟩,⟨(R u45 Z2395 45),Z6582,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,(R Z7572 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z907,Z4779,Z907,Z907⟩,⟨Z1736,Z5642,Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R (R Z6807 u68 68) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3594,Z7743,Z3594,Z3594⟩⟩,⟨⟨(R u93 Z1082 93),Z5195,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1951,(R Z6012 u68 68),Z1951,Z1951⟩,⟨(R u103 Z2827 103),(R Z6974 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,Z5201,Z1102,Z1102⟩,⟨Z1962,Z6032,Z1962,Z1962⟩,⟨(R u120 Z2867 120),(R Z6982 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4274,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 Z1245 120),Z5322,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2133,(R Z6402 u24 24),Z2133,Z2133⟩,⟨Z3041,(R (R Z7335 u24 24) u75 75),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z393 80),Z4494,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u60 Z1428 60),Z5467,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2420 109),(R Z6600 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3373,(R Z7582 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z924,Z4789,Z924,Z924⟩,⟨Z1754,Z5657,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,Z7757,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z5225,Z1135,Z1135⟩,⟨(R u103 Z2008 103),Z6118,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2883 120),(R Z7036 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4326,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1307,Z5351,Z1307,Z1307⟩,⟨(R Z2212 u44 44),(R Z6454 u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7376 u64 64) u75 75),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z525,Z4535,Z525,Z525⟩,⟨(R u93 Z1495 93),Z5515,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6680,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3451,(R (R Z7639 u24 24) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z967,Z4814,Z967,Z967⟩,⟨(R u103 Z1797 103),Z5718,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u60 Z2643 60),(R Z6840 u68 68),(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3656,Z7810,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z5249,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u103 Z2029 103),(R Z6204 u74 74),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2933 113),(R Z7106 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z302,Z4380,Z302,Z302⟩,⟨(R (R Z1356 u74 74) u92 92),Z5385,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z6490 u24 24) u64 64),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3242,(R Z7510 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4603,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1593 93),Z5553,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z6721 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z7676 u24 24),Z3496,Z3496⟩⟩,⟨⟨Z998,Z4839,Z998,Z998⟩,⟨Z1837,Z5782,Z1837,Z1837⟩,⟨Z2734,(R Z6876 u68 68),Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4216,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,Z5279,Z1199,Z1199⟩,⟨(R u103 Z2063 103),(R Z6280 u75 75),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7207 u74 74),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4443,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1401,Z5434,Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,Z7544,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4707,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6766 u68 68) u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3553,(R Z7724 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4869,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u109 Z1906 109),(R Z5980 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2805,(R Z6947 u24 24),Z2805,Z2805⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1117 u24 24) u30 30),Z5209,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z1967,(R Z6054 u24 24),Z1967,Z1967⟩,⟨(R u120 Z2871 120),(R (R Z6991 u64 64) u92 92),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4288,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5329,Z1254,Z1254⟩,⟨(R (R Z2157 u44 44) u46 46),Z6412,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3045,(R (R Z7345 u75 75) u92 92),Z3045,Z3045⟩⟩,⟨⟨(R Z402 u68 68),Z4512,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),Z5475,(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,⟨(R u109 Z2424 109),Z6620,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3392,(R (R Z7587 u64 64) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z931,Z4798,Z931,Z931⟩,⟨Z1759,Z5667,Z1759,Z1759⟩,⟨(R u113 Z2602 113),(R (R Z6823 u24 24) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,(R Z7762 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3998,Z35,Z35⟩,⟨Z1140,Z5230,Z1140,Z1140⟩,⟨(R u103 Z2013 103),Z6148,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2887 120),(R Z7060 u75 75),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z283,Z4334,Z283,Z283⟩,⟨Z1317,Z5358,Z1317,Z1317⟩,⟨(R u108 Z2220 108),(R Z6462 u24 24),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7490 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z534 u12 12),Z4563,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1499 93),Z5522,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2498 49),(R Z6688 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3456,(R Z7643 u24 24),Z3456,Z3456⟩⟩,⟨⟨Z979,Z4820,Z979,Z979⟩,⟨(R u103 Z1810 103),Z5732,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u120 Z2661 120),(R Z6846 u68 68),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3690,(R Z7817 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4031,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1174 u31 31),Z5257,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2045,(R Z6220 u74 74),Z2045,Z2045⟩,⟨Z2946,(R Z7116 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z314,Z4403,Z314,Z314⟩,⟨Z1360,Z5407,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z6504 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3259,(R Z7516 u92 92),Z3259,Z3259⟩⟩,⟨⟨(R Z776 u75 75),Z4652,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1606,Z5571,Z1606,Z1606⟩,⟨Z2522,(R Z6726 u68 68),Z2522,Z2522⟩,⟨Z3503,(R (R Z7686 u24 24) u64 64),Z3503,Z3503⟩⟩,⟨⟨Z1005,Z4844,Z1005,Z1005⟩,⟨(R u108 Z1846 108),Z5806,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2752 62),(R (R Z6883 u64 64) u68 68),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3763⟩⟩,⟨⟨⟨Z153,Z4227,Z153,Z153⟩,⟨Z1230,Z5293,Z1230,Z1230⟩,⟨Z2069,Z6350,Z2069,Z2069⟩,⟨Z2999,(R Z7285 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z354,Z4449,Z354,Z354⟩,⟨(R (R Z1409 u75 75) u92 92),Z5442,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2360 109),Z6558,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,(R Z7560 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4770,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5612,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6795 u68 68) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,(R (R Z7729 u64 64) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u29 Z1051 29),Z4883,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1931,(R (R Z5988 u68 68) u92 92),Z1931,Z1931⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6954,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,Z5213,Z1122,Z1122⟩,⟨Z1971,Z6064,Z1971,Z1971⟩,⟨(R u120 Z2875 120),Z7013,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u14 Z249 14),Z4295,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1278,Z5335,Z1278,Z1278⟩,⟨(R u108 Z2173 108),Z6430,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3049 u124 124),(R Z7356 u75 75),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4520,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1487 93),Z5489,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6654,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3412,Z7625,Z3412,Z3412⟩⟩,⟨⟨Z936,Z4802,Z936,Z936⟩,⟨Z1763,Z5688,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,Z7773,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,Z5237,Z1145,Z1145⟩,⟨(R u103 Z2021 103),(R Z6168 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2891 120),(R Z7083 u24 24),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z292,Z4346,Z292,Z292⟩,⟨Z1327,Z5368,Z1327,Z1327⟩,⟨(R u108 Z2269 108),(R Z6474 u24 24),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7501 u24 24) u92 92),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4572,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5531,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u113 Z2509 113),(R Z6708 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z7652 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z985,Z4827,Z985,Z985⟩,⟨Z1821,Z5742,Z1821,Z1821⟩,⟨(R Z2678 u124 124),(R (R Z6855 u64 64) u68 68),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3716,Z7844,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4190,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,Z5262,Z1184,Z1184⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z6246 u24 24) u75 75),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7127 u64 64) u92 92),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z329,Z4425,Z329,Z329⟩,⟨Z1370,Z5420,Z1370,Z1370⟩,⟨(R u109 Z2317 109),(R Z6516 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3298 120),Z7523,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 Z812 80),Z4672,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z5588,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6735 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3525,(R Z7694 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z1019,Z4852,Z1019,Z1019⟩,⟨(R u108 Z1855 108),Z5846,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2764 120),Z6898,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3769⟩⟩,⟨⟨⟨Z164,Z4236,Z164,Z164⟩,⟨(R u120 Z1234 120),Z5306,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u45 Z2084 45),(R Z6358 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3006 60),(R Z7312 u75 75),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4466,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1414,Z5449,Z1414,Z1414⟩,⟨(R u45 Z2385 45),(R Z6568 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,(R (R Z7567 u24 24) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z895,Z4775,Z895,Z895⟩,⟨Z1712,Z5633,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z6802 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3586,Z7735,Z3586,Z3586⟩⟩,⟨⟨(R u93 Z1070 93),Z4893,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z6006 u68 68),Z1940,Z1940⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6966,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1131,Z5221,Z1131,Z1131⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨(R u120 Z2879 120),Z7029,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4314,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1292 93),Z5342,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6444,Z2189,Z2189⟩,⟨(R u60 Z3056 60),(R (R Z7369 u64 64) u75 75),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u14 Z476 14),Z4530,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1491 93),Z5502,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2472 108),Z6668,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3424,(R (R Z7634 u24 24) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z957,Z4807,Z957,Z957⟩,⟨(R Z1788 u39 39),Z5710,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6835 u68 68) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3645,(R Z7790 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,Z5242,Z1160,Z1160⟩,⟨(R u103 Z2025 103),(R (R Z6188 u24 24) u74 74),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u49 Z2902 49),(R Z7095 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4352,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,Z5377,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6482 u24 24),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7506 u24 24),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4597,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u93 Z1583 93),Z5542,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R Z6717 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R Z7663 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z991,Z4832,Z991,Z991⟩,⟨Z1828,Z5760,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3735,(R Z7852 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4203,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1195,Z5271,Z1195,Z1195⟩,⟨(R u103 Z2058 103),(R Z6260 u75 75),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u62 Z2964 62),(R Z7162 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u103 Z336 103),Z4434,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨(R u109 Z2321 109),(R (R Z6530 u64 64) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,Z7531,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4690,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1646 80),Z5598,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2530 49),(R Z6745 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3533,(R Z7709 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R Z1037 u92 92),Z4859,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1867 u68 68),(R (R Z5964 u68 68) u74 74),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2779,(R Z6912 u74 74),Z2779,Z2779⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4258,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1239,Z5316,Z1239,Z1239⟩,⟨(R u109 Z2116 109),Z6382,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3016,(R Z7323 u75 75),Z3016,Z3016⟩⟩,⟨⟨(R u80 Z381 80),Z4478,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u60 Z1420 60),Z5458,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2398 45),Z6584,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3355,(R Z7575 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z920,Z4783,Z920,Z920⟩,⟨Z1737,Z5646,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R Z6809 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,Z7745,Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1083 93),Z5196,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,(R Z6016 u68 68),Z1954,Z1954⟩,⟨Z2828,(R Z6978 u24 24),Z2828,Z2828⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1105,Z5203,Z1105,Z1105⟩,⟨Z1963,(R Z6036 u74 74),Z1963,Z1963⟩,⟨(R u120 Z2868 120),(R Z6984 u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4276,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 Z1246 120),Z5326,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2136,(R Z6404 u24 24),Z2136,Z2136⟩,⟨Z3042,(R (R Z7339 u24 24) u75 75),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z394 80),Z4495,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u60 Z1431 60),Z5468,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2421 109),Z6608,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3375,(R Z7583 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z926,Z4790,Z926,Z926⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R u49 Z2589 49),(R (R Z6819 u24 24) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3617,(R Z7758 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,Z5226,Z1136,Z1136⟩,⟨(R u103 Z2009 103),Z6120,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2884 120),(R Z7055 u75 75),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z270,Z4328,Z270,Z270⟩,⟨Z1309,Z5353,Z1309,Z1309⟩,⟨Z2215,(R Z6456 u24 24),Z2215,Z2215⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7390 u75 75),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z530,Z4536,Z530,Z530⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2481 80),Z6682,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3452,(R (R Z7640 u24 24) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z968,Z4815,Z968,Z968⟩,⟨(R u103 Z1798 103),Z5719,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2648 60),(R Z6842 u68 68),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3661,(R Z7811 u64 64),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5251,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2030,(R Z6212 u74 74),Z2030,Z2030⟩,⟨(R u113 Z2934 113),(R (R Z7107 u24 24) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z303,Z4386,Z303,Z303⟩,⟨(R (R Z1357 u74 74) u92 92),Z5389,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R Z6492 u24 24) u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3243,(R (R Z7511 u24 24) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4604,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1594 93),Z5554,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R Z6722 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R Z7680 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z999,Z4840,Z999,Z999⟩,⟨(R Z1839 u44 44),Z5796,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 Z2742 62),(R (R Z6877 u64 64) u68 68),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4218,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1200,Z5280,Z1200,Z1200⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z6284 u75 75),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7235 u24 24) u74 74),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4444,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1404,Z5436,Z1404,Z1404⟩,⟨(R u109 Z2326 109),Z6548,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3326,(R Z7545 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5607,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6770 u68 68) u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3559,(R Z7725 u92 92),Z3559,Z3559⟩⟩,⟨⟨Z1042,Z4870,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5982 u24 24) u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6948 u92 92),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1119 u24 24) u30 30),Z5210,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1968,(R Z6056 u24 24),Z1968,Z1968⟩,⟨(R u120 Z2872 120),Z6995,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4290,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1255 29),Z5330,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6416,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3046 u124 124),(R (R Z7350 u75 75) u92 92),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z406,Z4513,Z406,Z406⟩,⟨(R u93 Z1484 93),Z5476,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6624,Z2435,Z2435⟩,⟨Z3393,Z7609,Z3393,Z3393⟩⟩,⟨⟨Z932,Z4799,Z932,Z932⟩,⟨Z1760,Z5674,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R (R Z6825 u24 24) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,(R Z7767 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3999,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,Z5234,Z1142,Z1142⟩,⟨(R u103 Z2015 103),Z6150,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2888 120),(R Z7062 u75 75),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z285,Z4336,Z285,Z285⟩,⟨Z1321,Z5362,Z1321,Z1321⟩,⟨(R u108 Z2223 108),(R Z6464 u24 24),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z535 u12 12),Z4564,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1527 93),Z5523,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6696,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,(R Z7644 u24 24),Z3458,Z3458⟩⟩,⟨⟨Z980,Z4821,Z980,Z980⟩,⟨Z1815,Z5733,Z1815,Z1815⟩,⟨(R u120 Z2666 120),(R (R Z6847 u64 64) u68 68),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3691,Z7835,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,Z5258,Z1180,Z1180⟩,⟨Z2048,(R Z6224 u74 74),Z2048,Z2048⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7117 u24 24) u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z317,Z4404,Z317,Z317⟩,⟨Z1362,Z5411,Z1362,Z1362⟩,⟨(R u109 Z2314 109),(R Z6510 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3260,(R Z7517 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4655,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z5572,(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31)⟩,⟨(R u49 Z2523 49),(R Z6728 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,(R (R Z7687 u24 24) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1009,Z4848,Z1009,Z1009⟩,⟨Z1847,Z5810,Z1847,Z1847⟩,⟨(R u62 Z2754 62),Z6888,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3764⟩⟩,⟨⟨⟨Z160,Z4228,Z160,Z160⟩,⟨(R u120 Z1231 120),Z5297,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 Z2070 120),Z6352,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3000 60),(R (R Z7291 u64 64) u74 74),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z357,Z4450,Z357,Z357⟩,⟨(R (R Z1410 u75 75) u92 92),Z5443,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6560,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3333,(R Z7563 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4771,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5616,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6796 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,(R (R Z7731 u64 64) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u29 Z1056 29),Z4884,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1934,(R Z5992 u68 68),Z1934,Z1934⟩,⟨(R u120 Z2817 120),Z6956,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,Z5215,Z1124,Z1124⟩,⟨Z1972,Z6068,Z1972,Z1972⟩,⟨(R u120 Z2876 120),Z7014,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4296,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1281 93),Z5339,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2174 108),Z6432,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3050 u124 124),(R Z7357 u75 75),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4525,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1488 93),Z5493,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6656,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3417,(R Z7626 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z941,Z4803,Z941,Z941⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z6829 u68 68) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,(R Z7775 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4008,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,Z5238,Z1146,Z1146⟩,⟨(R u103 Z2022 103),(R Z6180 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2892 120),(R Z7084 u92 92),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4349,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1328 u30 30),Z5372,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u108 Z2270 108),(R Z6476 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z7502 u24 24),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4588,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5536,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),(R Z6710 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R Z7654 u24 24),Z3464,Z3464⟩⟩,⟨⟨Z986,Z4828,Z986,Z986⟩,⟨Z1822,Z5746,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6857 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3718,(R Z7845 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4194,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1186,Z5263,Z1186,Z1186⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z6248 u24 24) u75 75),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7149,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4426,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1374,Z5422,Z1374,Z1374⟩,⟨(R u109 Z2318 109),(R Z6520 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u120 Z3299 120),Z7525,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4674,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5589,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6736 u24 24) u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,(R (R Z7696 u64 64) u92 92),Z3527,Z3527⟩⟩,⟨⟨Z1022,Z4853,Z1022,Z1022⟩,⟨Z1856,Z5856,Z1856,Z1856⟩,⟨(R u120 Z2772 120),(R Z6900 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3771⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4250,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u120 Z1236 120),Z5313,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z2096 45),(R Z6360 u92 92),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3009 60),(R Z7314 u75 75),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4470,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1415,Z5454,Z1415,Z1415⟩,⟨(R u45 Z2386 45),Z6572,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,(R Z7568 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z896,Z4777,Z896,Z896⟩,⟨Z1723,Z5637,Z1723,Z1723⟩,⟨Z2574,(R (R Z6805 u64 64) u68 68),Z2574,Z2574⟩,⟨Z3589,(R Z7740 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1076 93),Z4897,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z6008 u68 68),Z1943,Z1943⟩,⟨(R u120 Z2822 120),(R Z6970 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1132,Z5222,Z1132,Z1132⟩,⟨Z1976,Z6092,Z1976,Z1976⟩,⟨(R u120 Z2880 120),(R Z7030 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4316,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1293 93),Z5343,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z6448 u64 64),Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R Z7371 u75 75),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4531,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1492 93),Z5510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z6672 u64 64),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3425,(R (R Z7635 u24 24) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z959,Z4808,Z959,Z959⟩,⟨Z1789,Z5711,Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R (R Z6836 u68 68) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3647,(R Z7795 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,Z5246,Z1161,Z1161⟩,⟨(R u103 Z2026 103),(R (R Z6192 u74 74) u92 92),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u49 Z2908 49),(R Z7096 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4366,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1351,Z5381,Z1351,Z1351⟩,⟨(R u108 Z2279 108),(R Z6484 u24 24),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7507 u24 24),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4598,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R u93 Z1590 93),Z5546,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6718 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R Z7664 u24 24),Z3491,Z3491⟩⟩,⟨⟨Z992,Z4833,Z992,Z992⟩,⟨Z1830,Z5769,Z1830,Z1830⟩,⟨(R u113 Z2714 113),(R Z6869 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4207,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1196,Z5272,Z1196,Z1196⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6272 u75 75),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u62 Z2965 62),Z7165,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4435,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1382 u31 31),Z5430,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2322 109),(R (R Z6532 u64 64) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7540,Z3319,Z3319⟩⟩,⟨⟨Z830,Z4691,Z830,Z830⟩,⟨(R u80 Z1648 80),Z5599,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2531 49),(R (R Z6747 u64 64) u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3536,(R (R Z7711 u64 64) u92 92),Z3536,Z3536⟩⟩,⟨⟨(R Z1038 u68 68),Z4861,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1894 u39 39),(R (R Z5968 u68 68) u75 75),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2785 u126 126),(R Z6918 u75 75),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4262,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u120 Z1240 120),Z5317,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u109 Z2121 109),Z6392,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,(R Z7324 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z382,Z4490,Z382,Z382⟩,⟨(R u60 Z1422 60),Z5459,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6588,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,(R (R Z7577 u24 24) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z921,Z4784,Z921,Z921⟩,⟨Z1749,Z5653,Z1749,Z1749⟩,⟨(R u49 Z2579 49),(R Z6810 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3596,Z7746,Z3596,Z3596⟩⟩,⟨⟨Z1091,Z5197,Z1091,Z1091⟩,⟨Z1956,(R Z6020 u68 68),Z1956,Z1956⟩,⟨(R u103 Z2830 103),(R Z6979 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31361 ok31361)
