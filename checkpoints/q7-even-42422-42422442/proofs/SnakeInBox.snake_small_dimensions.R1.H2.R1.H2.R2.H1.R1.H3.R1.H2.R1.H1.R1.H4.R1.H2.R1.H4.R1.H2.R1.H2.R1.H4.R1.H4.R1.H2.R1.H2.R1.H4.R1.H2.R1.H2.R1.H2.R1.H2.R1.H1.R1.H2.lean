import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 1099005860212703320) (lf 57349)) (node (lf 127554691563656) (lf 1135039058432458864) (lf 127554691563656) (lf 127554691563656)) (node (lf 110514274869385) (lf 8855337974269622157364) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167084) (lf 7231862345302922264590) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 40133315338245) (lf 117660831105040) (lf 40133315338245) (lf 40133315338245)) (node (lf 132503030849709) (lf 963880277192015888) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327403610181) (lf 1117015866312753224) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028021) (lf 7674584207470803320854) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161191059) (lf 900827139401121836) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 8855401012569777553438) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 107762541953062) (lf 16980353237) (lf 16980353237)) (node (lf 16980517057) (lf 8560172045895129923620) (lf 16980517057) (lf 16980517057))) (node (node (lf 12819095695) (lf 954868679756480547) (lf 12819095695) (lf 12819095695)) (node (lf 1581247) (lf 7896161321232462676012) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 96766150508552) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 891820490170613828) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 900812289282998288) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027366541) (lf 1135043457619820596) (lf 14027366541) (lf 14027366541)) (node (lf 1958119) (lf 1107963581577871374) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 783715955963707422) (lf 1006739467) (lf 1006739467)) (node (lf 7717969971) (lf 1135030259721961488) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269653250196) (lf 9298239994716249522262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1684411689229664342) (lf 891809493309505558) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 14295670933) (lf 900815593925050414) (lf 14295670933) (lf 14295670933)) (node (lf 1564827) (lf 7379517376979811090472) (lf 1564827) (lf 1564827)) (node (lf 1843409) (lf 135251742646390) (lf 1843409) (lf 1843409)) (node (lf 3482023) (lf 1071946878650351652) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 1135012667535679552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 7896017207143898185774) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040712) (lf 882780299661443080) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277113) (lf 129754184122456) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 819750793317302288) (lf 103915728511117) (lf 103915728511117)) (node (lf 15973613766) (lf 8855446061760190873654) (lf 15973613766) (lf 15973613766)) (node (lf 16175194321) (lf 738671706507608084) (lf 16175194321) (lf 16175194321))) (node (node (lf 11610988677) (lf 1008913529518686238) (lf 11610988677) (lf 11610988677)) (node (lf 99517816152213) (lf 8264916051025648255006) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 1062934733338279944) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 9076843001849941131286) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671546503) (lf 900818892459933748) (lf 10671546503) (lf 10671546503)) (node (lf 12953559221) (lf 9298122875837170237480) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1044943975603830854) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 127550328602662) (lf 3490065) (lf 3490065))) (node (node (lf 8412526037914533249156) (lf 963886881576763476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 1116998272381616174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063176) (lf 6051171644292049518604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 114355115524152) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 95668450738192) (lf 2617368583) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 1135006070465789968) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15101206729) (lf 8265105220901695832128) (lf 15101206729) (lf 15101206729)) (node (lf 16443662547) (lf 936845489449074708) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 954855485616971816) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 7379517371482252951582) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007711) (lf 85222217793558) (lf 1007711) (lf 1007711)) (node (lf 1139544861982818492) (lf 1044931881579905060) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1220745) (lf 900827140072210486) (lf 1220745) (lf 1220745)) (node (lf 12953575583) (lf 8855247897879028072492) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 792711608869699592) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1071971067906097190) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174537) (lf 136353804476502) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 1117015864567922734) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429734148749317144620) (lf 936845488912203788) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293521) (lf 1098986069003272260) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286727) (lf 3539297) (lf 9076870070726705397868) (lf 286727)) (node (lf 3154485291) (lf 138555109695612) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 8265096207105371308084) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503521126143666995246) (lf 8560027918612425900046) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79791760605864921497911300) (lf 131954482479120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751766697) (lf 1135017065582231568) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632900) (lf 8265105231896812109908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 9002749780780306956310) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 1117015863494180894) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 127553751547942) (lf 6376054815) (lf 6376054815)) (node (lf 1135043461647171776) (lf 891802892078989348) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 1843393) (lf 963875879145439267) (lf 1843393) (lf 1843393)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 96766150770696) (lf 7986798663) (lf 7986798663)) (node (lf 3326251) (lf 1098986073030033476) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 136350716461072) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15906611397) (lf 8265006136212335362102) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946281) (lf 936845489046421518) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 878300893987373086) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 6346436652957855711262) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 1135043460572610656) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775538391) (lf 1062946279149895702) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30238650327059) (lf 1008901984982138926) (lf 30238650327059) (lf 30238650327059)) (node (lf 855787295240175770) (lf 7896071247040891846696) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 827427) (lf 114359611818040) (lf 827427) (lf 827427)) (node (lf 3490055) (lf 11811618854) (lf 3490055) (lf 3490055))) (node (node (lf 99517413531813) (lf 954873085252239432) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369674949) (lf 9297969756748374245422) (lf 15369674949) (lf 15369674949)) (node (lf 13282160193960348811304) (lf 9076680864566774104072) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440955) (lf 1099008063262589036) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1008901980485435408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15973531790) (lf 9298239977124063477814) (lf 15973531790) (lf 15973531790)) (node (lf 132507057856721) (lf 738671708655091732) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 25839664226315) (lf 136352529367070) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322458773) (lf 7084333437505344225310) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254360342678) (lf 1062934733606715404) (lf 135254360342678) (lf 135254360342678)) (node (lf 16712130793) (lf 882795691481808932) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642887) (lf 963869287243235380) (lf 14429642887) (lf 14429642887)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1062963871671484496) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 936856480001851430) (lf 3195157) (lf 3195157))) (node (node (lf 30239321546759) (lf 1080980466318344227) (lf 30239321546759) (lf 30239321546759)) (node (lf 118210990497927) (lf 8855337970971087274030) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579047833768) (lf 792716007184711692) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162439) (lf 1099005860212703288) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 100066497314832) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510351) (lf 1008906378532012048) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 1108019665060905138) (lf 891794094777892884) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 44531361898509) (lf 1008898681950724136) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 7379562407478526738462) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 90170355662884) (lf 1728667) (lf 1728667)) (node (lf 16510730430) (lf 1107982276363206692) (lf 16510730430) (lf 16510730430))) (node (node (lf 1269899) (lf 963870381587324982) (lf 1269899) (lf 1269899)) (node (lf 1564855) (lf 8264961094718503436332) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 7231862342004387381256) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 129749620555814) (lf 3522847) (lf 3522847))) (node (node (lf 57728185999397) (lf 1135024762163740739) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 1135043457217167406) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484331) (lf 882782498684698636) (lf 16980484331) (lf 16980484331)) (node (lf 3408215) (lf 8560226107782356140102) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 864777994168942608) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 8265105214304626065460) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194343) (lf 882783596853903374) (lf 16175194343) (lf 16175194343))) (node (node (lf 11342520455) (lf 16644595728) (lf 11342520455) (lf 11342520455)) (node (lf 864788446912544936) (lf 136353669611536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 117112149942421) (lf 1117015867118059604) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 882787994900414486) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3556941829) (lf 136350985117740) (lf 3556941829) (lf 3556941829)) (node (lf 417835) (lf 1135043456143425566) (lf 417835) (lf 417835)) (node (lf 12986944728738600517712) (lf 107763951951940) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3219847) (lf 9076689887159191650340) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1008911876090257472) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8855446056262632734764) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 882780298319167496) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 1062958375522631750) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3211639) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856010252) (lf 864785690750451728) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120960239304844) (lf 7896107283534492270646) (lf 120960239304844) (lf 120960239304844)) (node (lf 1657386792662171752) (lf 78071231610894) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 900809546275553310) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 7379454321087469649950) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 85221278269448) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712130743) (lf 82469278122006) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832446984199) (lf 136351119335470) (lf 47832446984199) (lf 47832446984199)) (node (lf 532541) (lf 9298023796645367906344) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 135250333057080) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 11811880998) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 1080973874818842696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8855256906177794457646) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 8707754990291166740488) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 936856480001851448) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 10939293712) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 819754091852234768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843385361) (lf 8265042170506912530496) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175145169) (lf 96766955667476) (lf 16175145169) (lf 16175145169))) (node (node (lf 25840603750407) (lf 774711505823563816) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098977826827436180) (lf 1116988375703076894) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348809) (lf 85221681070094) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 1044925280483065892) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 1080971125033140276) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 7895990184446622285868) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1071986464089030764) (lf 7852597349) (lf 7852597349)) (node (lf 3277079) (lf 1044943972181000230) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 136353669611587) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 8855392014166615818286) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 7231862344203410636812) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 8560181070686570725444) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 109955995164688) (lf 13355786375) (lf 13355786375)) (node (lf 855780697969082510) (lf 900825483422728208) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16309199059) (lf 9298239982621621616704) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300533) (lf 8560181044298291658772) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1225023080250851340) (lf 1134999476013858856) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135252682399922) (lf 8855301933377975222302) (lf 135252682399922) (lf 135252682399922)) (node (lf 8389402717) (lf 882795697320525860) (lf 8389402717) (lf 8389402717)) (node (lf 2072769) (lf 90165859516452) (lf 2072769) (lf 2072769))) (node (node (lf 156136825651212) (lf 1080963977066709046) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8560027915313891016712) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 108863462883384) (lf 3260709) (lf 3260709))) (node (node (lf 10920940896786378424328) (lf 136354475016259) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057823917) (lf 6051198666989325418510) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293529) (lf 1107994367903858758) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 1080950779503951888) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 1117015864970575924) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175194287) (lf 1044913185855160334) (lf 16175194287) (lf 16175194287))) (node (node (lf 110512261111941) (lf 756694358199435294) (lf 110512261111941) (lf 110512261111941)) (node (lf 1080969475564863656) (lf 136353803845648) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1098999269653364932) (lf 1135043459767304276) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 1044917583901671446) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147925139) (lf 878300895061114926) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 1116988376374165544) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 127555161251944) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 8781587017975575740452) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 136352328081472) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9298239971626505338924) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1044909887320424456) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 1044949474571255888) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 1008900880973791248) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730823) (lf 8265096208204882935862) (lf 16040730823) (lf 16040730823)) (node (lf 16175194349) (lf 6051207677487115059220) (lf 16175194349) (lf 16175194349))) (node (node (lf 3020038157) (lf 954849988058832926) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864357) (lf 6420241643651337650206) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 891797947497889800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 8707754997987748134934) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256777044239291965446) (lf 819754099167117364) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 1117002670025539624) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1044942876092203076) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 107756703383590) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436549) (lf 1135017070347386952) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504451858498) (lf 7822284274044454305838) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136905372803273) (lf 1062924286098604040) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 108857557303352) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 116559171977283) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 963869282075574288) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843409) (lf 8265096213702441074752) (lf 1843409) (lf 1843409)) (node (lf 8892402629997261095088) (lf 81369766346772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671480971) (lf 864783498371137576) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 8264952079822667284510) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054346977352) (lf 96767426330644) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 114852565098911132447113276) (lf 882802294994272292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551422750854) (lf 1135006070465912884) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 9297942734051098345516) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 5534653800828964536328) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1107994367903711270) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 1135023667417153620) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 8855401021365870575662) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 9076734940747651481668) (lf 3244363) (lf 3244363)))) (node (node (node (lf 891795199122014343) (lf 116553870237712) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1071961176731410574) (lf 1080969471201902608) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16309182611) (lf 8855392028460266979400) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 792723704437309462) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422740499) (lf 819749701120606252) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 8265042151815214858270) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1024093) (lf 1044925283906158628) (lf 1024093) (lf 1024093)) (node (lf 1974497) (lf 1107975676205924388) (lf 1974497) (lf 1974497))) (node (node (lf 1288081174635470870) (lf 1135007169977540662) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 175926223028284) (lf 1116998272247398444) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 882780298319020040) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 129754184122424) (lf 3211559) (lf 3211559))) (node (node (lf 128104984289417) (lf 1135030264486920288) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745161) (lf 1116998272784269364) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484325) (lf 792716007318929422) (lf 16980484325) (lf 16980484325)) (node (lf 3490139) (lf 1098992666073038928) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 1108013059601662040) (lf 90117)) (node (lf 127555161366664) (lf 1135039055815114819) (lf 127555161366664) (lf 127555161366664)) (node (lf 128107132035271) (lf 1117002670830846004) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 7305649321597894688782) (lf 1957999) (lf 1957999))) (node (node (lf 40134926016521) (lf 123156241842192) (lf 40134926016521) (lf 40134926016521)) (node (lf 106114751783081) (lf 1008916274136809488) (lf 106114751783081) (lf 106114751783081)) (node (lf 48933972254741) (lf 9298167929425630068808) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641205973) (lf 738672808166719510) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 954857689941966892) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291048) (lf 1117010365935960094) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2072797) (lf 108862053597222) (lf 2072797) (lf 2072797)) (node (lf 16712081633) (lf 8781532974780047196196) (lf 16712081633) (lf 16712081633))) (node (node (lf 855771350710796430) (lf 954868685058244672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559217) (lf 8265096202707324796972) (lf 12953559217) (lf 12953559217)) (node (lf 7986864231) (lf 882802293115224072) (lf 7986864231) (lf 7986864231)) (node (lf 3457321) (lf 936856486444400708) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 954855485616750608) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611409) (lf 7379562420672666271798) (lf 15906611409) (lf 15906611409)) (node (lf 16040911023) (lf 96766553161742) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 783713201077731358) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 136355548889104) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1135043459901522006) (lf 1761367) (lf 1761367)) (node (lf 1684411689229664310) (lf 936845489583292438) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 117110136283269) (lf 900827139535339566) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 7896026211044618059816) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 107762541953080) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 1107975676206186532) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608610) (lf 1135014321366990912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14295834821) (lf 8264952088618760306734) (lf 14295834821) (lf 14295834821)) (node (lf 13282160193960349040680) (lf 8560172030501967134728) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309881) (lf 130853695766616) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 864786790262095888) (lf 130304812916909) (lf 130304812916909)) (node (lf 13960265870) (lf 1117015865104793654) (lf 13960265870) (lf 13960265870)) (node (lf 16175194289) (lf 7231862348601457147924) (lf 16175194289) (lf 16175194289))) (node (node (lf 94567463469188) (lf 1080950779504255006) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322573477) (lf 1116987276191432734) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 85221546704908) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 9076861016248450646038) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282224791) (lf 900827139937992756) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 8855446054063609479208) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1062958374113345606) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 129749620293670) (lf 3522833) (lf 3522833))) (node (node (lf 8412526040113556504708) (lf 1008922875703066708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 9298023799943902789678) (lf 14430052551) (lf 14430052551)) (node (lf 9150666052579048063144) (lf 792711609138135052) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260741) (lf 1044949469739221048) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 98966985670672) (lf 4764852231) (lf 4764852231)) (node (lf 11142328842320922066958) (lf 864791188308672528) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16174948553) (lf 8855401031261475225664) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 96766956077076) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745353871) (lf 954870334661230632) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 7896026205547059920926) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696389844770111562) (lf 96767426347030) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2023663) (lf 1062946280089419812) (lf 2023663) (lf 2023663))) (node (node (lf 10067542152) (lf 954863187500105782) (lf 10067542152) (lf 10067542152)) (node (lf 1581247) (lf 1116991675177533484) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 738665108229881864) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 1098992666072973350) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999399) (lf 136353803845699) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 9298167915131978907694) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788191944845590572) (lf 96766419206156) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424597) (lf 1107993268392230980) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3162467) (lf 9076897092324469669996) (lf 548871)) (node (lf 3154468875) (lf 774706000279355408) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 8855392017465150701620) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143666995246) (lf 9076536752677232869390) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9740205152082650513412) (lf 16643285008) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132503030833321) (lf 963886874261880848) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632852) (lf 8855401042256591503444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 9076536757075279380502) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 1007677) (lf 9298167906335885885470) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 129752774836262) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8560181053094384680996) (lf 3162371) (lf 3162371))) (node (node (lf 15033958558) (lf 963875884313002048) (lf 15033958558) (lf 15033958558)) (node (lf 565315) (lf 8855401020266358947884) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 1044931879700856840) (lf 7986798631) (lf 7986798631)) (node (lf 3375405) (lf 936857585956028486) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856059428) (lf 783720896249823248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14832672909) (lf 8855301946572114755638) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946257) (lf 96766553423886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476770955) (lf 819741998096760862) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 6420223629252828135454) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 1135043461646352496) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775538359) (lf 1071953478404653078) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836371475) (lf 1008901980485607470) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 10402594872) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 107763951239206) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 963880277192015907) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295801989) (lf 7379517380278345973806) (lf 14295801989) (lf 14295801989)) (node (lf 13282160193960214593576) (lf 7674737322161552801800) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473723) (lf 1108015262517346412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1080959575597105168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1135043457754038326) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 8560027921910960783380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 25839664226311) (lf 1134996726899245086) (lf 25839664226311) (lf 25839664226311)) (node (lf 846776247694688404) (lf 7379481342685233922078) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135254360244374) (lf 738668412469018638) (lf 135254360244374) (lf 135254360244374)) (node (lf 16712114409) (lf 891802890870767652) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429905047) (lf 1008905283517022260) (lf 14429905047) (lf 14429905047)) (node (lf 16980091053) (lf 6715398563727063498796) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 127553751547992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 107758045659174) (lf 3277077) (lf 3277077))) (node (node (lf 30239724199943) (lf 1080980466318344259) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503909063) (lf 1117002670428192814) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052578913616040) (lf 738667307253137420) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 1108015258624950328) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79187223900077411688054791) (lf 100060054863888) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 105015240155279) (lf 1080963973643681808) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1117015865775882304) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 81369766494228) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 1008913530189774888) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 7822284265248361283614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14765670554) (lf 96768030367780) (lf 14765670554) (lf 14765670554)) (node (lf 2072825) (lf 882795691481956388) (lf 2072825) (lf 2072825))) (node (node (lf 4093812749) (lf 963877534855512118) (lf 4093812749) (lf 4093812749)) (node (lf 12819226783) (lf 1116992774689177644) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 7305649318299359805448) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 1071984262045827110) (lf 3178789) (lf 3178789))) (node (node (lf 57727112224777) (lf 1135024766928781398) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 7822239241346715402292) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 891789697939456012) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178841) (lf 1044943972181147718) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 900806791724777488) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 8855401024664405458996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192058031) (lf 891790796242862094) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13490004103) (lf 138546786885648) (lf 13490004103) (lf 13490004103)) (node (lf 1080961229026328744) (lf 1135023662652096528) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 134705007206597) (lf 9298167936022699835476) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 891795194289373206) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704425477) (lf 136352529481772) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751533025017898) (lf 8264916056523206393896) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12986944728738600517712) (lf 108863463579718) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 936838888352776228) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1117015864433705004) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 891787497708126216) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 1071965574777389126) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 900814488306286608) (lf 97318390292645) (lf 97318390292645)) (node (lf 129756332327052) (lf 8265042165009354391606) (lf 129756332327052) (lf 129756332327052)) (node (lf 1657386792662171728) (lf 7674728318260832927758) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1140957195) (lf 900806791725080606) (lf 1140957195) (lf 1140957195)) (node (lf 29140480991253) (lf 8264898036627138740254) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 96767426232328) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440055) (lf 882787996242837526) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256632915856606773254) (lf 136352529498158) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389140541) (lf 7822320299542938452008) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 891820488761327684) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 127555160834086) (lf 3326217) (lf 3326217))) (node (node (lf 125905424130181) (lf 136352864206915) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 1116992774823395374) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 936823495189987336) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375425) (lf 107758045659192) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 98966985793588) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 864790088797028368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192721) (lf 1117002671636152384) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145137) (lf 81367618863124) (lf 16175145137) (lf 16175145137))) (node (node (lf 81604190059559036492267526) (lf 783718705078321192) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857884217955877012) (lf 6715425577628246376478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 1062934733740933134) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347516) (lf 1098968476816818212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100615985488007) (lf 136351522775092) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1099008061853302892) (lf 7047258181) (lf 7047258181)) (node (lf 3293463) (lf 1062958370958917670) (lf 3293463) (lf 3293463))) (node (node (lf 88859811084653856798556166) (lf 136353670520916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 1117009267498057774) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 7305649320498383061004) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 8707755023276515573828) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 109964249595920) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410602) (lf 954868679756480528) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14295916691) (lf 1135043458425126976) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 1044916484390453268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023080250851336) (lf 1135014319756378152) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220161174) (lf 1116998271307874334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 794717) (lf 891802896575283236) (lf 794717) (lf 794717)) (node (lf 2040049) (lf 1044925280483213348) (lf 2040049) (lf 2040049))) (node (node (lf 1302559) (lf 1080971125167358006) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 7896071249239915102252) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 9002749773083725561864) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 114361021104184) (lf 3309861) (lf 3309861))) (node (node (lf 97318121808009) (lf 136354475827296) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333810761) (lf 7896071253637961613364) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980517101) (lf 666610812726706190) (lf 16980517101) (lf 16980517101)) (node (lf 3342681) (lf 9076843028238220197958) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 136350045290512) (lf 15771984011) (lf 15771984011)) (node (lf 1486246156182241290) (lf 9298167918430513791028) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1958123) (lf 1062927584633077774) (lf 1958123) (lf 1958123))) (node (node (lf 13490266249) (lf 878294296917508126) (lf 13490266249) (lf 13490266249)) (node (lf 1466419) (lf 1135024762163740688) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 1117015867252277334) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 1062931982679588886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295408787) (lf 819750800632234030) (lf 14295408787) (lf 14295408787)) (node (lf 1548443) (lf 7084360464600666636328) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 129754184507500) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326211) (lf 9002947946860493013028) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 136352327295040) (lf 1466531) (lf 1466531)) (node (lf 11953868501719538221060) (lf 1135043457082949676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 1098953083654176776) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 1098992670099800144) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 136350984929296) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027382927) (lf 1117009268034928694) (lf 14027382927) (lf 14027382927)) (node (lf 16175194345) (lf 792716007721582612) (lf 16175194345) (lf 16175194345))) (node (node (lf 3020005381) (lf 954870333990141982) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864341) (lf 7084324430306089467934) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 936833943771676680) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805995245751) (lf 936831191771381782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546515) (lf 864790088797028387) (lf 10671546515) (lf 10671546515)) (node (lf 499757) (lf 8265096200508301541416) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 1062957274601717828) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 108856349229094) (lf 3244303) (lf 3244303))) (node (node (lf 6641602578041397330052) (lf 963886874261880867) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 7896071250339426730030) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803241) (lf 1098953083654438920) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 1044943972181000248) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 92369915805712) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 1008905279020367888) (lf 34637770711055) (lf 34637770711055)) (node (lf 1974481) (lf 8855392024062220468288) (lf 1974481) (lf 1974481)) (node (lf 1990771) (lf 96766955814932) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 900812295390167080) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 8855247890182446678046) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549291054346960968) (lf 85222083723284) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16980549869) (lf 891809494249029668) (lf 16980549869) (lf 16980549869))) (node (node (lf 1237141) (lf 1135014320561684532) (lf 1237141) (lf 1237141)) (node (lf 4228243487) (lf 6715425585324827770924) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 792710509358055432) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 114355115524134) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174565) (lf 1008923977362178134) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 1117010367009701934) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930667) (lf 9076536751577721241612) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293515) (lf 1044942872669519940) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 116561319460880) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 136352327270416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 9298113886230101524552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 738672806019235862) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10109185075051545919507) (lf 864785690750451747) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 35737953558581) (lf 8855337962174994251806) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 1062939682415673380) (lf 15101305045) (lf 15101305045)) (node (lf 1974465) (lf 7305793448880598712356) (lf 1974465) (lf 1974465))) (node (node (lf 1288081174635470862) (lf 1135014320695902262) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028280) (lf 9298023798844391161900) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449944167) (lf 74772696580104) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 130853695766584) (lf 3227943) (lf 3227943))) (node (node (lf 96768365985928) (lf 136355549306992) (lf 96768365985928) (lf 96768365985928)) (node (lf 99135754527527676485861384) (lf 9298023803242437673012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127590573) (lf 738668406764765198) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539291) (lf 9076861048134287851600) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 1108015258624950360) (lf 155653)) (node (lf 1044931881915941000) (lf 138555109433468) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455614601) (lf 9298059832039456702516) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856929839) (lf 7674584203072756809742) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9740061023700435124228) (lf 123151745310736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132503030849705) (lf 1080973869248479248) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327403610133) (lf 1117024662405906504) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205941) (lf 8560027923010472411158) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 954870334929666092) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937331240) (lf 9298122870339612098590) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510338135) (lf 114359611818022) (lf 6510338135) (lf 6510338135)) (node (lf 16712081601) (lf 9076680879959936892964) (lf 16712081601) (lf 16712081601))) (node (node (lf 1581215) (lf 954868679756505152) (lf 1581215) (lf 1581215)) (node (lf 1581245) (lf 8855392013067104190508) (lf 1581245) (lf 1581245)) (node (lf 7449927751) (lf 891809492369981448) (lf 7449927751) (lf 7449927751)) (node (lf 3244331) (lf 107763951403076) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 1008898681950502928) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771213) (lf 7822284278442500816950) (lf 14832771213) (lf 14832771213)) (node (lf 1958063) (lf 882802293517877262) (lf 1958063) (lf 1958063))) (node (node (lf 5033271307) (lf 810737553727979550) (lf 5033271307) (lf 5033271307)) (node (lf 12148170899) (lf 1135039055815114768) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1117024664016519264) (lf 48934106587207) (lf 48934106587207)) (node (lf 13798700558169410289718) (lf 96767090294806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087049461892) (lf 954858789453594670) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 8264961092519480180776) (lf 1466523) (lf 1466523)) (node (lf 942181) (lf 108862053597240) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 9076843009546522525732) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 954873083104755784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 8855247898978539700270) (lf 15369576645) (lf 15369576645)) (node (lf 108807456308923179341512744) (lf 8707745983091911983112) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 134152230699096) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 954858784151683088) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855843971214) (lf 9298167919530025418806) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507191877809) (lf 7305649324896429572116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1171471) (lf 136350381883422) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 9297933719155262193694) (lf 103915996881045) (lf 103915996881045)) (node (lf 135254360342726) (lf 96767426265100) (lf 135254360342726) (lf 135254360342726)) (node (lf 16712130805) (lf 96768029409316) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429708439) (lf 954862087988478004) (lf 14429708439) (lf 14429708439)) (node (lf 16980123837) (lf 1117015864165269544) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 114359611883600) (lf 1925283) (lf 1925283)) (node (lf 3424531) (lf 134148203675686) (lf 3424531) (lf 3424531))) (node (node (lf 30239724216359) (lf 1008922871206674499) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503794375) (lf 7896107279136445759534) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 6051198665889813790732) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 127550328864824) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 107214463729680) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 900819985864507408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079633) (lf 1117010368217661504) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 1044931880506163220) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 963862690173468712) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 30239992635415) (lf 8264961087021922041886) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 85222217941014) (lf 1810643) (lf 1810643)) (node (lf 2023615) (lf 1071953479344177188) (lf 2023615) (lf 2023615))) (node (node (lf 1302683) (lf 954863182198366262) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 792723703497785352) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1107999865461932070) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241161) (lf 136353804738646) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 1117024660661076014) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177963) (lf 76971719983116) (lf 16175177963) (lf 16175177963)) (node (lf 3539285) (lf 9076861041537218084932) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 810734797835190288) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 1117009267900710964) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648378493627318318) (lf 96766553014286) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9740205152083120300038) (lf 16644333584) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 132504104607917) (lf 1008922871206674448) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726246480931749908) (lf 9298122900026426048596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 96767089885206) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3556941843) (lf 1080958479508570156) (lf 3556941843) (lf 3556941843)) (node (lf 516139) (lf 1117024659587334174) (lf 516139) (lf 516139)) (node (lf 53332690018385) (lf 11812429880) (lf 53332690018385) (lf 53332690018385)) (node (lf 3187075) (lf 8707755005684329529380) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 963875879145463872) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 1117010366875484204) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1071953477465128968) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 108863463030854) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 11068532857727317475340) (lf 810742494416699408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15906414733) (lf 1116998272918487094) (lf 15906414733) (lf 15906414733)) (node (lf 62129856913489) (lf 1044931880103510030) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 6641584558137745408030) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 129752774959212) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130791) (lf 1107982275423682582) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650327047) (lf 1008913530592428078) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575925) (lf 8855301938875533361192) (lf 4362575925) (lf 4362575925)) (node (lf 942147) (lf 127553751547960) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 108863462883366) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 963880284506996808) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369543813) (lf 7896026214343152943150) (lf 15369543813) (lf 15369543813)) (node (lf 128108608430249) (lf 891787498916200456) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506491) (lf 1108019660563857524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 136351119163408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 7822320312737077985344) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177937) (lf 9002749779680795328532) (lf 16175177937) (lf 16175177937))) (node (node (lf 25840603766799) (lf 1134993975838007326) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675319574692) (lf 7895990176750040891422) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348821) (lf 85221680922638) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437736) (lf 936838887815561252) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 100615985488019) (lf 1008905279020490804) (lf 100615985488019) (lf 100615985488019)) (node (lf 1135012671898681516) (lf 7084333445201925619756) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 129752774836312) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 936857579513495590) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 1080980471888609364) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036103) (lf 7896161322331974303790) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 792723703766220812) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 7674737355146901635140) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 105564055535632) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 136351656099856) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 9298167925027583557696) (lf 5839151123) (lf 5839151123)) (node (lf 68727329415253) (lf 882786896731209748) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44531361882121) (lf 1080956280485314600) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 7896071241543333707806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 90170355810340) (lf 1810525) (lf 1810525)) (node (lf 2072817) (lf 891802890870915108) (lf 2072817) (lf 2072817))) (node (node (lf 156134677839884) (lf 1008906383028650038) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564847) (lf 9297978762848117375020) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 7674584199774221926408) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 1108015258624950310) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999369) (lf 1080987066810892384) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 8264961099116549947444) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726061) (lf 1044912086343942156) (lf 15906726061) (lf 15906726061)) (node (lf 3211609) (lf 1062958370959065158) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 954849988058529808) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 9298122882434240004148) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974511) (lf 936826793187655694) (lf 1974511) (lf 1974511))) (node (node (lf 11342520453) (lf 138549404860432) (lf 11342520453) (lf 11342520453)) (node (lf 1080969475564880044) (lf 1008923970718318608) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510330671253) (lf 1117024663211212884) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 936831191234166806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 5704687637) (lf 1135001672419213347) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 114361021718608) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 8560226089090658467876) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 936823494652919816) (lf 16577847527) (lf 16577847527)) (node (lf 3408175) (lf 1107994371796418630) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 954857684640038928) (lf 97318390292621) (lf 97318390292621)) (node (lf 129757137731724) (lf 9298059833138968330294) (lf 129757137731724) (lf 129757137731724)) (node (lf 1657386792662138960) (lf 882783598196326414) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3020005387) (lf 900827138461597726) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412501) (lf 8855193846986918133790) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151174) (lf 85221278416904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775308983) (lf 891795195497594902) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777031044682629126) (lf 1135002774548742190) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074925) (lf 8265042157312772997160) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 936856485035114564) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 130853695766566) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499013) (lf 136352865214536) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655336967) (lf 9297978763947629002798) (lf 47833655336967) (lf 47833655336967)) (node (lf 136904835899561) (lf 8560226073697495678984) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408193) (lf 1044942872669356088) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 100066497421366) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 900818886352863248) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 9298059838636526469184) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132506789224625) (lf 891794094777745428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961448974183116652550) (lf 810740302842593320) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098981675319459988) (lf 7084360459103108497438) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12691792317210438565960) (lf 738675560972320788) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14020088513050675216444) (lf 1107975676205776932) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782210711) (lf 136351521988660) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1108015261108060268) (lf 7047258149) (lf 7047258149)) (node (lf 3326231) (lf 1071965570347876390) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120682653817520134) (lf 1135023665269669972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 9298113871936450363438) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 7674584201973245181964) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 936856480538820676) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355835527) (lf 116553869975568) (lf 13355835527) (lf 13355835527)) (node (lf 1071953480082866318) (lf 963875879145439248) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16309215443) (lf 7896161336625625464904) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320661) (lf 9076861015148939018260) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1225023080250834952) (lf 783720904101576748) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135252212596886) (lf 9298023791147809767454) (lf 135252212596886) (lf 135252212596886)) (node (lf 8389369941) (lf 936838892849070116) (lf 8389369941) (lf 8389369941)) (node (lf 2040033) (lf 1062939679261130788) (lf 2040033) (lf 2040033))) (node (node (lf 1288063580368977934) (lf 136351656992822) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 8265006130714777223212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 96766150361096) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 11811881016) (lf 3326245) (lf 3326245))) (node (node (lf 128104984289445) (lf 1135030262339436640) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933703852041) (lf 8265006135112823734324) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091565) (lf 6051207674188580175886) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359067) (lf 9076861042636729712710) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1134993975837704208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832771269) (lf 1117024661063729204) (lf 14832771269) (lf 14832771269)) (node (lf 16040943791) (lf 1071934784022036494) (lf 16040943791) (lf 16040943791))) (node (node (lf 900812293645844612) (lf 774708756708950046) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 1080987063388209168) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 9298167937122211463254) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 96767090032662) (lf 2023543) (lf 2023543))) (node (node (lf 12147925125) (lf 864786796906020910) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 7822230227550390878248) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 130853696135278) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 9076734923155465437220) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 1135012667535654947) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 6715425586424339398702) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 7305793433487435923464) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 1107999869354557520) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1135001672419213328) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730767) (lf 8855401025763917086774) (lf 16040730767) (lf 16040730767)) (node (lf 132507192074449) (lf 738671705299648532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 963857187447791646) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987297813) (lf 7379472335485979164702) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 85221278679048) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 1044917583902081046) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 864790095440904244) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 1117009267095404584) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 936857584546742342) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 114354578456614) (lf 3408145) (lf 3408145))) (node (node (lf 8412526040113757855906) (lf 963886879429279828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 8265006131814288850990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789159081) (lf 1107960283043397640) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 1062958370958917688) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 94560953065488) (lf 4764803079) (lf 4764803079)) (node (lf 61027123585063) (lf 1080962874132037648) (lf 61027123585063) (lf 61027123585063)) (node (lf 15101206729) (lf 1117009268706017344) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 882802293920530452) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911367) (lf 900827139132686376) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638441930775) (lf 1116991674238009374) (lf 34638441930775) (lf 34638441930775)) (node (lf 778333) (lf 1062934734143586324) (lf 778333) (lf 778333)) (node (lf 16980549821) (lf 936845490522816548) (lf 16980549821) (lf 16980549821))) (node (node (lf 10134659209) (lf 864791194952532022) (lf 10134659209) (lf 10134659209)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 630578720528236552) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1044949469739221030) (lf 3490077) (lf 3490077))) (node (node (lf 22542605918217) (lf 1080981565829988419) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 9298122879135705120814) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930661) (lf 96766418796556) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178833) (lf 1062957271447437380) (lf 3178833) (lf 3178833)))) (node (node (node (lf 22541129293831) (lf 117653515821072) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318524526761) (lf 1135012667535654928) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 8855401035659521736776) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 7231862349700968775702) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 864785697394393132) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 1117002669354450974) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843421) (lf 11812429862) (lf 1843421) (lf 1843421)) (node (lf 16980582593) (lf 7674728330355460833316) (lf 16980582593) (lf 16980582593))) (node (node (lf 10671546511) (lf 900825489529700416) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011896) (lf 8265042159511796252716) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986815079) (lf 1044909887320277000) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 134152230699064) (lf 3260711) (lf 3260711))) (node (node (lf 127555161366692) (lf 136355548889155) (lf 127555161366692) (lf 127555161366692)) (node (lf 114912455614661) (lf 7822320306140008218676) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 792723703900438542) (lf 15906676909) (lf 15906676909)) (node (lf 3318163) (lf 1062977062656868440) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 9076861061328427384936) (lf 155655)) (node (lf 1400875) (lf 138555109113923) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 7896161325630509187124) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856897071) (lf 738668410120208398) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9740205138888510980100) (lf 123158389325840) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 132504104607919) (lf 136352864206864) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327135043605) (lf 1135043458961997896) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 8707601875600417259542) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161436819) (lf 963864884029186092) (lf 14161436819) (lf 14161436819)) (node (lf 516157) (lf 8855446048566051340318) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 10402594854) (lf 6510338079) (lf 6510338079)) (node (lf 16711950529) (lf 7674737337554715590692) (lf 16711950529) (lf 16711950529))) (node (node (lf 1843359) (lf 954870336271843392) (lf 1843359) (lf 1843359)) (node (lf 1581233) (lf 1117009267363840044) (lf 1581233) (lf 1581233)) (node (lf 7449927719) (lf 936845488643768328) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 1044942877501489220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 1080956277062172688) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513037) (lf 7896071254737473241142) (lf 15906513037) (lf 15906513037)) (node (lf 1974385) (lf 891809492772634638) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 810734798842003486) (lf 5033287691) (lf 5033287691)) (node (lf 16308936883) (lf 138555109113872) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587159) (lf 9298240000213807661152) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 1044931880640380950) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 963865983540813870) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 1116992774420742184) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 108859906113592) (lf 827459) (lf 827459)) (node (lf 3383707) (lf 9076861023945032040484) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 954873077803057219) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495621) (lf 1116991675311751214) (lf 13490495621) (lf 13490495621)) (node (lf 13282128667113555558440) (lf 9002893888271801679880) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 135251742343256) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 963865983540641808) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973613710) (lf 1117024661197946934) (lf 15973613710) (lf 15973613710)) (node (lf 16175177961) (lf 7674584206371291693076) (lf 16175177961) (lf 16175177961))) (node (node (lf 17043571204107) (lf 136350045593630) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702859460773) (lf 6641611579735509680158) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211594469526) (lf 85221546852364) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905775554793) (lf 90163711885348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 954870335466537012) (lf 12282159239) (lf 12282159239)) (node (lf 12685058221) (lf 9298167911833444024360) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1044949473161969744) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 891820483057057830) (lf 3178773) (lf 3178773))) (node (node (lf 56628003282983) (lf 1008922877850550356) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512007) (lf 8265042160611307880494) (lf 13490512007) (lf 13490512007)) (node (lf 9150634525732254580904) (lf 6051207673089068548108) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 134148203937848) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 100059182293008) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 963870381587218448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 132506252353737) (lf 9298122889031309770816) (lf 132506252353737) (lf 132506252353737)) (node (lf 16309182643) (lf 1098975076034707476) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 1008898686447255592) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 1116992773749653534) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 1062934734277804054) (lf 1810587) (lf 1810587)) (node (lf 1958079) (lf 1098975077108449316) (lf 1958079) (lf 1958079))) (node (node (lf 1269907) (lf 963870386754863158) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 7084369473998944649260) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 738665109437841416) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 127550328864806) (lf 3490079) (lf 3490079))) (node (node (lf 31338833158153) (lf 1135024764781297750) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852101) (lf 9298239972726016966702) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873069) (lf 7305793435686459179020) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359063) (lf 936857580050448454) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 819741997224149008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 9298113875234985246772) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194347) (lf 78069083979790) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740205152083120300036) (lf 16643547152) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 132504104607913) (lf 1080980466318344208) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704470319301) (lf 8855446078252865290324) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 82467130490902) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5704425491) (lf 136350985904172) (lf 5704425491) (lf 5704425491)) (node (lf 1007679) (lf 9298239963929923944478) (lf 1007679) (lf 1007679)) (node (lf 53332555800657) (lf 11812167736) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 9002902910864219226148) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 1098975075229401096) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 1044943977013116998) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 819749693805658128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129757137731780) (lf 7822320307239519846454) (lf 129757137731780) (lf 129757137731780)) (node (lf 62129722695761) (lf 1098975075632054286) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 765696608578928779) (lf 864777994370547742) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8929043885775664726162) (lf 7084306415907579953182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 738675560167014408) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130775) (lf 891795194289520662) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447049751) (lf 136351119163427) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1116998271978962984) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 129752774836280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 114361021104166) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063557) (lf 1008916280780783688) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 8560181037701221892104) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 891820483057057848) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1135002771930857488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 7896107289032050409536) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177905) (lf 9076536755975767752724) (lf 16175177905) (lf 16175177905))) (node (node (lf 25840603750411) (lf 1135014319085289502) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098981675319574676) (lf 8264925058224903012382) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106603593) (lf 96767426281486) (lf 48934106603593) (lf 48934106603593)) (node (lf 1024123) (lf 90165859368996) (lf 1024123) (lf 1024123))) (node (node (lf 118208171532435) (lf 1008913530995081268) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 7822203208151649861676) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1062977065811017832) (lf 7315726437) (lf 7315726437)) (node (lf 3211543) (lf 108857557303334) (lf 3211543) (lf 3211543))) (node (node (lf 56628003266567) (lf 136353670258772) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466154191170060422) (lf 8265096203806836424750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 738667308461096972) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 891820484265033796) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 109962102112272) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 1135007169977434128) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 1117024661869035584) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415221) (lf 891794095985967124) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224988445433233416) (lf 136350717468712) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 104465887019158) (lf 8265006123018195828766) (lf 104465887019158) (lf 104465887019158)) (node (lf 6510321749) (lf 90168208326692) (lf 6510321749) (lf 6510321749)) (node (lf 2072801) (lf 936838887815708708) (lf 2072801) (lf 2072801))) (node (node (lf 156136825651220) (lf 1008913531129298998) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564831) (lf 7379562415175108132908) (lf 1564831) (lf 1564831)) (node (lf 15906676901) (lf 738665111585325064) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 107763951239224) (lf 3227941) (lf 3227941))) (node (node (lf 10920940896786378440740) (lf 1080987068958376032) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933166948361) (lf 7379562419573154644020) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 9076861010750892507148) (lf 16175177957) (lf 16175177957)) (node (lf 3277145) (lf 1098987168514900038) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 963857187447488528) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747592) (lf 8855446060660679245876) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175194287) (lf 78071231463438) (lf 16175194287) (lf 16175194287))) (node (node (lf 13490004101) (lf 138546787147792) (lf 13490004101) (lf 13490004101)) (node (lf 1080969475564880040) (lf 1080981565829988368) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 134704470204565) (lf 9298239993616737894484) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 82469277974550) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10182981059645083369476) (lf 1135001675037114412) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 8264925063722461151272) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 11812429912) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3285391) (lf 8707800041680603316260) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1117024660526858284) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 74772696727560) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 114361021169744) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3309943) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 963864884028997648) (lf 130304007577771) (lf 130304007577771)) (node (lf 129757137633420) (lf 7896161326730020814902) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192107241) (lf 9076861011850404134926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140957189) (lf 954852741804097566) (lf 1140957189) (lf 1140957189)) (node (lf 31339638464533) (lf 1116985077168144414) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 882790748243132424) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 8560181045397803286550) (lf 16577880279) (lf 16577880279))) (node (node (lf 10256777044238822162438) (lf 1135002771931029550) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499765) (lf 8855337967672552390696) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 107762542116932) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 135251742343206) (lf 3195149) (lf 3195149))) (node (node (lf 125906229502117) (lf 1135017065582231619) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883271) (lf 7379562416274619760686) (lf 56630687883271) (lf 56630687883271)) (node (lf 128108474212521) (lf 1044909887320686600) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473729) (lf 936857579513495608) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 105564055560256) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 954862082686615568) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712329) (lf 7896161332227578953792) (lf 1712329) (lf 1712329)) (node (lf 16174948529) (lf 936830091722539028) (lf 16174948529) (lf 16174948529))) (node (node (lf 96217938911371) (lf 819747502097350696) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 1549287205854937160) (lf 85222083575828) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 14020088513050138345532) (lf 96768029556772) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145159) (lf 1135006073083625524) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 1116988376642601004) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 1108015258960576620) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 1098987168514752550) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120685952352403462) (lf 1135023662652096579) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 8265105211006091182126) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857723322538) (lf 738667310608580620) (lf 130857723322538) (lf 130857723322538)) (node (lf 3162443) (lf 8560226106682844512324) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 116559171977232) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 1008911876090232848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 8265096218100487585864) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 738672804811276310) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 135252682399894) (lf 7896107270340352737310) (lf 135252682399894) (lf 135252682399894)) (node (lf 761941) (lf 90170356072484) (lf 761941) (lf 761941)) (node (lf 2040001) (lf 1098968476816965668) (lf 2040001) (lf 2040001))) (node (node (lf 1288081172555022350) (lf 1135007172595253302) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047702584) (lf 8855301941074556616748) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 74770549096456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 127555160834104) (lf 3162407) (lf 3162407))) (node (node (lf 128104447385737) (lf 1135030259721961539) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 8855301945472603127860) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177901) (lf 675618011981463566) (lf 16175177901) (lf 16175177901)) (node (lf 3391835) (lf 1044949469739286608) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 783718697226534928) (lf 1417261) (lf 1417261)) (node (lf 15906513093) (lf 9298239976024551850036) (lf 15906513093) (lf 15906513093)) (node (lf 16040943791) (lf 1098956382188912654) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 878296495940796446) (lf 1138699) (lf 1138699)) (node (lf 3691405331) (lf 136354475016208) (lf 3691405331) (lf 3691405331)) (node (lf 1098995421161226388) (lf 1117024663345430614) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 65427854778423) (lf 882802294054748182) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14295408773) (lf 878307492130979886) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 8264952085320225423400) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 134152231018612) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 1044925280483475492) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 1135012670153392192) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 7084360467899201519662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 7674728314962298044424) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211577) (lf 127555160834136) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 810743593928343568) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 9298122883533751631926) (lf 16040648847) (lf 16040648847)) (node (lf 132507192074417) (lf 792723704303091732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11610988683) (lf 963877533244899358) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 7895981169550786134046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1044920334828765192) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 1062931982679998486) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 878307492533633076) (lf 14429642899) (lf 14429642899)) (node (lf 1024061) (lf 8265105207707556298792) (lf 1024061) (lf 1024061)) (node (lf 1892547) (lf 108862053744710) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 5906038822) (lf 3457297) (lf 3457297))) (node (node (lf 8412490009117514285188) (lf 963886874261880899) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8855301942174068244526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835670185) (lf 9076861008551869251592) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 1098987168514752568) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 94568939094032) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 136351521865744) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 9298113881832055013440) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 891809493175287828) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480967) (lf 954855490918711336) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 9297969747952281223198) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 738675561106538518) (lf 1007709) (lf 1007709)) (node (lf 16980484285) (lf 96768029818916) (lf 16980484285) (lf 16980484285))) (node (node (lf 1237129) (lf 900819991971561526) (lf 1237129) (lf 1237129)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 9076428662987640897544) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1062963868517138470) (lf 3522845) (lf 3522845))) (node (node (lf 57727112241189) (lf 1080981571400237142) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 8855446057362144362542) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 96766418944012) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244369) (lf 1071964470836396100) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133315338247) (lf 117653516083216) (lf 40133315338247) (lf 40133315338247)) (node (lf 106114751783085) (lf 954873077803057168) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369429) (lf 9298122893429356281928) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028053) (lf 7305649325995941199894) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013707411) (lf 900814494413422636) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 1117009266424315934) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810645) (lf 10402332710) (lf 1810645) (lf 1810645)) (node (lf 16980517089) (lf 882795692824231972) (lf 16980517089) (lf 16980517089))) (node (node (lf 12819095703) (lf 900827140743299136) (lf 12819095703) (lf 12819095703)) (node (lf 12953575601) (lf 1117002670293975084) (lf 12953575601) (lf 12953575601)) (node (lf 7047274567) (lf 1098953083654029320) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 135251742343224) (lf 3309863) (lf 3309863))) (node (node (lf 1044931881915941000) (lf 136355549569136) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595147973) (lf 8265042163909842763828) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484269) (lf 738668407972724750) (lf 16980484269) (lf 16980484269)) (node (lf 3375457) (lf 1071984262045827160) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p32360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d243cf4609801200042bd85551c4905fe39182d701da01f403f805b00ae01ec02a83950c1205fc7a48d051c2a05f4072815b0022008472b8f3d1eb6056425184c3097e0f0c2758e21075e15c42b385750d9a080459c417f88763844666843907fa0e5416b8aeb079e166420e84eb020a05640bf86e88c131c8c16b80ed00b6015c02a8e1b1e5e341470a817d04d609a430481590206041419484eb07064162304c05b01da015c3918e1b1c2a01fc03e82551e92056c72b8f3d1eb605f4797826d1ec234141ca871f00b2128c26184bf07863d942758e2108523d7c3048f5d0ace0ebc02984fd1d9a062c1138aa89c4311f42498e2705763d8a70dc255072a01f403f805b00ae015421d8e1107fa10e470e8aeb079e16642c98e211c32182420f8e1a95d73334575509789fe13aa713c0070002389a3a4c83f0e91422e1a0818a9c4b169c0d38bb78eda2052575c4bf083a13aa304c5830a9e18a42e685a710261c3441286088f8b1ff43e247238e460b5c076805900b62bac74a815b01da01fc02d805700aa38547ad8e5702fa03940108159094641a2575c05900b601745758e9315d61dd602c805b00ae1dd2575c15b1c4a2bac5db907782fa0e1c837c521031541a6241906e9c4f045c83484d69bef1fb43b6c83f0ed92ede02d805d00ae384a575c07d00fe016c02b8055072a10ec21c8e171be638742418aeb1c32100c5db4b6f8946135a07fc0ff06511c8e39182d701da016402d805d00ae2dbc74a8e930eeb10ec6fb471d8e3a1dd25b7ce2701da016c02e815b16de41dc7a680ed00fa01fc02d805700aa0e5470a8e571eb609b42418f6115d62edc7ae5077873203b402d805700f6015420983c31a0a38540be8159020a13ac82cc51f03152dbe02d805d00ae2dbc82c8e130a4205f40c5505982b601f403f805b00ae01541ca843b087237cc70b8e1d09062bac70c8bb78b262eda748c029015f05a40574b6f82b6016c02e805716de038c709807d00fe016c02b8439080637cc70b8e191c3a38ce2418aea9c4f03b4712805b1e5d389602d805d1c4a3cb2575c00b00022baa712c05b00ae10ec7064bb7879e128c8374b6f88ba062a575c5530af6169c833839e95d3135c835839e95972064564c8270fdd2abe15d8c0c8ec341dc3b047238e3e03b403e807f0162061405c8722923f13f422c84308e47015c02e805903122aa416b805b00aa0d7c48f83430e463cba3aec1ab00511c8e1088249032e41643ae84230e46389c68980db0652413c8458103036a00a2391c43b0e45247e0c4909316fa247c55e4aab95961d82554c27f15520a0c589891f82ea13cc28387278ec21c9c3ff85168ebb3a8421d8df88e4710e413b471f81da01f403f805900b6017402b80550e3e2aac1ac835706a20d3c058891f15d22abc56480b91576084413e90510eba1c8c56a815b031611841d18e61022a2baa48fc0b101722dbc5db891d123e2d3471983a71c4a05940be813b0052084c0574e339d2205f422b8e329c4b3a541fe8e9295570d641ab818515561bdc5684aab81720614058835915521d74555834320b2107c7974aab86b2210e37b8ac28ebb3e0c7c0843b1c491c8e75183fd1d411c7e1ac835100fe0e64555871f0162061c8428ae88e3f2aac0c5807f06a20d5c1cc8aab01720c3c18380ed0162425c5de8bb7169a13cc22b8433086217642ff84ff17862ee436b884310961c7c39188010eba1464241816ea12f01fc1a88aab01720d3c5b7c62501c62dbc108827a96df42245b7509581c609da565c84f0ffd2ae608d811f00512aae02d807f00fa03b405c835906ae061484a8ab915962aac1449092a12b0d641a78aa90c4a418455e909388ae3cba848c21104ed423e27f849aa11b41e428b508b84224164194842309d6199c08382ae955309fc1418aa8a113115c22350878f8220fc3cf508589fa118421850838f861d2e413874a904320cc41050818cbe1a4283fd06b09a941a68348748a0fb20fc3e047e7909e1f9a83dc75910011e36422878ca0f3409c4005077909e210283ac5f90a9541ce3e287fd0ee541c62818436a0df002c000839b20db135c835c7c120d320fc3f650678f8220fc40a50658cc211ea831c5d30c011e5e3cb883b108d41861088272a0bf16442e045cb842217f40d6824a8b93172429885caa0bb405442548498162176482c482da08e177c42486330e431c8441650478676411a82dc19903360ca282cc211049d415e1a585ff0dc140d63679034a06f0d4481b50558f6a1d66422875886eb40fc1ba47418e461d02829c347042209f40d49051084e092a828c1a9068e0922827c39709d521be439886f0051413623584b8a097042c335849ca093177c117504789f2177c36b50458546410e10883470651410627c816ea07f409c3da503d868e094481dc24f207306a414b5037853a0bb281ac4f90da940ce2b883aea0631dac817c83d0eed1eee1ba87258e4a1eea405c70d101614ba3c9c84f0f2540b6237849ca05706bc10050298c661b5c4159027908a210a812c35506f2408e0bd90218f66407e42787608ecf201c3b3501d902620f4405501b86a6406619883790172405e3dc8171202b1c8c3ae5013817205c4808c0f106fb1d64422873c86f70df4183837aa01f13cc198816ea01b141c28dc35502f1146628d84dd0a31) (ReplayFast.packedGroup 6 0x164c5b783ff1dfa0e2c01990cc96df0e541e78b6f08fa386a7acc19100b6023e2c58f58811b0234000808ea21b0ffc2e0510b8cbe1b6c34851098b16441e3648f1ca1fb0b5c16f90fd220b130c7405103832207542c386e31e31386e24084851dfa386c72351018eb21d8a87fc219065143f62c98395079e1b0c1ff865f1dfa43e478d4e579cae1f0287dc2b1024943e601990ce9ec300cc1cf90cf08fa3c6c2b28f60a1ef06442c681d4a1eb16247134f4983220b7c7a4808ca1e70e340c8858d03aa0efc16b84a30d8543c63e890d903a543be39987b10fa63d52876c38d0b1212a41df50eb85620c0a874c1ed1ddd439e1fc8f12a17742ec3c050ad85be0aec57590aca1cb160416f90ad1c664352871d0cb0115438641e90df8e56022a86ec241046a0ca286dd07d0f9543663fe877ea1af20fc3e0839ca1ab153c2d350d3805e056c72350d18c02150c34850cf87161574866c481073d432e39987b10fa60ef21ddc38d077543261c687cf0775387e1ca84011c3d431e23784c8a18b197c2b8854aa187058472350c189060e7a819c393206542fe02c8137000a022a85ec2e7215942ee3d8881d0b4542e6018802d1ba942de1c683bf026a42d684f87cea167162425983bea163206c04590af8ffa1cc217bc59900e20f3a17ac2f5063a0bda682c18f1a0942b60c890a4a1571dec39dc8330e7542a60c881e103a6429e7a3808aa14b160403281d4a147064407b82df03aa04dc850c77d213f209c3a842d5835e048c168c2d5062e0b42406c3c309891a8629786a1101a20fc418509da13a2fec19e8b5ca13b0ccc196832f16c906ee0cb804b03751a6e1aa85070e1d1a5634d85350d291e3e417878ea13715fc2d350998aea070a248c49109d5421e05480c2a0ef197c349506586ca0bba82cc549005140a63d8881ca03b15b48314f65907a1f241de41a5831e00dc11381a49ec702a40724f618cbe1a5a3d7c3130f7a1eba3cdc83b0f353d7e23886688427066410980289c4f01747134f5985c207527abc01d0a953d562c683bd871a0ef27a9c26d052d3d3615183289e9307547a3d02f0e553a4e0368ae89caf20fc3964e33a05e204a3f0c7fd0fc11f7670a87dc9c4f0e341de884781121f8e3e4883d0e551226244884710761f8a710c6cf2051387e02383ae9c3b152c33184ea9c3701441d74e198b1e170a70bc38b07390ee61c683b89c2b20f43e44e1389ce10c2708c18f03491b4e36786d29c1f0e2c2a983e9073937ce33084ea9a0b0adc2aa803b034d33362a983ed0b4d2bae1818777107a1e72574c211015a03923f7c14503051c3e38785148f4313fc1d184308e3f0d4c38f47758d1219e42a54723866613c428287118a2e1c3e1bc865b900a201c3dc46098a2a12140b7458388ee10ec26345258e5a124e00687110e1d0b1e005800115d109ae1b686e882ff15540d24007800e01640bf805d00b63a4a0bfc00701da016402d8e950eea001e076805b00ba001c7a6800700b6017402b8e1320ee3cb203fc48f092613aa03ec50b0315002635285250b4d001e0bf80ed00fa01fc02d80570e461e8470a817d1eb63cf40ad8e571a0a0e5405880550fde10fc0048f5d0b260f3c1ff8f490b06120c7668007032e07d42b482b1038206f40088013046608ec11f80e502b2175c135854b02070aac1944009887e3d8468280550c1238cc7668f49032e014c2ba800901ca38941358269058e040c32d8328801310fc7b08e331e921824766857500a6065c1ca8021015a2bac00483c5075e2ce627f843495d715d402981971a0a08fc0e182b1000e11f424284291ec6419427540099ec23d7c2eb8008858f15d402981971a0a0154135826901b609f471281c302060ac41948007058e12147b147ef82fa3d6c79e815b1cae34141ca8055094612fc0a590691e920f0c59084eb1c4230bc2428f630ae20ebc00884fd01ca0a0c0c547a180ae016c21d8e171c1e056c6f9839502fe01f403f80550f4210e470e88251c321fbc3048e331bf638440cb83fd00a615d41e78b390c1a07042cc86870d9920961ca84030b260f3a3f7c05700b610e470e8e0f199a01ec70c82011c66384402985750c1a107423e84eb000e123c15d8e1e8f43015c02d843b1c2e056c6f9807f094641a45758e108e930a8c178472381da016c02b8e0d08763cba38fc33306f10b1e2b8805304760b1c0e1465b847606fa004c54b0cb615ec00580090b9a18a42a7852f203a16a238bc7170fde135a003c00700021c7c181470d843e0a522c1c5610016000424182b7073e421c18144c1904e1e820bfc0ed00b2016c02e817f1d26016402d87751d2905fe076805b00ba05fc7a6817f0e460b5c02d805d00ae01547a38d031c260e4c0be858301ca056c00880211caa056426084090ace107470d44c180b601747a78d0300fa01ec20e84eb098211bc30685710aea3d5c3668201090a2cf2306c3930e91160e02d805d02fe3cb402b8e1304d209ac0be8d0305ae01542c181590206041419484eb070614740c5458382fe016c02e80571c261c8c7a38f2d01b609b47aa82551a0601f402a8009000204fc7128ecb083a13ac2608f590b06107c7a985cd044e156c0d2876b0e1a20943064e258726065c02980289c370ebc554c46f09d51e7e16182c706511d2622b83ae8c130adc304471f822e)) (q (ReplayFast.packedGroup 6 0x3c6c32f8497218a17a436286908eab35b47778f0700ba1d5474090d319e91d566b68f0700ba44b2004c2e30eaa15f4004439f87160e7a887c19103a9442e0c88581222143c60c8912304be43c2883c0e7011143ae16b90eaa20715ac88550d38e661ec43e983af217f15fc1de4009903a20e400447558f621ccc3aa90bea053154484d4f15805e022a06dc0db005133d6869808a906312ac1df48298e6640a42d247c18c4a09aa352ce57011512861ca807709860f3a215d10f01090ebe78a88290b260e5421583d11dde3b341d78071079e128c8828f130942440c2a685670aca16d477e8f1b0716120467a8f1d0cba441c2c586a5106220fc3e083a0a20f00ac04e510390523c542c9842b07a20ebc76e81f92193194c2e250c380ca428a702c4ff093933d686184a0955f07e470244a199ea3c541d784a10ace2aba250c8291e2a164c21583d109420eba67ac8291e2a164c21583d1075e1594250c4a10b8d0ebe7668eef10520e5421583d11e2a35b402d81e119ea003c03b8e8105be432478e858b1e2612b41f7910321463bf478d8e470ace125c1d750c99e2a1b248644cf59ada3b347778f151052164c1ca842b07a233d41e784a3220a441c78d91031e3a130c25e8f1307de3bf42b38163221301441d7849509d5441e78a86cb219335b478a882908563c4c1f78efd22264324877510383c2016c2c59116a193194c0fd4aaf82c22aba78cc35d05e520a64148eee9c0b18fc2e248299e0e43248818d6d1d9a16340c8806d1c0a01bc7408055071a3c5416f91070b1e164478c8f1d04be12cc4145107a192440c6b68ecd00de3a0416f8f070b1a06440368e0500aa0e3421583d11e2a3c4c1ea84ab1dfa3b742b381f90b8a18fc78c825f1051440e783842b07c63c4a6eac2bb1ba94326783842b07a23c5478983e307aa35b477e80471dba07e404e48299052075a861c6c91e2937560f082e115d6023a39cc83d0e7120a63c087b10fa60f023d2d0a32185182e30587810f6220a23a8c84f0f4a0c4a215cf150856432476680751c0a01c46b680771d02015400780191dde37548848f1305be07840c881d50eee1df441e88270e561d4485f84ad220d37567668eef03c23a0416f8edd1baa162c2c38f1d1e3218fc8778efd0066022c39887fd0efe440a877c59321dd37560f082df1dba06442c98f4903aa039c3bb8dd5107a1cac04580331dfa159c88983ff0b820a2c06150c9a19210aa890c0f7090600f408b47cd8f9a448a864cf0721923b342c68eef00de3a0416f838d00aa4482834c4ab20d144f615d8487022d44ee16b8132a19335b4783805521923b340ad8eef03c2391c01787c8a25b3c4c2558ecd20d30e3483450c99d0235b47778f07071a015478984ab1d9a41a60f090688273033409c50698b1a43245b7c2df21ed10ae78a842b1ada2dbc0af8593072a101c1e784a31d023c4c2508eef013a44b402380431dfa391c834913496df10ac5b78d6c955f3c4c77e8e4709063bbc78d82d1093e2aba5b7cb6f1e0d44b616f8ecc96df2dbc8968ecca22f023c32e86a5222e1e0289cc6b505e912860fc8edc893f127c27284a09ec301a47b051378686092289ac0f7090604dc26b91338eaa1ec43f9512d9dde0b7c2c68067071a448678984ab077e1f3c4138751026e03dc86150cd87260eba864d0d9077d1f3606a873b0f99386e3e0883f00d2386a5b7c15f1d011d3601e848301ee0e7c09b87bf0a5320f43a6442b9e2a3bbc89090cd219210ac2c9839516de14a42918ecd00b6022c39887fd0efe023c0ea8f1d220a1b1c1e78f1b07fe157477e50cda242429c5b790c922663a048968f1d0856022c39887fd0efe4332896c42b0b260e54294852309860f3c1ff8efd0aba3c6c32f86c305ae3b3402d912ca2672dbc864842b00b2022c39887fd0efe3b34892c5290a46444616f81d4a19344448648f069ec343b486c808e96df44448538eef224a3c1c2158f6101161cc43fe877f16de44c678e90cd9d9a023e0c8808e96df1ccc3d887f30e5a20fc3e0842b0d8e3c4c78d8b6f219e4332892cf610d923c748928ecc885710ac85c510585c20b7c8828f1ca24b016c170912521ed44be3e08483107e1fb426d51258f021ec43e991249ec344447b0511b8ace170a886c0f7026d3d867b090a780b63b327b0cf611e3a3b3488690b9214d4436766910d1e0e3d8478e842b214f429c2c58191223544b685381d488570e5467a802b006600bc77e8e470ace0ffc1d7842b092144ae1ca8567009a0ffc1d7842b005244a623984eaa1af0e2c86b872ca24f14fc2a08028a24b01747aa510d80ba3d8478e8ecd21663a04869805d0f923b32859c38d05ce42cc87b90d9a1b21f427b0cecd21923c1c8868f611db944361ca859119ea00cc85c8efd07fe0f3c25e90fd885613aa7b0ceef1e26016c045872d0e6220fc3fe87c10efe1e8c87e805b032216440ea83030a56161c1588f191ec218fc77e90ef8ace4432870c4bd09d54326766805b1e2643bc777805b0116001486490d31d01432602d82df095604dc3a8882721911f267aa90e10f91448e2c283bca2430784766511f8d4e152a88ec05d21d9446e0ea82e11ddd44661ff85c4a22f1ec441c51158bae152a889c59307fe159c2e351119d9a0784777510f80060352866c5671df9386e3e58f5496df) (ReplayFast.packedGroup 6 0x39ec73e8e8b1cee154c030879c88ff154c3ce42dda02601c45b790a71dfe0fa478f413582be37146e0886b0012381c09a8dd71c1104d66fa8ccb1862380c1c68067095615fc4d583bf0f961f3c84f8ac909b2143428781611be237fc07b8035221a04d424982dd09ae02940bd847f0ed2138a618cdf505ee382c6fd82e7095a0bd46184dc59b8a375e84c84429b8f12b461845ab8b56148c2d44dc5a18221ac0af8009088a43940b08dc501d2439a6e2cdc71bb2372c6e28dcf1bae43a60f182df09561e02873ca8121ce39dc2558ecea1cf018c77787d31dba439c2558ef11c8e3c7a873ce8309521b8c74550e582c239fc7858dd31dda391402f80a101ee00d476590d983220b7c72381e303aa1de42938492a1a315b421a50c59de23c7c0f18ece892f125c81950c180e242e68508446a13301c45b7486ba13201c4048804710d6159c86684ff088a163c2e28637086942de1568108a14b3b6c1ed8edea13321ac5b7844290d7002443580711ba921ae023886b013933ce67984eaa0d3427c006486b8012375484c800920d2057c1e782f70af221aa834c0e9214921ae0ec8161216e21ac07b8e8307e63a12435c2f520d242dc85280a1006a21aa85bce4b07e63922435c061216e21ac73d82e71df142de030886b21670b7c1708e8a90d70644435910f21631c643bf50ad8e161efa854d0672145429e1f983e71e013c362168f0ca14b37641f98dd6a147154c2d250a18b2e0f3a84cce0707e63822834cecf07e63b4282bceef21b23c4a5fec48305762ff2824d0371ddd411e12f904581aa42ac0e94dd59baa3c241ee8f1ea06f1f4c81acedd03a540a677081e31d89404e8098f0907a63bfa809c3e707b63bea7a4c74b001937561f983db1e152dbe2c983ce955f01a4879460989e61822082d04f0209213e1c99108908b019c85b483f80b642a241ec1e11e9120b6367882c90770cec809439d87160e723cec5810f3920d62c290f0906701a4834482f83c64392413c33d209120461f09028901f163c557480780b63752402c06522491ff61c990c48ff701a485947f980d22dba0bfc18f02fd1b6636786d88347063c0d141a1831e06820d3c18f034d0e6e1c5839a87430e2c1d047f785f640da0ebc19103ad07460c881d0877f0e341df41d38322074a2e5c27d0b951fd636790468dab1b3c36a43c1871a0f0236bc6cf0dad1fc61f690448f7b1b1488147698f7a1da23afc7bd0ebd1d0e3de87428f57201c3d5406b900e01aa3d8c80710091c563d887148e371ec438d47338f621cca3c4c7fd0f111c663fe87188fbf1ff43f847d18ffa1f423a9c7fd0ea51f5641787d48f0720bc3c1473f905e1cfa07dc83b01f51ea642287a88e8b21143a247ad909e1eb23ccc84f0f311f6e4138834883720cc20d472990661ca23ecc8330fbd1cde41f87368f4f20f43d3470b907a1c2a297c8110a5d1f5e407852e89c71fec27147ad8fea138a3d5c7f909c51ea63fb84e288371f6420d47a78fae106a3c4c7db08350c4e3d683128f0f1ea418947858f560c4a3a2c7a70625083e3c3820e8e531e1410747158f12083a07dc74501f501ae394806a801b1c5400647138e260032385c70b00191c6638c800c8e371c6c0064f558db615ac8684f1d80c6448a789c06921ed0bde1ca82f69dfb0f8c88e455b832e42620d2c55b03493bbe0348f548fdf05943f74d0583d23412084c167021108760cc821c8387065c0e141c1832e07020dec197037906fe0cb81be879f0e541e742af83360aba23dc39708f5060e0b281829d9b0cfc81a44a18b321282740c50320ad38ce7658efb0b02094a6b6c06300d237ea3bbc323063e0bc21d7c13b0051094e1f68d6c801300240af83ae83ab16040c8877703a90936126831904a520762b8807f1c3d1e9606781328f0301940c8910d21424292261c3ed09850ebe0048e811d9a019471983af0b023bbc3c081e307a23c4c3d283951e3a00223c0cf131d0238cc1ca8009075e3bbc76681910b02078c16f90a50f021ec43f9881d199a169c77e854d0802387c23e84d71e3b128c25682f71e39411601e84c29e2f0d948224f0782fa039276ec7b10f01391e0f1910a9c6700240b08e32873b00e41ce4e339c8e0ebc783857f1dde3c4c76681e31c66057c0044e339d0212ac8514d6d807a333483384c299eb078c856479d83c6023c3bbce330b4d1d5624987ca80130ebc6b690e900111cc68998136801335b41d790e70011130e1c58553218100266b690a70986056c3ce83af1e263bbc3aa8d6d1d02002478e87310b32130c1ca877719ea16047664cf5875e3b7467a8efc8eef0ebc7408813107a1ddc8858ecc91df05cc0c547319dde0ebc2cd8ecd0402441447786b511ad130e77787551ada1e747238f150e621ff43bf8163098644c2418d05506e51e8e1c688308f3b1e740ad87a29dbb00cc8588ccc8f4735b4766805b075e16043aa8eef1c8e3c5439887fd0efe023c78e85990f4504166f984eb020a11ea3cecd6d1dde0ebc76e859b1d02016476682010b020b7c88590e50f021ddc78b87b1107a2074395879d0b52022c182862721720dc4869c2450531002625680089e37040427547a38e621ff43d187330f6220741d785a721aa15342a88f171e36197c36286db0d8643ac3494491892a124267ac3af0b4e43542a685511e2e))) (q (q (ReplayFast.packedGroup 6 0x37bc6e78dfb8c4e18b48048fab070e3d4a6fac045008601047938e751bde31f43e3871d1be334147e54ddb8b0207940e94dd980b6079478a4dd795322a7c2668a909ba717dc32c414d805205340724dcfa15231f26b6c4790cca04225fec0f702652c8e1c3818a8f47019c3d148458a2a1ea440047a58c5a3b9211ac2a3059507561558f5e826b08642a540a7814e37f409a815f014e00240b0823507a221ac0ea8e7917fa3b120eacec510d601841e88edf1db610040ea8b231dc1143e2c785630c6e170a26bc5630b8508d62038442827316341c68061032203dc01e8493018e2112053c13507a2029c203840d027237ec7038e031c0235b42c6815f1bea12ac1df87cf1592058426b84831be104e609a80a7081a101c1e881391d963b3c764806302be39dc25583bb0f9e2b240b084d7090638f209cc135014e0f4411a850f1dde1f4c76e87cf213e16341c680610322057c0b081391de23a0c72482df007a03dc0eb87a50e3504e677787d31dba1f3c564909f0f9641f42c680611ba6373c7208e3905be12ac09c4dd39ba612ac54c84d70902120c3658e4c9ba71d3471c450f826a0f4477787cf213e01842068eff02be05842878e7d1c8612ac8864dcf8f9633be83e874d807a120c1cd450d8aca164436385c2846b04d40538407081a3bec7848dd707a214340af8e7f00c205847768e4505be44d43a68653070e0a6414b836d0dc608d413d450d826a029c203840d1df63c241e88dd300c206440af81611cfe14347224bc586d20ca23f6cac90f9d1de687684a90ef11e063ac900e827304e40eb40a7814e110a3bcc7cf15921362053c0a71da23b1c09a84011d923b3c6fd83d10ef2058471e47798fe2120c3ce87bf0f86142c294874b1592057c26b8e77070e12b402f80f722423b5415d85991da6062c362865f02e644ec36140a7826a10040538e091c0e38046ff858103c6333412988131be240bc0ae8df50193019472340a7826a10040648781218a0f440af80a702c23bcc74282df00c2392c07b803d09061fb43bc84da8fdb0e2c03081910fda1fac83e84930a5240bc1cf81330a46033c0eb4779890600f407b850b070e0e6c3df852911de04ca286c03d01421de2053c009026a0f440648401218a1e040af80610322078c0b08e7b19de0e2c72080f7007a1fc424187bf0f861c2c3a58ac9014e028489084db09ae0cdc27981710a1a129c5d5c7ad0ead1e7689787f08f033c040f18eea8ef30e2c07b84830e161efc1cd41d583aa3c047928e85178a392c173913483ab16043bc855304a6075471c82e71c9d1de673e8f051c860b9c25687808193018409a840107a200240648f1f1de21e7416f815f1d05143e73e82df1dd5032609a8061032210046eb83d10012143c0af8bab16463bcc7808e8507160b7c0b08e4b01ee00f4241877903a2201406490ad073d1de63bc877d0926427c0638132975701845148b2302c23c04725848314461b1424f4b238b02373c409902f02c216045d58e471cfa094c71c450f80c210041e8850f1df23c9478285811b82094c859815d1c9d143e20083d102be143c17a82e7095a2c8a6ebc09b026937563718ee49ba304ac249479d8f3a3bfa6e7c5a70b56154c31686e31e05372e4098dc79c2a3bba5d5cef30b022eaa6e2c4fd085d1e762a9879d1e461604887902f1026428c371862d1e4137062a981d4999715442d34c7d8072383a5fecc311dad2f1678f84ad1e4920be76f84ad1dd111fe23f80d485bb16042c68f0a826b430416e815f026a37d47038e030956019c0b08df11bfe37ec16f858d221a42d41df4135826a430416e815f02c22f144178e791dbe018c25583bb0f9e427c76b8ec51c7e0b7c886482f85ba430409a8161178a018c1c6800917fa20bc7248ef11d9e03dc0c882df1dde16343e787d3213e3b7409981d704be033c790871b101e00f42b38efe905f018c25583bb150211143e7863f159220bc63e4bfd826a057c16e90c102c22f147418e391cee3bbc3e5907d17fa159c2b28e7d1d1200f48674bc59db62f145fec80f08892f167768e451e12159c2b28efb093e0b445fe8f0e905f114c26c4135a1820b7409a815f02c220bc6fa8df11bfe38246fd8e0721d2380a4d5c4ab218520be0048445105e39ec7768e411de63bc47638eef0b1a12ac07b87cb1502211483e80cd0fe22f147758619085a31f43178ef4905f332c02f882f1d963b4471e8ecf095615fc07b83bb15021f3c84f8ac9221a136416b845318fa21140668619135520be02f82df105e43140f18f0b1c963bbc25587cf213e4432417c2df20ae3c2c7848e45105e3c347194ccb9d0639fc71c8e851cee078c2c08eef04a6385473e8813085a43547434c3185be415a5d5ceeb1c823bcc1298ef093572eac0978bc485bb00244d582dc94cb18ec2e049aba18200246ea8567088a203c852486ba0523b5a23fc73b0e2504d609a815f00120b7423f8e011bea381c6188e03095605846f8848318ea13fc218447f9bae11fc221474d895612b4788447f801204d416e815f05ee058417a850f00be1d3477f8f1f1e463b3c23f8ef08e9b017c435874d01d237446e78ddb08fe372a435cf251da20b9c6e3474d90d63bac7208ef91d8e0e2c2a982e70e9921ae4358ec91c7a3b541c5855305c61d36256874c90d70b7c532450f9d0a) (ReplayFast.packedGroup 6 0x3db42c38f0d0e56022c1e88e0b1fea164c21d85c51c6e15a412f8f270e76074a786d0090b0e10ac7838e7d205e38540e9825f1c6e10ec7fa8e0b07793c1e3a68dbf1e0b016c7b64f039be20fbc76a47718ee2045a6e3d0091eda161c3a68dbf00b607d47938031085639f439d81d304be38dc21d8ff51c161f223bdcdc70e551cee3a68dbf00621dfc857808b200a0fbc704442b8e9a36fc7fd8ef5201210ac7b685870e9a36fc02d81f51e4e00c47e58ffb1cfa3a2c71b80a90e76022c395902f1c923b0c0398f068e1b1c340d0473b8e9a3c0c6df442b9ff63db473e90090e9a36fc02d85871e0a38dc075825f03a61dec3bf873b215e10aa782d0090b0e1d346df805b1f9639f40548efb1e0a3c347fa807507fe3f94019808b107e1cac12a902f01ca39240be8ec29e1b40242c3874d1b7e016c73e83bd18621f4c7618edd02fa01cc0e9825501c93c16054874d1b7e016c7e588db1e0205f4782807301ca3fd412a90489e0b02a43a68dbf1aaa01d48958fe500660394781c255107d3c067e58ec305ea0b7c5904efb8e9a36fc77ac3f520093b562b38fe49d17161c02d80eb1d13097c0448f4703a53a1e7f2874d1b7e0fbc8024e858fa20ef2741c43b1c6d37c680283d10e9a36fc1f183f51fea3fec2c98df09cff1d346df83e3200939f63a68dbf1eda07847e54e778b0a017401680ed010e0ef2705c74d1b7e0f7c1ec8e0a9c7b08f471e40878fc6021a39ac70b0e6a02f2727c3bd21b6385a726c03d056e069a724c06505be443a723c57303812ede01f83d7034e2edc84d4e43824240b2720c13f021138f62b481be9c7300fc2b08e33056e1f1c38e81a69c67120c1cf474d8e9a3eaa705cffb1c1310847f24e0789560f6c1df4a658b1e29926fdc57503811d363a68f6c9be319542e24dcb8aea06fa599c0f720d204da3a6c15f1be2401c6fd90051b96058473a8ec30e9a3fd40388593080e380c1e7809d1fca011424184c91e4e11bc59981db1f951d360b08e75200a372c3a68e3700c216343d184ab0f9e427c88682df1f9537c67038df09c031e8c25587178e2e1f3a3aac0f7014200d41c687550f4537c62c08dfb200a372c3a68e3700c2058473a8df11e4e01147e582531fca15d40df823d1bde028401a815f1d8603dc86c4df18aaa37c42c0876d102a169a6fdcdcb02c239d40ec81f903e6401c7e58f270b0234145db8e009b9f069c7934dcb9b963fec1e8874d1c6e01840b08e75200a373c80383e10b020fb47fa8fe500e2011c04e81d903e63f2c7938d050ed640bc0e9825f087240226e7d0051b963fec1e8874d1c6e01840c881611cea07e432a8dcf1fca0f547fa80710b2602742e28045008215947938def20160af40508e331beb00f41c580f71e9244826e7cdcb1ff619540fc83d10e9a38dc030819102c239d42b38e0308421714038806f1bde15e47fa8ec3014200d41c680f709561c6c3e983c09b970f443a6844b200a0fcc1f390071fca159c407844698fb01c44d5c40701391d3603689ab03b21d347f28e03200e31f47e5474d9f9626ac3a6900718fb078c7b6474d98fa0f442038f6d200a3fd42c6874d02c239d23a6c74d1c721efa63ec9ab03b201b404e80451e4e3f2c0ed8f6c935726ac0fc90071b963f9463e83e907ae382263ecdcb1fca26ac0f98f2703f2401c7e58f6d18fa37d40218ffb1cea34143b58dc71c85372e4d581f9200e373c7b68dfb07a210047fa8dcb1c0137ee02389ab03e63c9c0fc90071bf637bc01b85551f963db47058e75092e05748058ec3057201940d390311c8d382e4d58fcb03f2401c80281f31e4e373c682876d102a38041f983e11c13390c7fd47718e961dc24d5c06d200a058473a89ab200e380c7f2803d1c12011479385611f960adc0d387710e9644847194e0980da02741e88c7c9c07011c206809c9357373c80281611cea094c7f2806d008e02742008ff513563db263ec06d18fa401c0fc8f6d013a101c7fa9005135716340af81611f963b0c4d58e7498fb373c63e90049b9f16047b64c7d9bf637bc7018ffb1b9e31f48338e009c0738247fa806d080a380c04e4e098afe382a701c1f31e4e3db47e58e031cea34143b987c50fe24012701c15d1d86019416f8dc09bf701047048ffb1c0638f46fd81f31eda3c9c2c08e491fca0fa47204e499c920fcc8024e498aaa16047e585a5102a204c40c876d1b8e13046828ff51cea100424b900b02ba0ae418182df1d8537ee71e8e091ff6380c020806d013a0f447248f270aaa37ec7f284011fea15fc2d288131c97371c7b64dfb80da010404e83d11c7a38246fd8ffa9c9301b4020809d07a238f47048ffb047a06fc1d28fe51bf737ec7b64e3d8152010471e8f271c8b08f40614e09808201b470481d908ae027271ec1e91f95382603680411c7a382404e4e4388763fd2720c03f0aaa169440a907d1c2d38f621e90090af60f44202840b1fea3f948028e0b9c1638e670a87a31c67057c7614e0b8aa6204c84d4e099eda07cc7938fcb08763fd470483e1200938266e38c310ed63b0c682815d1ce9380e7b68e031c0f078c7e54e039f5601b4316900904da3db421f8ff507ba3bbc3e8881b0b023d8c3138e01030a3d4a700c1f31e4e15542d34dfb8b0238046fd90a29c032054409907d205e40143f88e7502ba3f2c0648ec29b9f)) (q (ReplayFast.packedGroup 6 0x34146ed910f1e4e095412b825b05b20a5411e8def02d61e1439084451fea0f9431985a4888b11142d3453394e23fec7d58e750c8a1d346df8fcb1eda07840178e3704ba1cb4395876d205e3b5412a8dce84bb1d346df80570002097404580e71bde382c2994dcf9eda1d346df81e11c6e015c00081d30b1a14ca322c0010c8a3eaa538ce750e9a36fc7e58f6d03c200bc71b8057000203ac04290af103629c43138fab0c7e401c2c083f70b4929c67d5874d1b7e3bd47e58f6d0e9a36fc0f08e75005e38dc02b80eb010a1cac817872d0eda3a248038ed504aa0744000858f1c2a41f47778ff5200a38cc7f2856707fe171453881f505f6373a76ac297052a07d410f8e111e4d3a263a68dbf1cea00bc7b68fcb03c238dc02b80eb010a42bc40d858107ee169a70dc00108723fd470d8e169cff15d473f4e858c7a3fea544c74d1b7e015c1ff83d1151139de85780849c13013c2b982c9038120a63a6808d1b7d1116000874d088a36fa39dc02d1c4d17562ea821c8b531d346df83d107b23b542e2453388723fd2222c3f708723fea112c5430a661a5a000c0011d0a38da000c73b044a401c8048e7d088a16a479385550af600042d2862d1ff639dc744473ba01239f41129007088a16a479380010aaa15ec2d2862d1ff61d346df805700ba1cea000c445000237bc73e874d1b7e206c8578f010e9a36fc73e80011bde111440d90af1be238dc4099009044a401c2d48f270aaa20a47048ffa9d0b089480385a91e4e155422280011bde40242bd8e7d0e9a36fc06ac0d51be300b402b91068b534014782872b1c2a1114112900720123c8c2d4862d1ff637c47428e371e3a3fd22d4cf05215e206c2229009044a401c2bd8e7d0b5137c6782872b1c2a089480390090c5a37c47fd4f239e0a42bc40d8445044a401c73e90090e9a36fc02e8ff50b5618b47428ffa9e230e1c14b4f05888a00046f78e7d0e9a36fc7448f01800e0232744c4450e9a36fc0008def005a39f40454e859d123f941fe8e849d1342bc40d9009044a401c2bd8e7d19993a161129007201242bc40d84450af639f42ba8053083a43342d38225200e35542a8900b091e13aa73fc053219939de3958e099c2a37c62229009044a401c2bd843b15130ef47fa4829805a15ec076862d105202223b8c74d020236fa222c74d1b7e0894080900680030894803874d1b7e0004080c3f92009000e3b881a680031d346df8f05044a401c0018f270aaa0004804857b1cfa1d346df808b01ab42bc40d85a68007000473e874d1b7e035471b8057011603540018e3681ab012c6f840038e9a36fc02b8225200e4024395902f1eda097c6ed4001888a3fd4112900720121d346df8d55000200ac0018031006600bc7938fe51cea10847fd8a89020238dc7b6825f01aa42ac6ed4101815201d4712810121f92a263a68dbf01d637c471b4445888a013402580491fca3c9c73a9009044a401c3a68dbf00ba15ec7428225200e154c73e87731c9a3f2a222c74d1b7e01748048e7d151238dc78e87d30e66022c1d884450e9a36fc0198e0895131d346df8a8900623c9c6f8d087047a3eaa544c225200e1d346df805d201215ec41e484f8ac238ca112c2251f5520f673e90e28d4b014424b442b85723c8a160c5650d96170212ec74d010a36fa112ce7d20121d346df8f07085637bc7b68587044a097471b80a101ce411a12ec74d1b7e39fc7fa843b1dea3fea112d0091eda161c3a68dbf085637bc0168f071cfa08947fd82591c6e10ec35242598b0e00b40738e88844b40241608f6d0b0e3f2c0fa8f270e9a36fc2158def005a3c1c73e8d551aae03b47888e8b1e02022441e8e371fea1cb43958ec300ea41f43b6902f16de3c840e9910f097e3f9412c825d05b213ac2b384ed109e39d415b81a1034e08942af87af109a1b642818a88858310ac6f7874d1b7e0b047fd8df1200a0fd42198567201239dc7fa859321913c8e2af81a685830b048024f0387b20ef2160c74d1b7e3c0c3a68dbf085637bc0168f071cfa0b047f285671b8e15e42c986a5a1c63fd2160c74d1b7e10ac6f7802d1e0e39f435282c0873b1ccc04542c185823c9c2b0842b073a37ba6f8c2c11e4e3c446f88ffa9e230f443a68dbf085637bc0168f071cfa402407680890e5a41f47908f111fc93c862b08e169be30f441608f27085637bc78390090812100c7f28ff50ac216147b287bf07390b063a68dbf085637bc0168e7d1be20b042bc85931fea3c1c3a690e31b7d0b062b482c11ff619542e282c11ff637c43a68dbf085637bc0168f071cfa40242018ff50b0a438a160c2c10856112c21942c19be215a42158def1cfa40243a68dbf0582371c7fd80ed14423c461ff8ff51e1f16147804dc78caa20d620485c4858315a402981c11be2371c11d842b1bde3c1c73e90090e9a36fc2bc85931fea3db441a8e371e023fec20490cd09fe0b02780c02d01da389a160c6550b921a1c780807302fa0b04786c121059d0b0615182a5058240b40ac4df18ad237c2741c5930b89371e6e38f6c9c7b0a8c1794dc78ad206fc02990090b0e3f942158def1e0e39f46e3872b205e074c12a84330caa0a4a6e3c74d1b7e00b4045808507d60f640738ffb0e773a0c7fa442b8e9a36fc6e3842b005600c471e8f26885710ac6e386551e0e39f4804874d1b7e) (ReplayFast.packedGroup 6 0x33c66788053008e32ba678ccb7008a33c2793c5070611182e30581d283433c9c0d04f47872a112247bc16902ca03920d0c1a106360c9c127832102d2059468d8cc51a3a33ac113827319fa23dc12f883581ca333a0d0c31b064e093c0b384e702d2346c6628f2719d6089c21a8437072600a467e883503b206840d28d130ed61634034902f03a6059444e843d199e033442f483599fa150429c88d103be346431e88349e4f059c27381691c4a10da792c16702d206fc0cb853700513c8e1aa83768343139c0d041ff88020ffc0ff48f782ce05a447b88f500511c5e254871721d93c762698a869443025c04a8a208bcb17942f7854a9e0f0e5c1ca84c69e0b118c1d384189e030e8c2174efb842e09da77ac393085d3b5633d868b0a953b0e29e85310d2d3a262798e369d0f13cc71b907b0a293a162798e371cfb41ec28b4e758a3203c43a1c74310110c260bd823195561452116c231061208b2725c45b088d38de19d80b902e109e6312827584f20c7c13a4e1b827e1322705c6af0f81373e3608dce9bdf1ddc1394ddb88ee04226e7c14b05e536fe7bc86db1ef9355e2b781be8a67042c2994ccb8cc611ea618c68105992a262b781bc94e30c6418a831704e620fe37182f0907b082411742bf8ce60afa2f8c7190fad179e2f885e70a9520a63358ecc900b0ce433986d48ff30a8c16747e38ada43323e4d03f0dad0afe19c82bf0da91e7e3cd87648f2f11cc084478783ba3cca3b8c75f0fc91d3619f873789f2176436b470d835216a4322c6db049516a60d482cc8a9b11bc26345338cd60b3a293c1c505d5148e1e681490995144642587b10a210afe3cb82be894b0c8c125449786be09da24ac5690379096e02d83e30b1a022c3f183be8387120c01e906d073d03f602281be81ab101c84c40878ace4462000c0fd03861d346df8d55000200ac0188033005e3c9c7f28e750ad20352000c001010e10fc7fa874d1b7e10f47fd83df04b503f61e8825b038603f43a68dbf00623c9c0fa8faa892316340e9425b810e3db47838e7d00021d346df843f0f923fd20e1c08700021d346df81c300ba096a0e1c0870002096c803857f0e9a36fc1f28495005600cc7f2802f1cea00b46f783bd0e9a36fc80383e50afe1f4440d84911e4e15d480380fd1cfa1d34665900b0592070c11e8202892b1d346df900707ca15fc8658e7d0e9a022c6df44918e9a36fc80384911fea0f942bf805d006220f2248c087087e0002222cf01011503f60438001087e11143a68dbf01fa3c9c0188f6d00b639f486f8ff51c96111604380010e9a36fc21f8ff507ca401c000858f0e9a36fc1ef8e850b5103f604380010e9a36fc07e83d1087e3fd41f283df200e3fec2c7856904bb18f42e240fd8002021c07e825b887e3fd2080c02f1e2a395c26140fd8e9a36fc07e8e75005e3db402d8e7d0f9103f6080874d1b7e021c7b6805b1cfa096c07e8e4b0e56097404542d9802202b43cf81c084bb00cc0168fe51bde02a47124101810e01cc03a8ff50e9a36fc080900707ca096e7b68ec31cfa30c47e54101810e3db403a8ff500e63b0c0078e7d0ad207041588fcb0ff20b7c57540879cfa021a07dc5811999021e7e580fb0e9a36fc71b8057010e3f94019825b01121cac817872d20fa3db40808ec3100a385a080c15b0201096e3a68dbf1c6e03ac7fd810101f6021c7f280331eda015c045872b205e056c7e58ec3100a386a07dce87010f39f404340bd8aaa00c42c080570e5a1cac3b6902f02fe069c6ed910f053a0cd412b825b0ea21e2c1174087810e37bc71b874d1b7e10847fd80eb1df620a407d80bd200d03ee3958e15010e37bc08080511eda35542b384211ff63bec7778ff507fe035624890cc817b1cac8178f6d0e9a36fc71b80570b0202f2043c10100a23db471b874d1b7e021c80381e50b0203ec24b900b0aa240141fc80d481f73db43a68dbf010e401c2c08e3703ca0f446f8872b205e015c05ed10f1f963db408082df02b63b0a043ce370e9a36fc073802d1eda015c802825d1fea16341f180bd010e2a2205ec101200a1d346df825d1fea0f8c7b6858d071a159c000858f1c6e039c050802d01620144085819100ae355c8668495086a18f42e281d91be21cb43958737092640bc70a80bd03a63c4c3d183bf0676095c12d829f094a03ec3c3425d8202159c02883ff219a125400080b1034310e421a416b805e0fbc719410182020e1c7d541019cea1d346df8fcb1eda07840178e3700ae0404291816b1ff603ac042872d0e561db481781d31f56095416c8295043e09740d08f2685b3190c000425d8e9a36fc73a802f1eda3f2c0f08e3700ae03ac042872d0e6e087c11e8def014202f20b5c1010a4e148c73a874d1b7e3f2c7b681e1005e064471b80571aae19147d5825d011620fc396872b04aa095c12d876d205e0a5c14a910f043e0b640d08f27047a06a46f780a101ce124c0b5810d0ea2294c3d9837883430adc0d0425d9f5639d432281010a9a1d346df8fcb1eda07840178e3700020f443b890070b1e09742e2872d0e5607d43b6902f1e4e373c15b82550e19040673a874d1b7e3f2c7b681e1005e38dc02b8533200e1114080808a888b3db429990070b0229c47fd8fab1cea19143a68dbf1f96078471b80570002180c6ab872d0e5642bc3b6902f1036)))) (q (q (q (ReplayFast.packedGroup 6 0x18fe020809c88570c9c18d816903ee07e401c824b0082030a018c44b214a110c8228cc91c8a112c193831b006202f61259098806302f4854904519920134018840102d2059c1c98071005214e422590a5088e203c6a783f31a9902f60b48167208a3324854804d072600c40388029080242946698e4508960c9c18d816511624264437809d0496033413e89208063411485490a519a6391467d8cad198200c407580571a3642ac8538d0b1a5e1ce40448e8b0e5a1cac05e8d510eda40bc6a7863f0856023c8778d530d8e3552855d0a50896110a854c44b09ce10ba0b5c04919ba05ac6a650a79c8a33ec0ee8d0aa14b112c27390a7214a10ba423c8471c21429e68d8e4519f6112c136806d1982342c0ee8d430896346c136806d1982391467d803100e6339c12dc25b1a9909b60b4816501ca09b422050a5a08a332402683930896346c84c8e4519f6059c0b4816500ea03940148cef04da0a0413e8d511a16021c6a781df0c5a23b284cc4e702d2030c026842e9c8b4114664804b02d2391468d506d83da023239cc73919813f960b381691fc9411622584e7016210d239cc3f51a99074612f85872089034e0c88739205e074c0e880d30a5604a438550699a1607946a7505989f2415e19f86d6a09340841bb504782ca062a814c0710885404e1b8818a9e933d2408b50098ac617126a0c6af0989096e255825a906700e4193832109d233144198ccf01ce32cc037807119c609c46898d17098e12ac571ccfd19c60c8419281651a1a0bbc16f8ae3019a2eb2419c06d00ea01cc6598d1319fa338c68b83e31066343269ccd391a820f5c1f68d3e9a7334cc69c83e11a6d35068048d40a01712ac4e0500987aa352a803c395088140160b381690726011c0144ffb8c3209ca7f2c197008a00a27a9c327064205a40b280e5087e09ca423d03103a515562aa83e307b234da2aacd3307de34fa222c05d108e3bf2164c881099a21ea0e1c2c9024900e666280391a32345c68681c3196600b40f683f9088a42bc40d85551a2203ec67e455582ce05a47128ceb0aaa169c2c08cfc838700e468c8d171a1a33140d08fe50386065c6758cfd03fa00dc2aa81e90b02236c2d38815102641f47a98e171a26100468841c38072346468b8d0d03423f947fd816702d200a41c983951a22344c2a9816102be336467184ab03853fee0238045008634446758cd903d238e27fac4ab13593f961f683f31357344420f8d148f9b0eac24d46498aa61554688805319d507fe0b381690a8e416201cc16709ce05a43e681ff00520e4c2188cc502d2059c3e681ff00520e4c6888039072a344c67781a10ac60c9c18d86491a2e0f544d5824919d6158470b87c70e663f946598f611a193f960b38169081e240405c886e9ec301740f3808a93570e5468983931a22345c1ea80390a8e26ac2078cb300ba3d8436586c91a3e348424087169ec301742e181d91a1a33f473b8f610e5634848178e15155d39de0f0808a93570f542e285c103b207dc67e8cb300d220d404541ff9a2e33140cb8ceb006e1f3467781a11356076473b83d11fca345470981ff081a344c659805d1ea603b439580889fcb0f440cb8ceb0812100c6888d130ac23d4c3df8e169cef39dc324841f1a22065c675831b09ce0c9427482c11a3e126468682cd09020ae44a24e7799fa065c675831b064e09242a2856306420c9432386010b82384c866867f1a3e1b2468682f1059a348415c82e1127126ae3e68e7719663f944d58d129fcb1f3467781a10ac63f941e883db0b8a192468a4fe59cee32cc0cb8ceb19fa3f940ed8d0c9fcb139c46d840d081e10c27a9ccfd00d216340cb8ceb02ce05948178e150f460efc67184a302b20b5c68681db1e2539de662819719d633f418d83270492077446880b910b533be0b38169224d1f360d08cc51cee33bc0ec8fe51ea632cc6888d1707de1f3241ac3ef0e5a1cac83e8e1521f23bf468f86c71a411f3632485630f9a115c2e247cd864e0c842c785931a3a33f41398d1300b620d447b8ccf0142097c3e64fe5834239dc67781d91a2e34440218cd909ce13a4241849b1c26158c2748649081e17142c985911a26348426283d5095231d2677ce771a2200ac68b8cef196601140218ceb19b2158424183a10f8e1c747268d0c99df33bc2c781a10ac6005400b85d30a96345c73b8d11005633141f78e130872344c2228fcb80ba0fbc396872b20fa385487c90ed1a3e197c6904cef9cee344468b8fcb19660fbc0158cc519de013c675856121ae1112677ce771a22345c7e58cb307de00ac6628cd9088a33bc3964fcb9a2e39dc6888cc5064e0c6c27384e9008a010c1248cd90936120c68e8327064233f413988f7199e097c5a780b914893d4e7098e7783423314029804719d632cc7f28e768eff1dfc3e883c0906b05a40b280e7106939de0238cb30056345c1d38e770b26164467e8d131a4212a412d4e77808e32cc0298ceb083e345c0158d1501da0fd4046872d0eda191c1608d1f085634320d0c1a11a3633147e58d11008e32cc0298ceb0056345c7a983e307ea344c68a843b199e015c0738fe51ced3d4e0238cb300a633ac0158fe51ea606927f2c1e71a193f2e2738399086d3eae1f78d169edb0f546a64f658876334a7afc3d1011939de0d28e770ee53d4e3b990af0889) (ReplayFast.packedGroup 6 0x103c66083d100c234ec6a990f90f8e1ccc02e80331a5e39dc6854079832e018469d8037006235240b384e709d205a403c8cc1080a35346a181391aa6126424081a1012605740148ce71e0e402a0d0c0311a9200dc03c8cc11a9a04e40308d3b080a350c2bf8553032e0f440b3831b064a05a466e803d1c66094c3df81d91c2a1e8c673806f005214dc16781c0827300dc0188d4900f233042028d430afe35340308d3b1a5e04e466e825303c6342a09cc09b1c1101e60308d3b0aa6166c0cb803707a2059c0b4803300f2350c1ca80291a9a41a402a810119ba022c396907d073e43e423e81c31aa501e6030807b0b3600dc1d8841480c300c46a482930062352401b840b198210246a781390062352401b840b198200b41fe8d4300ba10246a7857f07a2438a01bc037034e0184669807500da01e2001c55f057a000a030c1a7006e0184673806f00ee01e666087391a8501860308d3b0062352403c81a1198200b414941a180f20e740d380611a7600c46a48081084233046648035034101e60d380611a7600dc0188d4904b601e42108cc91066039c660807103f2350c6a683e11a9d01e612d8037012200c46a480611a76108466480a104b6076409380c51a1600dc02a8cc100f210ac39581d101a510ae01b805501090e7601b80711a86049c6858321064a13a46a684c71a5e0bbc25582df14cd096e01b825b198201c46a1838d1a1606440308d3b00aa00c46a48421199202840b08d4d1a5e337425582df1665096e0308d3b0062352412d80e705271084664425b824e00dc062807b00f2018469d80311a92346c12d90690b261954043425b824e00dc062807b00f2342c0188d49064e0c8412d8a1f087209ea12dc0311a92074612f8292834f074466081a700c234ec01b80311a92342c1ce8cd300ea01cc2108d4319ce3324016825a873b342c0e88cc1034e018469d8037006235241ce8ce700ee350c2c68421199200b40738e26873b031468581d1006e049c03c81d11982069c0308d3b006e01540188d490842332412c8293887235420e8c1a702ca00dc02a84e900da01c40378cd31a16350c6738d4d098e163425587a315ee2a043e980cd2069069e0308d3b006e01540188d4901f63304036807100de334c6858d4319ce10846a6816103221634664875519b904e60f68d2e81f7248468540619a36018401b84e901f63304036807100de334c6858d4319ce3534263858d09561e8c54087cb027206860b08cdc81f7342c0198061006e01546a68d2f0342078473b8ce70e5a1cac857807720fa40bc70a881b1a8643e404780fb1aa635546a785910cbe1b1c55741a1824e01840d0803700aa0c841928d2f05de078416f8b211b8207d46a741a180c200dc67d81dd0ac200cc02a800f02ce3534045872d20fa1db41cf8e33034e11f487d8cdc80c301844588cc082d715a432a81f50b89018601b80711eda350a01bc061006e139c21b403780c233240b58d4f006235241938167063605a41c98e2504a200dc01481a11a9a074421c8d4307c221bc05c88fe83a3334c68583270642354413d825f10c202e447a41a182d6353c0b481671c4a33ec68581df0b0200c46a4843b1a8601a40e883e11a9900de0308cc902d2059c7128cfb02d6353c0188d49008e01446608cdd03d60eac1ce8d430876334c0d0805701ce028401b818f1be221c4149439d82d6353c0f58061199200dc0c7838d0afe0f9402e81d119a602840738df1052729fc396810f092507460b4816501ca09541de90371a1506861fc8d4c80c305ac6a780311a92108469d8061005601040258049198233ec66e81eb0342130c6a641a1806235242108d3b0f8e1c740e88d2e80c305ac6a780311a9206846a184391aa215ec1ca84211a76154c0b38169018600a421d821f1a16065c6698cfb00c2097c01f81df108d06860b58d4f006235242108d3b0aa605a40d08293073a030c10f823d19f600fc79087c70e3a38440ec81eb0c7e33021cec293006235242108d3b0aa600ac020804b1c2e330467d87c700ba07ac1ce4293806235241eb84211a7506860b58d4f006235242108d3b07ae00c46a484211a760ec40b58d4f064e0c6c27481690342330402080c31a9a057c1258ce7098e3fd47f241a18aa615fc0198e1700ba1efc70a8f0282d706840b58cc1085618fa0b5c0311a9206842108d3b02ca00cc0b58d0b00b60a4c4278d4307b216347778ab11c4e1f4c76e81d304aa03347b18cd2909f342c14980311a92108469d8327064210ec21c8cd31aa209ec12f88b116290a4e0ee8d1b19f6012c11e8f2482d7068468d81d9006235242108d3b006605940fa8cfb1a5e07443b987c502d60a24837416b806235242108d3b0ac205a40b580c283a315840b48e111c9a087c66e8049018506860188d491992213c6a1843b0872334c6a880a1052633040738057034207640e88d0a834300c46a48593034219542738087086d22c61f78d4c852706842158292909f33240b481651a1601a42c688b11dde1f2c3e9907d1dba1ccc42781d304aa03946698df1198210ac04e8a21019a2ac2427c1d91242330404e8e0302c200ac0228d3b1a9a33744278cfa9243078469748b18e7233042158e031eda34ea39cc3e31a990a4e32a832702ce0c6c19084e702d210dc71285671b8e09442c7827b0525)) (q (ReplayFast.packedGroup 6 0x94c0308169018617f42e086f702ca0a4e37a818a84b710b411fc247047d09660af84c884a7003c0208038848f05a412380c2847f33ac688803f047d070e01f85611c2106f6036844880c305a403041a780ea3d4a046c01f1ead022600e801f0ac6174c31b858f0a96170419284e90d4e0b04334405580f200040468d13037a015468a81a704a634740e180390dc602220e1c001034e070c0468d13037a10b4688823f80f200040b480c3043e091c6758561047d094e00081a700aa34540e1808d1a2606f402e807902d2161478783bd198a1f2c21680c320fa34441238f2119d5069e01681a7198908fe70b90731c210226690808901d6333c0398cfd0ff6338a044d0f51a410156000808d1a2606f402a8079083e34442138d170066344c02e88330112111439588351f9634848178e150b222abc67e41bd87b20f7c4d5408d8002023468b83f507de26aa046cd17047e01d4667807719c633f402d819100f205940de8833198a023401680a10e5a0f341e38a81142621c46e841bd847e01d467e805b00aa164c0008079034e10b40458d110e5a1cac83e902f219e06f468f8d1d0c6e0f1c160423f872a070c67e805b00f200040b38169007200a40d3842d032e34446758fab01161cb483e8f208387003c01c804d1a223eac0078039009233640258ceb009a344403c8d0d1c72345a080c0c10c0101560008055020210b40e14101820234620e8c197009600a2080c10100aa34542138000820301540e8825b047e013402480791a2233641298ccf00ae040468b425380f2000421f8d1d0af618b48518259102908fe02a825b000205a4061823f20e6094a12dc055034e00020e8c05503a2344a12cd07d04a7109c2168d151c1e344211fc0790002087c123817f19d5074602e8001034e01e4000816903a2109c061842d1a2a087c1238d111c1e33ac3e3871d02fd07460268d110c9215fc72741a7806610b46884055834e344c01c8055106601e468c83e50afe1cec2bf83e5219641b466341c39a320fc468841bd8b0e074c12f8cce834f00e403a805500f200040d38439083e34746888cfd199e346466283f104b1069e01c807500ee01e467e8ccf1a3233146718d15005a0fdc7458df11a3a1cac81790bd0dc63482096d08d0dad01e6000812d00f1068622b844280f301e46598cfd03c2343207dc04b01f504b6000812d034e01e40d041a783b200c402781a70ac608fc0de80310386012c32581d10a7618043408e1308ae17220e8c0310386012c325900908ae384a0e1c0530061069e03c81d906360c940d082cf047e1252096c00100f204b465f8cb103c632d20d0c1a1195e32c40ed8cb482731b0417c412d825a04e20d0c1a103ce078467441a199fe077467641399a5a079467f412d83da078468440fb8ade091c0df407982be058409c807903b204b40e1840d080e13a426381d906420c9417781a703420b7c0ed825301f612ac04981d081f7139c2748d1301f633ca129cd1701f633da0e8c16702d2259c4b58028834313a4273849b02ce05a466b8d071a06068468041c383b201e40968563013a01b403881d1038633f20e8c1a709d2131c192832105de0c9c16f81d104e2345c6898ccf09562b8c53341d18ac6070e4078448834f076467081db19c603ec66f412d834e04b467f41a79a56336c672816709ce13a40b4840d080e126c69184c71a4a068624184ab138226f40498028825b339403281911a56336c274809d00da01c466884c71a4a12ac2c6812d083e10b46948cc707b61d52096cd2b19b6139c274849b1a46120c1ea8c7480f307640078047008200e4325812d19ca336c6918cff1a560194241809700f24024692859107aa1c5c698412d89d2139c023849b001e010401c831b064a0114165807b03b20c84177812d19ee337c66a8ce919e2120c16f809700f230bc1ea8cf2825b13a4273849b02ca063c0ed8ce119ae340466182b71a0e120c5f58a5715ae04b40598df48273076409c8d2d1a3203ec67c81db1a1104e609c8cfd03c6343209cc1d901f604e40f481df19fd04e667681e319d103ee022803080f3192c2b18e8280c317dc061403780da40a2018c23f1aad00060188d49006e000467d80791982103c6a7806103d234ba030c0370062352403c8cc1080a350c2078d4f00c234ec0008cfb0ac20f4407d907d102a426a07dc0370062352403c8cc1080a350c2078d4f1a9a018469d800119f6158401f83d102ce0e7c719847d19ba010c09282b1176d01e66a680791a86018469d800119f600fc01b83d101f6339c09c8f611a5d04e601b80791a860f443958e151dfa1e8c6aa85850dc6354207dc0fb00f2350c02e80611a76000467d8561007e00dc1e8815b19ba38cc72b8f1480f3018469d800119f600fc01b83d1006235242018d4f03d601e4045800119f600dc0308d3b0ac200fc1e890d680f300c46a480571ec90006000804b09ce018421b400180c234ec01b83d10062352403c8d4f081e100c6608d430066017409c80011c1207640d0808a800300c46a4803700f2353c2078cc10806350c02e83d119ba00040ec8f1503431dec6854001806e0f4403c8d4f006235246a684031a86103c660805d027233740308d3b090600042b487171aaa164432885c280031b1c38b8000827301e46a78037006235246a684031a86) (ReplayFast.packedGroup 6 0x39345c98333195a310a726c28120c1391619182729c73389c0c54e33a0aa0de2713c1431161389681083788b5f16bc32c4e1f85a225ac24f4e078de62ac26e5cd5119912ac655887089b8f026c0938162959f0d4c1aa8ace9a8705140c54ced86f21ed41a385329563350c5998dc71b961b1436486b11562381c14a8ced0136080a676c333175e0de43da9027196233b45db8e0f96a637045b44e079b961b943648e071c1d384e06c80289c1f372c8238d538d620d1c1998baf06f21ed4813875920b637c42ec85fd0bda354a558c333175e0de43da87591562382663a8b9095632ac4703c2971beb026c5a1c1a904012ac65588b429b9733bc0c545b38b661a143664dc79666350c37386e30c060ccc6e382950e922ebc1bc87b70e42372c6fa859b0b7e18c42ef8b5316d237045894df586662ebc1bc87b5204e1b4c3664dcb86662ebc1bc87b5204e372c5a185bf0d99373e5db8b529b8f1b9c371860306660d1c6e38749175e0de43da87b70eb21c846e7859b0b7e18c414b85d91be337446ecc3230a65374666a824e9b9f0ccc5d783790f6a409c41486cc9b8f0d1c1998bdf0e3e1ed48138dc71b961b342df82971685372e33586870daa13d46474dc7854614ca5a1cbdf18822d0c6e0c1c505fe3ca26abd03b05a135566528bb71725350e3128d430315354e36b839d09da413a6a8c32306320c9c09a4d4f86460c641664d4d81ae00a26a4c5390a6e0c8c18c8217059e0b340278119005134fe06e8d3f0305350e07190889a7f09dc191831902b60b3a69ec417083e1052699c27306460c6469946d38cd61a1c3694d3b854e19a2369c6d30daa177c27a8b829a670b34167804f037d27be1a8837893db27b44f7854a9a631b5c663ccc7109934be1b6821101c609ea696c6af04d534ae0a081829a531874311836d02ca413c692c3472086416c153854a9a47056c0c14d2184c20b940ba4495867a13e424a8c7499c31afc67047418e821ee21cfc441078a0f0c66784eb073e0dbc37486630d85347605887590c91346e30a8e4b01c6062a68ac5990d85344e1358d1189d6166433184bd0d85342e10b827a9a130db435f86b9026b416c09a83289a0f0d541a88ae4975f0d4c5d74d03a0aa0dea5d7c351175d34061b6909099ff0a9c1944cfb825e05d267ccbe1019a2c2267bc5350a621b0a40acb1505a51db6194905b042a152a0d1c8150eda068a679c6030dd10876056821c99e3180c677c36f0dd133b659d8b1309ea177c36b4ce984d6339e311854a96672ccc60c4ce18d72152a66ec4ff1e012cce60d8cdd19c22e8c2ec8bf506662ccc38f4ce18de6306c60b8ce11296253c2f685fd073a1f0266ec6f319b9339604d841899bb305c6708bf5066633745d1871f0f6a409c3ac894b129e13e40b88ecd016219ac67286cd0dc6338c1d28cc5073933962df85b3052e09340e083a719c7115c2194cdd97ea305c66e8ce1976e2d7a66ec33319ba1ed4813833319ba1ed43ac82111992252c4a784f902de3b3436b810b0cd61f04364839d0dc60e9424f8c09090e12147ed86291fbd337e3358bea99bb0de41aa835115b22fb466dc6b1101d336635887c099af0d441ba4cd581621922669c50902f5334622b87a0999f115c21a4cc98c3a175a663c72506f1331610a85d69987118c7804cc1825e32d6284817899670d1c0d4828b0e5a0b4a658c3a3195f048424f4cad86a20de43da875918eb13e471b4c2f92d606fc022841897d70e8c24f4bb78fea13e482e8e3696671ed48138b2189f21b5a58ac32304a12bde085904095c7067411646b38d561acc2a54ad78c1e18442a54ab1813606a410242d982d20b623cec3ed0f391d562828754955f0da46e74a6788ee386a2d4c3470b5128861fc8dd8943f019c703420f8326083a38ac1930e291ca60c9872888370e3c20d4789871e1e223d3c38f0f4d259e13e89668c930cfc324456189fa1582129c07104a512460348490900b13d440240878b26021a4d5c3ef21f125ae0298dca8ab7014c2ad496786da188c8304533867e13e43ac902702de14cc76649218692048434682ce91ff116422348f589ee38da458c36b01c6060a438c44109d621be2cc84bd079d21868688430909f382c384484785461ce241ac50509e61452407c14305e91fee05080351e911f2e062817a8ef7140c74085ff20e210d4126857100a6183434681c08eab1334826473b86ca09c239cc14306ce0bba396c323062e06a4125471d868e12941664655868e06a425285a88c9313e40b8456188b210d2261c171092b1d7c42686d6873f0e7c22344458bae0e72215c61b0a95109e393817a883b116c21a439f9ec601d4220439d8d5a447a190c36f03050be6275841d088d096e21484ea84a7101431f424785be38320e8c0d50ace06f60308e1e811300fc2b0839e80c313fc554405582ce05a40e8400180aa00046594037806e34fc69e83e71a6500de01b8d3707b634d201bc3d507a63512000c253000200dc1e8806104b600e2030c093006f00042748037007220cc038806f098e018468c8d1319c6345c04484ab1501022669c841f1a2a0f741f98d3e80c300dc01c8001011201c40de403784a60004216803719de01c403680611a7208fe2c7844880c308fc00040378002094c1238061006e07f404e40378002109c01b40618002))) (q (q (ReplayFast.packedGroup 6 0xdb4823905b04d21b6c2f485f91a520b42695c10b024234aa694c2a5054e0c8c82381af031634061b6904f0a963534311827a84d3140c198834906da411c82d86e10d1a3404194821704d234a4165810b1a5705bc0b684f701722e0a694d047035e062c1d7cd2b0642413c1d74d0186921b848238323054a0b0c664818b0e1b0d241b6905b209e3b543118cef04f616446a68095040100c6699877b0e1208441a380311a023bbc694870c9a030db43848d0d0316410c6808d489a5317fc3964d01868e0db482d8f530d1a04842808f2505a2413c6a681b71a523402018c36d0e120d1c13e8eef208e410c6a4868d0242140479282d100621b826a4c37b0f6a1d641988211068e324474085ff09ee0b0c0b880b104a12b8e05881708ef734cc3bd8ae296a72da447a8c3895c71c245d7833106f21ed43ac878d16a6140c5714b53975e0cc41bc87b50eb21ecc3848b9311ea38dc1048c9109be3522571c34916a602e447a816d179e042c34686e105a217645714d499a921d426cac68d17d5352614d89208ef734cc3bd4605841a1814132477b83161c243bd81a91a9116a60d4836f1e4a16a416882a51a7d35261a3836f02ca416c28185ff209e35241948251054a02fc0608029196634aa6a4c36f06460b2c08c811d1a7f32cc691477b86622ebc1bc87b50eb21c241988e810d1a1dec058817109ee32423bdc2970ef50b960be8f2905ca3a72699c22b0dda32a2656c11d05952b0627b817092172e24560422b921638e41154b89976e2c1a485cd33171236541158333121632b469f490b86661b44485890916d20db43e0835109f21c2435386c50d5a0de43da8759204e05bc36b810b0bb20b440d88dcb073934ce1158b891b2a0a6436887090c4a1f043628d33031534fe5db8c409a670db469f8d331a9209ca558c4511561395e09382ee9aa718646a94e0f89ca10da704c739031537461148dcf833a0b426cacd1b0455355e3da83789aa7038c7254ab181060d4417f8ab11b2a0314697c15f0642062a690c145116133b605884c29713062c1158b438c4a34ba59fcdcf17bd2c4e8138759068e13e429990410c923b3436b8323021602c43358b4295ef08541944acfa03e1e4c690875095630bfc04183730e831d04079473786663892369c141075d1116036809c85db32cc223422b85da1cdc11582a3155e0ccc4238acf06f21ed43ac8b891b9e3822115c18b175e0bb439b82950da20ac4558833306de0de422287b50f6e03143ac878d204e1c840c1815f02b62cfc7048e570da611446e782d1033a08ac70786491626039c1018d750b36097c31a4445975e0bb419983790f6a1d6439b8e091b9e2bdc1998baf05da0de43da90270e6e1d6472b882905a206740cb87b70e7e1b441588ab1167e382422880f1016203cc041807b0e421e3414a822b12162c4c67684f903620b3c36b83190bb2111430186350b36080a222c44519dd08ae2ef8209045533b61528323032e0dbc4858b13035e32cc6958e908e6f1cdc42382a3159e33b25a1c5d91aad1cde0c582ed06de2d0c062818302b62ebc1a3833306f21ed43ac902710521cdc19182ce96870bb46a98603175e1b441588ab1066637445ef8bc708a20de43db873f0e4203cc31a807b0106166c5a18b169ba30bb46a98603175e0ccc6e8810b1c6641026e8cbaf06660de43d987b50f261d648138265040e1cda6a9c6d119de1c2436486c51eda33bc368870906de059414b8d528e6f0d1c199882905a206a414b87371ba13db60d482011ecb058416842ed8c2a0bb27b0c34706520b2c0da82129e0706dc34282d097131ecc3da901f0eb22e22176c2ed1c27211c0c542ed85da384a5c4cf0319a631d45c44f0398ea2b02709c6f31cad32ce06f8e12967f31d45be4ab3825e1424474c373204205e2130c7990f26071417f826090e306a40fe45279566334c59f42ed831633bc3798be1175e0ccc1bc87b5204e1a7427c86d705da310a188ce4b01be21c2176c33306f23c0c105820d0622064c2ec87b5204e1d643d98799043e189c19984f91d9a05bc324866b0aae042c05b8cb30bc23bbc40f82ed0a4e0bac03280f711d21c2a781c33306f20d1c3da87b30d9e14cc599c29b0ea1100e5588b331e06100a66cccd90e113d5e1ad817a8807100c5ba8bb718d1036e07080da9ea7059c15290429e930b2c790c66b02163c5627c833f1d0605ba201c18b108e100a6fac43f087a1042201c98f1326100c3128f34880730a46fa86e30e123c845de8b2b052e07147948f371e620b8c746814502fa057c6308e0d1aea12a407581ed1e5a3cbc2018f329beb30a46778f150e121b246fa8c69177a2cac14b81c51e6618b48494f3582ca0dbc82182a5042233bc38486c51e4a09ec6a6c0dd1a993c960da811d05a13c862df8df49e2b30a467787090d9237d45de8b2b052e071479a4cd3819a0d6c6694f0395623c063798c6a9d0741747664e078f1e1d6a558ce0716662ac4741818b0de63c0437983470c2a3c0c6774f0f818a0c82781cbaf06660de43da845f088216641e186c3054e14ca780cbaf06660de43da875918ea2e4a777cb4505fe310a130c52706220982745c2510c9e0922741c6f3108e2b3c72b82a319db0ccc6764e778a661d8a72bcbe11726393e27c901a9c9b1a441674e079562381c71c861706da) (ReplayFast.packedGroup 6 0x4182496cf031a49230621f84ca90530a8c17746d995d20ca2261c33f09f2130a1bec1c51ae90b6642686d88063372c01882d91c2630a216dc15f03f50b661be82db035207ec0d48f35068e058416c82ca85b700c40c58dcb00622ef41be82da880732cc0c142db9e6a372c59581c51e520cfc63583570d9e0ac441484031d1a0b6c17187511e6e081c460440382be35d4041840318a123066e58b2b1e52263c4c983470d921b147998f2503da3f2c6ba472d9ac2370c0768e28885735846ad80e91b0d091e34882cc80630df401881a903f6091c0fe42d989f20cfc191872d20a2176467642479a4606a41a380910136058416582d103360c8c152872d0d96159482886470b8214fc7484031848e0a8c1778031125a24a41518347028e056c09e82cb036a00a40b48f608063091c1be8f35030a0a8c177815f05e20d1c0a3815b029604f416582cf0dc600c416c8f291ef6097c68642d9836e0b642158cfd1c1a3eac06688c0885707846b0825f1b190b6616c80e4806339dc018424786fa3cd4123842b205120a627c833f068e1d5c42090410c9220a436b810b01620b3c2ec8323049d10ae0c2842b15ca1bdc6214cf98b221ba2572c6f719f22d140e28d751e5238340f681e700e63ccc7628e8d036e0b8c79b85910df6170a215c185068e10ac5928ae5019a40d481b8e0d1ac20784711503795d23d8c127503589f20cfc1ad80cd0bb21b5c420884b203e40540ba90411fcb049c7f2442b830a1bdc67c8b45038a35d470680831ec632046ee80ed2125091e1be818502be10ac0368246a0531bdc5f05021878606826fcc6e3099510ae0af837d030a10ac123c6f719f2388c6fc8247188510ae79a837d030a0394008809d068e3a4c7b18249036e093c2ec80c502c201ec37b902101ca05a4012802300423d8415390290dd2188421550298dc64096220900b1a29408622580f309f21cf48139056a0170f0c2204d2383520d1c02180411a453fd6036809d002203922d4c47b09d50df61c385a881df19241be80ee9e0312143fd45a98b523c0414b4fe58216058a780cdcb1e013f2e0b2815f030632cc152832899e70a8c58b45a9851216a40c5482b8b7e08022d4c2891b9631ac1458c6903523cd4158840318a22c4c228873d105616a403d82010b361b2467986348b53263c4c981a901e6031419085a902be1b2c1004b13867e2c4a7b6c161040134366868f6d1c453eae1a383291ec204741094f6d86523d4e0398ae89e6b372c7778c6c84ef186413b4eef8dee32a2748c0bf005138ce6f18d8901ce38aa2d3c3d10b4d372e1b8802a82a7054c1774b4786da2d1a6dfc4850da92da6140821106d62da26a4c6b51a6705541794d23a0a20c8c1654d1386d21b046744d0f89fe40b2683c3330da9340636086e899d318543744b958f660dea5b4c61921292c563438e1e8ef71a1c386c12105a112761a38b15059508ae03d8162805700ac375822a845b0cbc4f7422b8e1a00ac1b6822b05461ac41798143031508ae1158c4506a21c3401583310ef6355c5ca80b913f227d43ac878d1a5623d471b8c9309da1a1c24f849d05a215d4238819d045a08a42ec820719920e74674477b845631141a8877a85870db47a98b690d0a3c0c79282c28ef71c341088331045627e44fa802b06f21ed43ac877b1e061f041ce85ed19912da61b681651e6a2d1e311861d1a491c36015870d05462d1a5a9ce3302dd2d1e1b48b178d620bc24b7c6811d011c3638686eb00551c365d7802b04562f8c386896e95631a140d882d092df2e5410480b906620de480d87b509ee1d643c68c931a5608a43438dce8e1b08ac6228baf04560cc43798379194e1ed43db87590e421dec38680b102e213dc649868705a22fac24f81a9190610845588b468ef7042c090816f09ee324a386c18b1e06329c4fc89f50e1a17642f6839d19de180c318859b0c42152c33b86cc8e1b3c0c1a389f913ea40f41918215059e0e7433b8cef0c42152a2bcc2190bad0e7e22b839e8a4f186c2eb43af8786104a172d01f019a0a7e56784e102f500ae709802a84d3142481240318a4e2c5a015cd330ef600c4384802b069209a4490904706620db482d8329040e0a7c3da837906a2341c4b78b6916a602e43ad878f045206741658119023a0b0e6a68d22853f0cc43ac878d1a560b2c0ce8b93017208a2134c2a5064a066c1988eef0a0609a436d85e90bf20a7c68383790c4a1ed48278d130eb2112469580db054306bc168429f854a0a9c19283230336413c2a5862319de34042c88095205509a628182a5054e0c94191819b06921b84664868d0f82413c2758ed50d7a11ea015c37b0f6a1d643d9870906920db4823905b0662140c69582691a1e062c015829f12420ca41658b53040e085c0d78351075e0b943a8429fa09e0d241b6905b06460a9c694829f0bd241d214fc2a506460d243708cc905861c32015d04f1a1e0dec3da8759066234ac3d9834906da416c6a4892106520b3c1658b53040e0864335868b12d606fc1a88ed51b7e3dbc015804b008a1d442bc8623071615646ef8d81032a0a7c1508f7b0166001c2e685f09a930d241b68323054e34a4139861d0a963b542fc86e09a530db4311827284d31c241bd87b50eb20cc46958349053209a469486db059d34a61bd87b50eb20cc469585030692)) (q (ReplayFast.packedGroup 6 0x133462e43098a0e0d541844e4d859e197c72650c182fa32cc15287969c9b08bc72650bd8f62146285ac2a5196542ce197833314791d063a0837a896b141425a4e319c62365c0738de4a1634404660506f8036003c0924b21867e1d648138649164202c48374147828e0bd2046d08d011a152a614cc29164a2c7c17d8b2a8043008400d80e49c3b413c70e44e788ae10bc21984e721b942b61808c6a811b023401280e4a15707f40fd809b0b810ade15c82b71ccd42a60d7809503f5429e33282ae833f067c5954e83827a3a0a852c6871e192a2627f8cce8ab70f2c26541bb951206ec2ad8aee848b091414a50a388ea13aa19ac209066a1d1284dc56f03f93dee3b18f7b0e8942661a58328a08310f421a4dd19ba2410284ac23b0401424e6bb873ca12306b40fe508d80460074072508986d241a430d86e8a0fb17ac2fd8ce0a0eb1b8c6628ce0a0e71abc86347db8fb61a8a676c36319d941be2ec824ca0db051c17950698a96338431086e8a0cb180c131505d8d82431a82bc66708ee0aba826c759204e37ea79acc6b1e6a310a822c2ab05e1410e13e836520c140f623c8668a0770f0c20b50359b964174402502986f241546e54fcb8356025410247bb9aee1eea7d5c19703f93dee14d82f09ec306ac060824c9e6b0bec60c4491871a124278cc1f90d993c3e04d81629ddf050c7874e91a10e05f41594d0182860c8241fc3691a0117ce28185f308390ace020804902c508a615982288e771cec13a8323107d124603490b109213916419806082ef05dc09382f520ca1b8c7224d77867e35da741c2a920c909be2398471055d02b613780ac9cef0434088871a9ca7092c025c04b0ad20702723c1790216049c1154267864a0182131c267061a098a714c5d90865384e0a590c69c1b38340c545778d921b141ce83a90aed38365a1834c9c0f0ea45774dfb88de13fc820904b1d9937862e887289ba30af47664dcf9686062a6e5c33709ee04540b742bf89f2045415f4dc98f6a1e7a424c33f09f21d64813884899830d6466048498c92212436b4d7d857a394a029c0531bf535de3ac902720820aec7664d558aca1a4a6a4c3331a5735f41b94c299a562fb41808c289a570bf417f8bf485b302c427c833f05b21922691c24f049603047234b0b872e0e4c24c402b961600ac685c8b10315339e167804f059932b66ee82df1b912f8e012801701852ef62818ccf219a41c25c4c1af19592cfe1a4868d0a021b82599c16113252bbe27f8436932706fc02282ca921714fc2ca8d0b005122c607188b10c4a1f0441ec4470892115c250479f86a20dca29dc5430a761b0a3c8c3a3211d06e60dc82d08f1f3de476b82271bbd1e163cf82e8837f0b2c11781be8ecf187c67345d58baa421a396c46f09fe0e8c24c468186b22cca2eac04900960b42056c0ad0ba910ae215872d01ce03ac6f04311862233ba2b9c7591c6d0e7e23b84ea86270cbc1bc42e586ce3522117c2cb0ae60b3a0a9c36702a500c63b38312805700c41a4802b107a242c4c9833b0172082417286810536140c37085d9045e1e443c790151c6e137c1cf83530f09264e41e8e0c9217384c41ec6f10061209e28186e08f17381c11742a1823a0a82018cdcb0061073622d8b38839707340e585f085cb0cec3ab878b02da0b94114468186760b34167819d021635540b642e58216373a018c02b00620b946368bbd16ea1b3c19e8c75017208243ab875b0f1e08a40ce82d1023a04641cf82cd062a263c4c98d228c571ac4179439f85360a8c3a8835718510b9601886fb0d020d04015818512160d6c41e833b04120e7c31582a305ca209c622483d80621bdc5c94827904e2e22340cb3f17c518ae05c833b00621d5c3c58d2b1ba10e7e05c833b00620b34167819d1aaa34aa015cb0b1aee38a470680b906761a340158bbd18d2316410484f711ea1d5c3ad87930f1e20f41cf8aef019a0d6c41d862b04c90e7e015833b01722ef43468c5911ea1d6c3c7883d0a06176427b898f13261a040b28e77107611446288cf3108e0e7a73bc36f02ca031419087ef020938a63768d769c2700ac5de4e0d806200ac5ba4d77961635da6e1cf63001e421a6c6c61508b633bc25084409afb40fc7664d778cd600c40158c6d1ab62dd2699c2a31a65358e27f842e96171bc45854d6185463c623a3c747022d2b3e1518aae904f0cf4367835b019a082405c8c750eae1d6c567878f104e3102292c5250115356e7418c749aab381c1144b0b80621bec37b8d551ddd07a60f48f3285b31d7c16c490b92162c2a077c0b901dd34fe10e83289a4b35dc6b181e91af933e62c78cf899e7186c6794d239a7e062a560c33115811e1e6918ee10f0e362a691cd2303ca07ac7624cfd8786131a4b7c14720c900c667e8031005625bc6354d239aca077c6ba4d0d9e52097c7bd4cfd8de200c2679c6211da900c6018836319930dbc0c54ae5867e4102354c4750d5219dc69d492d8bce4452394c7290e251ab60af84ca8587189413d403180622b946e58cfd00620a04108870919e630a41618aef06b233243b187c10d5a24b2664c84f0c4a318413d85090f9524b679a84f9067e372c67e8993006208441a38759204e14cc82086d7064a042c2ec8cc912590b0e67e8dcb00620a04384898f13260a041614cfd806233b613f8ae58c4a) (q (ReplayFast.packedGroup 6 0x409c898872515ca3b34085866b093e26a42438fd511ba26d24bfc39312c31d64813864920b202c471449438c2a1102243c759204e2b942438ecc924713f42908ef491bb40d44a189af072634dc7d9890111ba14144d681451e0d240637b818a91bb06144bf88730e3e3a1c491890120a63c5c46e82ff12c143a623e84f1226243a440085170a0e3c1c0a288b49deb0e4c77a8431226b1764899c0b109853c5624084831e290b661c9839709fe12646b184310cd6176416c5131a04e1d641c98ecd15ca19ac0858485093e26a2897c39507260fd41f18fcca25b121c1d04fa79f4e12cc752408581ce0212895c68d1e19449e19e85df09e21b5a88cc27f22314496362856b0db641da7accb45194a167c6404deb8b321ff238bc02b14490dd619f837520b10b1e25482c70e2d37a60f08f5884bb163c12e4491832212422d1c54f0c52168a6f3cde707ae0f846f44de79bce0fb46f5511f88a6033488f512386aa141c3885121867a177c096511f8a0e13c4213511d8a0e04b288cc3431091445e3da87b90eb2409c3d891158c123b32028c051008e058a575caeb1e25444611e896a9dd73bdc77584811de1442e2668834a2131d645724d9b9b2212046cd4d939b220f546c94da79b4e0ae46c84d6b9ad20f546b5463f803218fa883c4ff0931441683d8512a20713ec8164815868e06a440a50fd95ca44040bc4f0d85463c323e4c3330bbe1f2418950fb8c42387287cd0bd0f7143de3108440a1eb17a42eb50f38bf21a24370503d866e05ba6cac1211b2931fe1988c7e99f70d6467d461f855a40f22bcc61f0af143c619380010bb20c6c12740d380be034a096c4f10259432e19890caa1df36841f48db6a1d70cf436a4e91867605c258ac121162931fe19d8e9098f743ac63f84cd18f543ae26884d3191943a686789ad099a26a2867c4d109a62702865c83102e11e1e08c87869b33159c6cc50c5819a432a860c7590c9202c41a38dd99bb2093a7abc0cd1ead42d640085168033006400780c285a70b4c28b50a997aa13345ee507598be1334633504586aa0c4a10dc21b0bad24b62a58215125934966d08d251b6d405e19d816e9ecb13cc6174f0586921b82768c3310f030de43c087b49ae3065c6b84e91867e2dea720c3f11fa9374e279883a9b3301348664d159a2a3f6c1ec8fea9ae306641254d6d9a2a3684692c3d71b5934561f283f11f9d344e2ec80008f0f11dc3c34d1186a60c4a672c4f109de317a617c3310e1d2f1657f84cd16052aae1a48ed50dc1234e281842e8b530a9415385a8908f065c0fd48298c2a392a40ec36905dd03f62b780fc8f0f0a94720476d8662171e1aa837881331bec28580990315117e34782cc8023004400780e48133116c30a84470c2a1bcc04c845f0882185406f8cef02ca13fc2e3445f88be026238ec3470ed9117e30a900719de0dbc379817d02421c7404b90c11052152422f471d82420872331d01706f119567f38ff707ca36ca2e3c5c71a21175657990cf156d16be1b486b92089026622d86150132392a273c071008a0272169caab02f108c6283823102f1026637d850b0132062a162c2a3178907ae5b38e8714c5026630a80990881079616282d303ca077c0f58d2485a70b140f681e31a4907966b381e51d8d0b1616282d303b6079c69242d39e8207746cc42c59de63b440f08d70843b05f40b1414d823a0464659409982ca16bc329864f0de60b4c14580991d2210cc73f8201103a3d9204cc28b013210041d3828b0c2a402c67780df01b2038c1b78165200e053422f853b0a9208746598cff04020b140be8d6c829b0dbc1008197029a20a204cc433210e026478242d38c2a33bc2cc80e306de059432790070df60a441a3905b05a6139c2198e7f04a20c8c10a87fd0599139e0b2834720b6030485a90dc85a705941b7834720b61854677864f200e1bcc80584e7074a0e9c83a8cb308be3454152865f04660b4a273c165068e416c21984e7018242d22d7c6fb0b5e01f22e3c6151a260da41e786bf0dd116be30a84410dda1bcc67785990b5e0f0c35b85d51ba617dc33186910caa171a331c1b70aca1c722eac615088233bc2d786b70786166406c90070baa42a406186630cb23eac2f246638c8e16c486684328bab18542208cef0b5e059487084ed01c61adc2cc90070df6175432c87bd0bca065c7b2878711a2216c469901b11b1175630a844119de16bc1e185990de6191c2e391130aca175421945bd866205c22d7c615088233bc2cc836f02ca01d480386f3079e16bc33183470bee416c2de907501821b0c68a8cb3054e197c11c82d382320b4a331c615088201d46778599079e16bc0b286f3108e1b0c331865f218a191c12d8ce50b321b0c32f8075185e0f3a873d0e71e523ccc0f68d74a1cf439c6c581e31b01439e0f281e11eed30be20c8c2f1ec943162ea85bc8bdf431463245af8bde16ba2dec659086616f488950e5879e14f423d50e38232047406d50df828a131a656ccad1bbd436e03988289a0f13c46834d158dd233fc68a50d9a07e0dea78ecf1d1521435e29e85310d21091e0cb819b048d331e1998cc71a0d43560d481fa848f152429c8246a1a331742698c52a19f0bfc57350cb86b63c9a812cf3105be3a922c3c5872185117e22f9024a1931c941bd4b9586aa05ec80f8b94a18b) (ReplayFast.packedGroup 6 0x17347a580690c15162621180170bb21624827463982be05aa2e2c1611cd916260b58395072634e40fc80008a3b0e547a783950a3a3c2400b816b1f723e340fc8feb02be058475a8e6f019240c4682451f86d21cea28ec395002e05ac0f98f8c802f005c00f83d1013a05aa230cf9707a63e121d9c3b31faa0f5c7fb43b387ba0f4c7ed416b88c20e4c1ca816b076619441c9839502d60ecc29b853f07a2170428f82c10d9214722aad0bd1095147628e816b072a0e4c2c48ff11fde3d3c32e8de905c2162c2aa458987b23f8c7f08f4b0b1219746f482e10aab1f6c3be451f8a3a05ac1ca83931f720f647d9451d87260e540b583b30a3a0f4429f85370a3e170436482c10aaa221a28fc393072a05ac2308651076734541f183f907de3f420b5c46102d619441d98395072621ec1ea83e11b451186432851e87670e541c98d2482d70f4429f839507260ecc0b58d6d058236da0b5c395076614fc1e8816b07aa0fb41608dae8767147423084a3110e0f4429f8537072a0e4c6b68db70b820ecc36488731b7a0b846bd43b38a6e14fc1e88393072a35b46db85c10d9214dc29f83d107260e546b68db70b8a365c0ec8dbb08c236b41da83b31b7a197435188391dba023c6bd44619102118431c904f0a060b244f5463991020e4c1ca8d6d1b6e14dc29f83d10b820e5431c48818a3a2204443c8bf099d220629b853f07a20e540b583d507da36bc2e08639872e1b2426244cfa19e276c26789c68aab0e541cb84c482d70e4c6c183d10a7e0e4c6d083951b3a0f846d1886502d635e46b583931b220f4429b853f1b420e546ce83e11b4617140ec85c10d920b046d48da7110114761c9863910ca15541ea83e3196e147243dcd9d07da36ba2aac63910ca0e542aa8cb90a39155631c886507260e542aa851c8c73118428f851d872e147228fc3950726147c6d08dad07a636ca28fc395072621ec1ca83931faa0f647f34461872a0e4c2aa8cbc85a7141c1ac82d285930b242308037872a0e4c28f8521006d147628e84ea88c30e4c1ca84610c72222444382c911220f9c43283f31fa207e47c0489190ca0e541c98fcd07da3fa40fc8f8a910f0b24432839307b60f541f08fd703f23e0a432c865072a0e4c443488991120b2444883e907a60fac31c83951b5a3fac0fc8f8c9123222431c846105920e547f383d907ae36cc7fb81f91f2d22261c984611faa0e541c98fcf0c720b241ee83df072636847ed81f91f0922061708aea8c730b241e8801f002e027423082c9072a0e4c31c8881110f221c6ce83db1b3d221e1f383d51b5522066d9839511020f4c6d648818726368231cc46105920e541c9863912fe2004432851910f70fac1ef8fce90cb0fbc8974639859223ac041888688c311844328639138d146e284851a90e70e541c98d931b2d2196225846110ca20043ac86490162409c82c85d915ca0e4c577887b18ea2414404872510061c8439f88730de6274a439c87b20b21764766866b0216112c16489cd10e6238c40a89470576274c37b837b130d21ce2cf80830c6a03cc30180c51e8d2196164851909a218e44e982d91381201e0c981950e89118622582c910e6134c28c8801204e1d644018721206a116c23088072232219463a91271111219637b8912900f201c8138ecd0cd61d64572810b072a007c012818501ca0b4422486031102219437b889090cb0b2463a886491031bdc499486590ca1bdc4ff48658c6a167c243889f0352226a403c86512a224640c288a9090f0d6c88f44618592116c225887309a6146440090271d9a1d6457288090e4a118481a818b1162121c48c871f127d121e0c588b1072619ac0858487059e0d1c14a8f84890f1b4418e818b07261c247a58fb3090e10f43718d2f1fc6201c6d0448787263d1c374817d0d923acc67a8fda88c340d422584871e2a200428c888085930b2431c8461138e21ce81a888088c31184439463987260e5c8478f21117d0b661ca83971a810b2631c82c910e613e446485190a2e3c5428385051176115c16c48bb872a0e5c45d90df13812326439839310021d64813864920b202c42ec8ce28c7321cc22b8638917f13fc58548b5872a0e4c2df809b082918e631c82c911ba21cc1ca8393072e3f3445a8fd508221b247ec84a9101a276a45ac2c9072618e443984f9117e22d428b48bf872a0e5c28385051192350445f48c9872a110c0718395072610442df85b91e223e0a31cc2c911ba13e44f989430c7219243ac88010a2e141c282839511922794221817d1e0d18e61ca82c90726250c19f84f9016210cc22085d90c0618e471089fe9287115c43948dd8a420e4c69a851e88c3118446e42c9859221ca491c09b0b85237627e8ef48593112c1648ef509fa220481a82d9138d2206443802b129d147e28f904e8593112c1c98881059222d64b088009103112c1c98395082622040af8f06910314142258395088218544ef845311010b262258393072a104427c8515116a23742dc82d912460b244ef4923899a2734164c4530591237645a844b11ba0b644e948dda216279245ac44b07260e5420884130a7e14dc1cb84c50d5e026c2e18615201521ce1ca8923135e21cc45a844b08a6250c4d848b5924626bc27c839511ba146428b90e90a0e14144d488b5135a05142a648dd92460e4c40088090eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdbc82d45bb908e16ec0af881d111a057c4ba89b9126632b24e9c36d03323fea2ddcfab0d961b242dd8847032e05840af82d105ea21ec49c86eb11f2151429c81970c0225c47d48ee305723de2440d0251ee9161e15b81971d8a39e477285871c7d21ee4e9888110f63a72440c2e711023ca24e9cf7f11023ab24e6c33d0bbe113409649c186c62702123c19b032e0b2c0908246938f066c0cb8f490599233e0cb88ce93830e140cc801d03360ca44dc803892e325dc2ef89709373005401180c2935328144d48952936b1b2417849b19dae26be0f08ec4935b3b5c6c081dd1e5126a633989ce92bf257c227896c9347005400e8023018600e24cbc19903360d0c6b88d130651261e2ff834b1ae10d861b0834520b525fe88487b492f72c846e449738f6a1de63ac90270ef1246e1a8835312350b960cd82e492c310e4265495b8b763eaa415c09b1055254617e830112b9253e0a59138928f14240cd8cc102f2395c49c49438cfe40b240ec19b103924fe36485c2926702e4487492d812a248e0d581fa9233185c37449138d1a390a482c4e9098923ce0158a8291d73594471c1ed1dad23762a585970b1e1042467c1fd03d22342464c6cf09ea1ea245fc3551c4a3d5a45dce631c7612ac72f4219843243d245ac4d1089e1462454c74301e5053e23b814f0991227e35e86b70a95226e2838f568f1702e43c58e8891230ccc69848898216442227bc759204e2b9482586d483ef13dc08a81f6910f188430d854a8ccb1644332854a91030b8c16f8f3690f73ab41708e8c90e709b4221486b812e024c01447dd87ba11543ee90be90cb25ac07e843290730b444b58aee9043340c71b47fb868e1b7429b45978ba6165c2a5408580ae00b404247f98666171a3edc4ef0a291f16420884b203e40540bd877d95ca1fec32447758eae21043bc437589f2432c3ba83748ef3192482c8775816217642b047738cbe1b14361471d8c36111a162c2c50d85005e00b871c8ee3005c496476f802e2aaa0a6c01702991d9e00b90e28ebb005c83e46d3802e1b4a39dc01720d11ace00b90888cbb005c3b34577802e15da32dc01719e50bb600b82ec8c97005c56b4403802e100a06dc01701b518e600b8cb28c57005c6a6460b802e2d1a09ac0170269179e00b8d508bcb005c67045e3802e34221cec0170739173600b85e68b8b005c35945a3802e2ae22c4c0170bc915ce00b8ed48427005c1094559802e1dd22a5c0170a9500a600b8028837b192c869404580e210040de83ce807f011401f4547887610ba29fc581218514de3658d548a3b01741f18778899f0d5419884f30cc50c4630a83108917114c3884461802e093c12580a90eb90ece191831905950e8636485c880ab005c02a8038872b005c2d787668727114c87c42db88a61462164c3630dd109461af827f20c107ce2b9880083d321ac0f981db03d107ce79481df1eed005e1288016811f0d4c1bc401fa20a05c200bc01f03e6023c16480170e110b2600f801705b6062a00bc393002e0b24378845713710e4e00b83b3136a0e541c983a08767007c04781f28743104c29f8537072a0e4c4918410872f13cc1d042db8a060b6a16cd1051b95023e164801705b20e5c37b86eb13d6268c4dc88b511e60ecc266808f13b2256c180837b0f6a1d64807810b0f210ece16482d913d6141419884f30e1e1a6c1a888cf19b625ea1d0c33122450946379825084ef0db413b43898cb60dda128c6ed04a10b6e0b2904e84a30b24504422785b60bba0fbcdcb0ee2122a0f9c9f305921bac4fc41d386821fe20e1c2a306d218aa0e0c75915c506960d482d0834741ec28c418f9002409c402416b824e4032047c08f13b2282426682d913d5023e1c98a0900c71a1c657403f83ee0702012c45d0821007e22c83950886401c00f8025030e189407240379f4e3e3200bc037002e00fc267816b07260e5c0b0908e807f0e541cb8639098d005e0b58393002e147401f83b303f2118201fc01702d600fc0fc851d03b23dd479880630ed640bc789815f2049018e1c9801702d600fc0fc8f8503ee3b7c2c48fa103b2070c0d2821f17c6378a01fc51d002e05ac1c9803f07ae018c0e98efe80c7018c2c483930a3a00fc1eb8fdd072a34e41cb8227031e379a031c51d0726023c01f83d71c6a018c2bf816b002e07640f98eff04a205fc3b58e15078214741c983d7002e05ac0d18fe30966057c7594251872600ec2e241f38a3a0f5c0b580170726074e0f98f84834707641c98f4b0ed640bc031857f0726074c12f86e31fbd00fe1c983951a72162428e801703b205ac7ed8ffd0ab23e7c0f98fc51e3e3d9c01f858d034638443b5902f1c92057c75e41a3872e089c6f6818f884a13aa047c1a3011e10f47ff408f8726068c7ed85891ffa15640b583951a72147400b81d90a7e0e242a385850b9a3e7c0f98fc51e3e3d9c0c7803f00d2413c2128ded044e06943b5876f0ee640bc70a880b10421f14789808f0782178c1d082d72006128c33686c30d8a40020d1c45b003e05ac1c983951a72162428e801703b200942bf83d71fba182c072843d209e3f7c3148f8503e63ecc77f8185052a265c10f81a312e61ce418b8323084a09420d1c54f05f6068c2d1460b8a3a0f5c1c9860b087a3f7a305c2550b120e4c28e83d71fba15fc00b81d90c52) (ReplayFast.packedGroup 6 0xdfe1bf838320b5162e2299120892313c404c858b1042243a149c4f111210886110852f11190886110837f0dea3322110c2930a5e21444d281d9114a0cac1c1834b069221b442f829510c609541bd888d0a5e1ed43ac8dcb10ee21b42a0801d0336065c37a867f1106062c279900f0e723a44085810d022221a405a894317d6270c2488351053a0f3c7768d270441229682d81650dde2c8a149c52f05260e1c43642938a5e0dc414988a5111921464d288510be50a4e436819b10c60bec434888d0e720a4a4d2c52f134a1bd444649a5934a0e1c4de904703160a5c1b5905a937b1c044d289b982aa062a4d2c38306961bb414c4997832e26b20d3c061034e11024bdc0e104e90fee2cf808307f51aae07b805f0e1511fe02f80a108fd173e1548dda800703dc00144b98d560aac17943b588e2425a052c4d109e214143678515108a1ffc40087e70eb2409c25a84b915ca192482c83b501ee00d405285cf08361c4a4bac355185d255e198895189e61a6a188c165062109861ab8260929713fc6614949807a44b24a3c14b20b922961a488a48ccb066c33249438a02250a48cc36d123125161a4912a8bcf140c879431f863e179a01fc569007d25062f68cc4839706440e54939866e3742188c45b06211dc632587708b530c942d4473b86d21cea486c563213509ae1358219113d23a6155866891b7113c2298b3691ab11cc24d438987121452467c629112122960cd8197186122764cb89c090b30cc41aa8507072e0de4074902290ab0cc408a878090a3005401180c30516261a297c6f10a5e0d2c0aa88508a5f005401180c30a5d214e04c802a8a5f214c377852f208e17cc42a88fd0dde263c2818539002a055436f8bbd199e018445880b912fa262c14a84d11bc5215629785f310a61bbc823885520b60d2436f86eb10b2162c44e88b1052922762a08539032e16ec2e1878f119d21561b7885390a214be1c3852e90a31bbc0c5481d89e6406a3e2c951127a0bfc49c4729832e37346ee81db1bbd17c66868e228b1725d417d89528a5f06640cb8345049227021b0c16506c10a3e1ba89f482d705ac49e4017851e13c42a085390a92066c47e898b051614144ca886d08a6121c28b88ad100205943ac902706de2b947668017021619ac49e8d7713850a3e144828f121a217c243889d05cf0e0c0aa42e58a0a0cfc27883790f02331c3879117021619ac26888df093e0e8c46d42dd8ce219bc2974257867e072617f837681470ccc36890270eb237441588027206a270c0b280a3031a065c24f81c91cf6057c0be8d671bfe016c073825710a21ca20e4c1971de2150429c81270392058c77c80450d923bb416e8ef307c238020e4c065031a162c17388550be105ae013847d06ea252c4ab895311aa07243ff8801203e1d640b589490a0a214c0c68859114a0d540bd900d00be04ac3be41c991aa11f417281c90cd61f1468342e58216403c42c8757129e229480f894906aa0da44a341c991aa20743ab901f039205ae172846f0d6a22940b584c8903b235423e8331103a1f16429818d1082407c42c894f114a25241aa850702f6403402f812b0f892356279833112720d4466383790f0219ac3da87b902161d6481387b1103b37ec0e4c1c912911a662688834839320d42688beb128104e602f8f00804f207429c85490d320cc44dc802713aa255c6e587590f6a200488589e702720ddc17d894f12ed009e0138015024a07244a2833111d2229442c893906a21e0447488a510b224e41a8833111aa0ddc88b85051292258e1b789258d5e05143f78903918233ba46ac8e9114a216449c835109e60cc417f88d506f21ee43d88cc7221612144a481450d5e409478c816291d30cc41aa8507116f445c1bc41c9804e005409281c890b3066c39c41c9a06a066c0e488df10b235dc17d87631002258c4a78739137a22dc41a84d1201a371c4d24859a06a072446f83310336270c42c8f230f3e22dc39c896290b340d442c86cf066206340cd81970f661ed43ac9027201e1924683905902220434338866f056a23a439c887712c63a24059835112061d444bd85d104fa072c49241c98602270c0e48d03201d0726180903510b21b3c198818d0336065c088810d139e3bdc15a837b0f661ed43ac90270c924164474873910ee258c74480b306a21d442e881c891d3407c42c818d116e0d5428388e902f61d4403282570142088c6f049cf86020af486c8d069387065c7638d7d1e8907260e281c90e5126e61ba89f5129640d44e1488986620d443cf88891a5504e61aa8351119604e44bb481d940a254c81a89ce86eb1bd41ba8247140a207427c85390a921a4c1988379198e1ed44d48759137123160cb851b89f20cc41bc8889198d0dd637a89eb0df2146c1ba881d86aa061c462451b93c227ec4fc890f138e254c6bb82fb0ec625d40c3881d118a049c28d49f9976e22324f9c3530f91271e1a389c691db23b45db885a93d71bd450241f788d607da123c9eb068e1bd412349eb8a8a14e437c8601002a008c4f548898cd61ed444482d084431ecc3da87510eb2088474849eb818615824f2c1971dae21ec15e815b1cb5277e1998cd70da923a628388e8908f1ce4434415582ca211a09cc3670336055409c49db84be3b924ecc4f10a2926e6572810b220524ce2788cc6908f)) (q (ReplayFast.packedGroup 6 0x15da110c0150cb5069e00a82ec833700543254199802a100a06dc01501b5065e00a8638831b0054315416b802a17920aac015073904d600a85cc818700542e240a5802a4012051c0150b45023600a8588811300542b94029802a1ff2013c0150ab1008e00a854a803b00540144017802a174c87d4015802e028c0cb81e903b2005400e8549026a14bc0118537004e265c76b8f291efa31f4701809d014a3dbc1e88f7500d2163424080890f7e38543d190ed1d3a3dfc0ae86c9093e26a2013c08d062a009c1b880170146065c0f4819b06021f144da8952804704d4297808d004e0dc40518017002a066c0cb8023068e091c0618729031602e439c891711f20bfc4444135804e0dc40cd8135112a055412388c503160d444234155826a225401380170146065c0f481d9002a00742a488630a6e0c044cb8ed71efa31f4701809d0abe223433980a51ede0f447ba86c9058e3dfa09ac08d004e028c00b8015032e008c36f83490696218c061885f06021e3a046c027011a1bd41b889b8811b009c446852f06ea223400b81970332028c0f4854103b214e42e186470496268c31d808d004e0dc482d89d306d205543e28135125242342f8413586d2005c2a080a3032e07a40ec85390b86274c297802709220b9a046c027002e028c0cb81e903b2150429c854903360b2c166810b02421b2c34885c3066214bc37f816b0f02220a013c017031a009c436808d068602c46b889870bb2130c44a4027802e08840c6852f133e271c297818d034e005c0cb8199044e092c18a80271332005c051819703d2076400a801d03361b242dc82f1013a04d2013c549002e028c0cb81e90a5e14dc49e81d90a8214e40134227a26a267a0d3c0170146065c0f481d90a8214e40cc8549011a09241268315068e1fec323893d004f170c01386c90f8a25744f28f7c831b028c00b80150046270447e80c310da02e4394416b802e0d4c1aa89d302aa228209ac7c5132d02960518017032e3b6c79681db1ee1000e242803b0005028e1218241026a005c05185bb0a8214e42a4819b032e063418a8347069605ac05286930e12194431d81fb044e057c0b0818b1a5e33bc36181a7094626a42c38f7c8487028c00b8faa814b090400b80a30b7606341a5834702d60c5409a819b032e07f40fd82271a5e16fc364807b02be031443d895d10d2257c0528976831b005c05185bb1ae21764000905b002e028c2dd8d71069e176412081350146005c2a08539032e07f40fd864702be42ac36482f510f625b4434852f0319090600b8221870222720c6c95d052625da09ac017014616ec4c3818906ea028c0c681351331063605180170a8214e40cb86f5215506063578cee826b005c4ad40a3831a23640c0813511e2066c11080a306a21ce446b4221826a05540c688d903020dd447388f111a20d3404c88ec831b065c00b89c10686066412585d9026a0d844789133011904d609a81818a5e216a09ac899026a23641aa88f106ea239c28384f90666331c1bc82e50f0219ac88b88e50216343c46f413591e2005c0cc8197138202341a180b10496176426140a38666005c0cb837916421ed2046c0170332065c89b89c0804f066c58b4017804e005c14386f90145009e00b8027011a142c051c18b01c606641b682c2811b0234110801704fe245c1b8802714022254229828f1196141c742408d811a009c28580170442028c0aa8383132a21b409a827d11fa162c282884f131504d605181550706005c5a182988147009c2858b22811b0ccc01383710a1608840cd81970316023439c8155069a146c186835110d223e44b8878a811b005c013850b06e2373a013c0170442150429c854903360e1c1469047110600ac1b68e0d0269005e110801706ea062437a8998802f0dfc0c0808d043e08842a285410a7215241c38b2302aa0cac1a3816b002e27b4441892913ea263c4b68baf0e121c7c36784f9053a0bec4488cc70f661ed43a890cb0bb61774335866f0eb202dc572810b021a028a00bc387011a2c8c0aa8221068e05ac195904703020dfc10f8709002e009c279891b031a2254500848b0a0a01844f3418d8f020444086810b06f21ed43d984f30d9e0a4c66382b50cd619c433782bb0ea2432c2e880a2814b1d0484980f2802f0e1c0c08221052e2c8c0468155068e1c240b5836f031a065c42b899f206a260c00b86e90d3a1b1436486af040221444c5809b1c0a25f423480a4802f0e1c0468b2302aa0604110837f052e0d1c121824102d6267c81a898310da13fc4ae891d10ae411c10f818d1512018484b904112fa262c00b84691a5e134405282e11c610dfe1c3828d03363822146c6f504420dd40c489988303023414681810de62662173c895126a23c44658977019a0bfc5ca85070df227d20c0c08d051a08841ba818b02aa0d1c1218241039a009a046c387011a0a5437c818a811b00540118181051e0234173829510da23f44c780c309fa119424a85d908690a3e0b2822106fe267a0c0c08d04420dd414788831252393c484408d8a16005401180c303020234441418184420e1c14a86430c9e2c8c0c081cd10a6009a0c0d04710da392c0c0905b10a60d32046c387052a088404c88ef011a0d340aa408d811a22b2428c1971ed902362a485390a8a1504046837110520a5233fc507117d) (ReplayFast.packedGroup 6 0x21143d687a902161acc3ab87ff10821fa47668609137e259426884bb06a2095c4d381271e1e238227ac52b060e07040058575091a13cc1c8838f19de1bac27a86cf067e14b442287ad0d661d5c3ff88411d9a18244f789648a5b15d42468505131a1894321452b99b6002a27ac57513420cc4312808f126d0c1e00587a3060e12de0058575091a12dc28286eb13421bcc50185f10aea2684198848d09e6156225bc6eb13d10c1e18381c1001615d424684a10a0a2634458864289430cfc367848d09e60e441c787ad0eae1ffc42086490a2e1b5c058844b0fdd0c1e3d1800a83831ee43d881c1060e1bac25044b5887e0c82250c00b06de12344eb910b124a27a2183c1c10f6a409c3ac87b300160dbc24684f307220e3c3678ecd15ca1eb428286f3124a15d424689bf131a277424284f510fd07063da90270eb2002c1b781650f461bac0e08ecd15ca19ac085849f212e2fac1d483ab076a11cc0cb8361033211242508cee83831ee43d887b50eb215d424684f3134227a42de85050d3202c428b87a1136d002e183848d09e60e441c781c1117a1414463800b0f6612dc3d6400b860e123400581c1117a134445988c70d8615d44578331096a22ac3cf82fb0e76229a25ac307118e15d445786b10dd61f0436f88cc83830c1c46381c1060e12d225bc6cf096d070618387b5118e0c1c0e084b78dd623320e0c3070aea22bc2468759201e409c00583311d9a121482688b880170c1c2ba88af06621234279800b117a070446684b70f6a1ee43ac90270f6216f436b851901621764225843509ca231c35786f3101a230c22688b2896f0c1c4638307001622f425ac1c1119a15d44578e0b0dbd002e1838575115e1234279852d00160e44295838d0a0a20d42f287ff10021f9c3ac84b7096a403c1718bfd0ea620dc3514575860e061437b88c68a8b1b8c3c744e388ae165a183c48d09e60c1c31c86cf0ae90c3e187870e860f123428384f307220e3c18385750d9e0cfc27187ab0a8a1d7c42588011d9a145c3048847130a1f94246845310f115d63fe848d0a0e13cc503864b06620d542ba430b8ace0d82183c7fd060e1b3c187830b140e1ff4246850709e6192c2bac7cd0ab3122c44b43078ffa123428384f307220e3c27187ab0ed2212c2ac83070cd63b342ba8cc1140e25e435886830cea091a2bac38f0722123427985070f56212c2ac83070cd63b3427187690ffa27a42ba900d024e41cc50345758ffa0e3c1c8848d09e6141c3d5884b0ab20c1c3358ecd0c96281a2acc48d0a0e13cc1c7839109c61d7c3fe810b0b7640f40908958860f12342798507071e0e4427187690ffa127c428830706620cdc19f85891342256409381d312f233044f4846f218e058c38684c700e202942ba855890a3127c1c78391091a13cc28387ab10961ff442885d920b20e8c70289b708de13444f44851891a13cc283838f0722138c3af817101621514400851708962ce2423c38f07221234279850709c61c942e347fd82e607060e087fb8de2062a3d0c44b0f411fbe2ec8b388fcb1bec4e5438b891a13cc3358089071625523e6c6f3140516ee1c8838f0b7512360e089f10382123437589f68dd30cc455946b986d21ae4374438b87161f943af8dca8f8b11d469d47a3828a41ca246c1c1110a00ac4a687a3116224ac246899106a60dbc0b284f90e3e224481a87b50bb227143ac84ff076a425c2de8473016210dc3dfc3a907560d842e88199107a33ba3d1c48d0382062a246c1c10dee27c21c5c38b0722045424645b989fe16e23c7c3c308ae11023b8c0951d06024400e476f88ae33723b3c6af0ebb240c190473b8d0e32c2394c3cd098d1b7e38f88a28da7278c26689d08d8722f426688b88d67263426689848cc70dbc3608d328cbb1ba430a87088cb72464384464b8dee268227ac4f5117a0b6c4008809204e1c94893871f120e2d0c49346438e3e249a31cc391071e141c42244f58a0e13d2315c36f0fdd13d61c783910d9e13c43d4880113b1122627a84888bcb0e441c785150bca1ffc18587ac8ba3174484b45f186a622c449b45e587220e3c1c4830f1089174623981968b9b10347f545c5808e1f8a0e0c18903821bd44cd45bb95ca13e45d545b9955211bc0b481670b4605241e6854c8b47028c3e6801c8aef1a3474041c1830e1bd4463888f08b213f41aa85770b4613743778a07066622443b685d90f6a070421a45a39eae05ec2af893089130e2c1c888050ce612222cbccdd0bb244cc3d0458987220e3c271876902f1161e1998cc706f212144bf4577a03e1ecc3b6457392e61db22afc0c50c4a23fa2acc5990089030e151822f018638f22a5c67d004515260c681828a8b0e3c1c887a88a831164221453986ca37ba29bc33f025914be2f48022898701d45b74491983232443398ca888d3011c206856700c24332232c30d0446198a230c8f317fd100e2018d9703ba3bc2201c1db03c235ba1cec45908810e562298e848707139421a426b8b221b242e04015802a09aa1bfc01510d50dd600a859686c30054443434f802a227a195c01511b90c5600a846085e300541ca42ed802a37aa173c0150ee10b9600a876e859b005470e414d802a0532163c0150ecd0a3e00a875c851b0054369424b802a1cea123c0150d65090e00a890a8483005432e4227802a))) (q (q (ReplayFast.packedGroup 6 0x1ecc3cc878102160a4c49985570cd6114c2ed82db090a16744dd8c070cde0ad408682bb0afa0baa2cec4f5093d0bae0e582ea8afb16ec303857d0c6912d62ce84b506a2070c5d644b5866624cc149878106f219ac2ec810b096a1ed22cec3330e3e0d4c3da893305261e0433585d9021612d227ad09708e60ed41b787be84ff056c0cc42658bfa1a4209cc13904ca1bec37b8c9b0dee09fc27a80f884ff1bdc07c834304fe06142ce8453193d167627888491002145c2838b0289c31e242f944b98bca17ca1bec50711622bb2132cd0b027304e437d826486cf116c66a8b3884df1d646f8426581f22eec630826515da226c3b1875904de3a245b9426f81f22eec630826515da226c80f87ff0ec6409c3ac8507027217dc19f86491d9a182405881cd18ad099609c80f90de609bc5b984950bb20992179c44f1d0909be2fb826588b631841b788290c2a026432e80df08822fcc2cc83cf206a337462b422785164242061c34702ca0a8c0a183671a022bdc0a680c28273089c0c286f7193603e409c8b0284773d5c119d1011d11089e6328c6318c203e42708aed044e03e45dd8bb716e6318422982331652336c61381c51e5e115c62780830b3e0df4799815f0d9221ea119c36f0466050c3588d0109720bcc06f80d904ca0aa47e5801c84673184613892d0466315c81a8bf321aa16740af8880846705941da85d104ca34bc1014227852e318c63080f909c22bb41b78bb716e6059411380c506423404697815b0a4a2fcc81a8c57212e0ed41378265040208cc11d83288a4b06a410086cb05a1089e14b81d918c603e42708aed176e2dcc0b284530a4a14642ce8bf3206a315c84b83b504ca089c35882470d061b32113cbf3206a315c2ba80b3016e05941b78bbb184e09bc1ab86430e7a1e54079822700f64252132c6c90b6a08de1b08cee844f05941b7832915ee081c11b823304ca089c6784643853a0d5c19f86cf0eb2409c6bb874515ca3b3449c8207041a043433786710652072c11d8ec68b3b06a43bd8c5709a620ac62741c38286070a292c0f90aea02cc05b8c63176e2dcc5dd89891002200c3ac90270e7e1c845728ecd20b203cc085866b0bb2176c00384b517e6190c08682dd0a4a181c2ce86348d47141c393889a8d43190c16e4675874a10ba12bc2572199002e00586aa88ff002c23f42dd80160b72325c00b0ef9149600585248c87002c73b41cb8016072a31cc00b0e250036005800c8c1b002c38d45f580161c2a2f9c00b0fad17c6005880a8bcb002c38c44938016124a2ddc00b0d4116261aa83531599161e2b087e3123d157e2b0855f123d15d680886488abf00443f14559888e11cc06d452d86a22eb2295c801101235dc864451f8d2a3e9227acb8d176e327a162ccff05890e3e225859686270d54283838f062513865dd848718c5133e199867e8977216426744b78a0e32841ca8b8e82ef147c06281768943141c243858b16a104e664f848717b503e607c8a17030e04e2232c7b507231d642de838b816201fe2818e810bfe13ac3308e0f086a01fc2b8860d04af004c23d413982722a6c54c80f9142e119454a88b1148e0e2c53a8257146e0e4438f87b50eb2192405884dd06a622442ec8ed1021624cc33587b3066213840b284a1096a296481a82b515161d441da820706c2175c0aa8cee896b1d6432480b1068e205414b8dd889433c0c52c90351c0e2a2a12bc38b14ea0d4c1988465152a138426e87c904120c4c54b89331da21ecc04c82570ea111962328a9501f2061c50b448d86a61c42232c13908c912262fa81651d02140c2f9845b11a637cc2b8807f0182066c17390cd078a1102232ca9b067e0e4454b8489146e13cc07c8a171686291c1c58a750e3e0d4c2329117198e3b442268a8b0cd6042c5f58a8089132a6c07c8a1707222a5c893884d0e4a22c4523871f071629d2232c353067e13cc3884257856a296207cc13901f2141c54a8a9b04ae15cc53a43938f6a1fe212bc0f90a0e095a07cca9b01f22a540c48a7506aa0e4c52387370abe05ea1c9c9730e3d03e607c8a9b0726291c108836d071629d41aa873702f60314161439386b603e410f887d071629d439b871f201a05ec3da805f019e0c3a1c8c6f315310c3e3ac830e81f303e409cc6eb153103e651b8a9b09f20e2c53a83550f922a5c07c85070df22a5207cc00b09f20d543e48a970d9e0cec43e86f9152a0c4c66388910e1e3b443d987b508ca407c3ac874502f605e432480f9056a04e21c7c7b3203e1f2c414438b8dee2a62187c00b067e13e4572817101ee00d439a425783122a520e0c7050315002e12b81c1001615d424684f313360c3c1c789d1028a3484269888f126226cc1a9901b0786161c48884cb140e1e3c74086bd0c360e2a1c7c30f00160e360b28060861f0704246825713c61414369888f061e27f437684a1140d0c3e0e0857513360cc4005848d09e6122c1a988b11261095e0e08575091a266c187825713c50c3e0e0830f13fa15d44cd833100161234458893106a60de41c9888e861f07040058165091a1bb404c8a0712aa122403089d084af141412b4307896a33ba12bc331091a13cc1c8838f061e21120e0c00b12c612dc27a869d0a560c1c0e08575091a0cfc12b8505131a27bc4b44257867e1b3c2ba848d09e60e441c6838f0b76) (ReplayFast.packedGroup 6 0x93c0d481ab035a084c3308e1a85db080c17681fa8c13080c0fd856914c909261a1824d049217f419181b50c120d8416446ab9ca6093a0f0cd891eea078479844039eea3e7c0f18f3083bb077420186ab0e36076c6bc84811afd1c6e6b984811ad1100e0f381e11da63b3c2408ec883bb3bac38d840303ba366a38dcf451e7e120479c471989d21982389c4570bda3372385c06d04051b960c281a68da7198440646cb8ec6407c3ac90270ffe4452361c6f7034d03fe0b380fe8d57100c6bd4697870e069a2b7c24f0ade092233ad0570651198623a905715ee008a113c5b1044d18561fc83ed1b3d183e0a28548893b1404489415789ca10ba0a8c15702a202ba173c2e703360f2c11242cb86a20d4c52042658b32164420b41a78a161a5c0d341b58dc6183a0d3c50b0316258c0d3862b01b2037c1a38787029a00740da80c11e4a0b2c24e82a70bfe0992172c50305c9183e4a0834e8b77090400a44898d820bd21c6c3ab018210ca176c5690b81069e28581a70315089622d8440834f0e3403e822508b617dc0b281a707861e3c3078611028a437c26584e50cea0b320d3c22509121b0c33086c3044a122434a8b6908b61854188862b1b1a110467784e507961adc17681a70b7619cc86886ab089e3fe22ddc4f30b761b943ac875f0f6a200442685190d96113c36946e58bee0cc437245bb8b761d643af87b5109a1b2c26986d38da6321a2ddc4f30bee16ec19686e58dca05c22ddc5f70b761924372d00f0162042c21981091cfe0c5c1918e8a8dbf372c54846d38e3e20145d346cb99321c7c5e943139002202439283128d871bcc11246ab989a2fbc81a8c54844b08942858697871a062a330ca910a8f297c81a8aa6875b372c52942ed8bda030421d843f086625041d68022844b142c35586970e1217fc7408503044a0e7c176866109961b940cc818a85db0f0c1e682ed2066151c057439f82ce0e7a176c0c1086e0bb4183818a8d2f1d9c0c5467f8cfe132421b84750bd9198674082251d8617fc0609071075a00a434b866109891ace220886106c11aae2858d42815f02bc05f801c86170f0c80583af0616105a213c507084d08f611e80088ce72fe4639867318b91a9e50984d3142919fe27284c88baf175c01145ed8bfa17b401140af815e0072334c8a90a3119161cf81968a930dac2a446438a321d0c07a40af842602ba304c4750cd116260a485888ba30aa484c45bb981e134c1e18c048b1304fc00e457d830a0cd2232c1830de20cd21d9c3b30c8a0b4220ec3c521ed0cd60c186ef06690df600d83ce866b0cd43768182866b0df420e818284531e341968353041208a419a441d8dd6326a1cbc36f02ca01fc84b80c1017e11cc146819886fb03e420e837d18c613cc1cb8b43171640641a880e31a0230f21cbc4bb16010df620e818301f2114c1be88b10dd60e5a1bec0f908a610742328b7306fa3a12232cdcf083b060c07c841d08a6318c5ec833109e612ec1a9901b16020de45c5816508c910762be85bb0b1203e40c584f30ba22d446e9841d20311746279901b171916ee2be80f9030616241cb816500fe02c405f80c1051a0c8406280f10e7a1d6427985bc883b3bbc20e45898dd6060a2bec1830dd63192296c6a7048112de2fd85eb00450e5e1cb8b0286270ccc6bb8f228307060c09c852c83070c4c37d8139193a03e41898183096e0614582431382723274633857d0272060c5c785891aa60c4a2c4c13903062e3c07c881d17b90c4e1898b048afb04e40c180f9193a319c6508453171e12dc279883b160a406406283511a0230fa0c1c139030614b637a8ca2839b0cdc0b8418383061bec0c18139193a03e463381cd16d212ec58241cd8272319c09c8331193a13cc0c185f717ba0d4c1bc87b50eb205c405881cd013232346e58c14830704e40c186f71945060e09c8c9d01f232842298c67030622c42964183827232746508c6701f2114c0c1852d872e2c120c1c139194604e46508c6701f2114c5ee835306620de43dc87b10a3213cc3da875902e202c4768810b02ca060c60a8115191a13fc27a859d076a10dc3418361224a33ba0c1c13918ce2f740618c3f03060a5c6e08b40830706a4292877b013631ea09cc1390312060a25ac5d91c1d060e09c86f5030e31943bc87b50eda2c0a09cc18306e204e20c1c183031512862d882850ee2080a0c1c8b10316060c27c80f900563044823813917ae0d4c38f8cc7206a1ed43358c890eb22b94085859c883b0d4c29641838272060c0c580f9083a128427890190de62e3220ec41d09430d4c3798bda883b0ccc14983790bb21ed43ac87810c92042c058836f0c2a20a420e845b19d211040be80df09ca10cc2cc83cf074e0e940d390b705cd060e823813901f20ccc0c184b50b120de43da902709422f6433f8b008943449c2508abe896b12d41a98bd9176e2d4225ac4f1066624cc1bc866b0f721ec480c87811716042c16d84850b3a2e020c1c18b0e1204e425a836f208e04e407c84f1066615f41a9835117b22e845d68453206a050c3588bcd030633bc27f80c50c0615d471080b10bb241022bec0f9066624cc3c083790cd6042c3dc87b10b760b6c24285d10afa167466d8c368ba316745e645bb982640d42ce8c8a8afb03e419983790f6a1d6432480b701661ee43d887b70e42)) (q (ReplayFast.packedGroup 6 0x11b408b45eb8bd617ec304c6f314b917ee2f590b306a61bcc1bc87b90f62258c0c1910b00c62a3a2f5c6f306a60594198808f0f6a1ee43ac87b11d122e642788cc71da219ac08589630306442c2ce8b8480c709bc03145a389fe168a2f4c12f0f0a33ea2e9c3550ab90d9e3a683668553173415441598026003c0ac45d199de1b2438445cf869a0ca22e6c5cd0c2a139a2e6c3e707e60fd46d145bb9b6a19541f08daa855343bc6d94249883618e208dc2a902361e5a10cc50304323c1429f824884330db43458218822703dc089847e84531d64748816d09be08a200ac0150bd217e42dd834f0cf61f1200ac5031e0a15e4172868b0c46005210cc2190e9116b61b885ac84331b8c10c816a8b5b16b460c453f8bd217e40b54501866214fa262c5010dc21314293c2150a4d16b68568b448b2b046408e801c853f407c14f42e9867e1b3c14e810d0cde0aec338874505d208340e5456f8ec233022aec4f90f9115561a787c4832b2e2400e400d801a045a0c9c193032a1d42123c6b1048d098613087b303930d4c0e444f7867e13da29fcdcb060220c227ac34b0bf6159437044e79fae3fdc1f78db486cb08441b285d0899303dc32544c58cf21a2412544a5842e0072147cb0f16862f9a0bbc363050605da0eac5fb0db617ac14781d504950e2610b838888570c8c18c82ce884f113428c41f383e614621fdc2850c2609d21e4c57900450e261b28f4c870341ec0ee435d88a6155489341b9a0162bf2091c68f024606e2195c3590dd10b9e22883fa855700f489e426f82ca13d2129c4010b9904e6368813884a300fc232424986ca1d2211fc55d1291089e2e9832a84070cfc88b41fd86761e2a0eec4f30a2506d61a9835515a1069e2798331071100363a5800c82a30d1c084403f834e33b401f4109a04e0422022c593098900fe0d386fb0b721b0c0d383810a160614591803f008a06d4514815121ce094c20481dc82a30f0c0d3804509e606140af84cb0dc61b0480584490896031450d8151084d07768738cf90b8615942b481dd152106d60d386c30a160614591803f008a172451490e70856057c33041ab9ce6078c72c415186b20d6c52041098e9a09ba01fc1a7007e04240a8835d129e026c1448343030a16e417341518212069c04d838105120d0c3c783c30dc624140fd8203035a06a42d686d2821300fc0d38289068605440c2810900da0aaa0a8c03f02a201b40d3828906860e040af818500422ba47b190f120a20f220a8c1a702130e041448226807f40840d38289007e04240fd8203035a06ac135815105e900fe0d3828906860e04264803f079611242ca86ac807f069c1a18289070213240fe81a9007e06b40da82c90c36057c27341fd851207f411f82c105120d0c37b82490b8203042fe84a504a1132610184c9047f0f2c11f44c9840607ec0d6826b035206ac38c84c9098a01dc33f422784061bdc11344e783fa21c40d68719069e132224dc1e30a7d09460af816101220942212c1490e5109466ed80ae808b069c02282510c4a0112126ce4d1ac10116022845704990ebe23a86b2808b093402283c302be37e42204045834e0e0412680450d861bec129c3c3082e0ebc67c911a849b069c12682530896011421586970d861bec2e490e709e606142124253834e0114126842b008a1b0c0d386fb0add093602285cf0d2e182424d864d0c82112412984e70499126e2e7804502be1a5c36185c9093619860f484e70cc1126e02286090896126a330cdf90891182602285cf034e061434b86c3088601c4273809d008209342fb85c903d2236c30445cf834e1bec02286c30b921a5c2e786e521ce112c304c4f30849173e02286c30adf172434b856f21ce236a2b7c0450d86172434b8f991ee615bc0f68d868adf011424dc6c309e61b94212442b830a3fd2212cb190d462ada022c1a705120d0c1c08045084a01b40c2815f00423a4c7b1883320a20bb41e4c675079110962dc8045034e0e0414486c30686061417385f7206e01d4385863b04490b9e010801105ce1e3c1e1842502960aac0b190db024910960108011084a1b8c7a990d5120a1982155cf63055510960b190d502490aae41f8aaf0c360c8c155856f04950f262648729214e1b62176c83f0d822302022c2ed008a025404880af02ce0182021c0470086126a037c06f00e21532176c1a70d8601141e4845b034e0114176846f051210ac05f85890847058c39480a287930a247228289018202fc2c48163014615341e4871a85db0a2449142e78406089e67c82ec8213052c04a8226808b042402282ad829620fc360896082130ab402281a707020a241a180950122057c0b080af02ce11dc26384eb0796108c2128108855b4084022845b034e0a24361871b0c12112207fc4750d7501160d3838105120d0c02285f701fe1c9a113c0910b9d03fe2fb8f61017e162407f809102c202bc6ed8227055a0b9a07fcf61017e16240b180ff21aa41ba393c42b049a10cc04d8e7e81ff030405781fb047203fa330c67509890426126824f035206b419182130cc2042238dc2ed0b26080a022c1a707020a24361834308860f0c1e583cd088e1c9c022814b012a173e0b085cf015d01163718045008219fe53380ae808b1b8c419871b121a01140af867e8e4f0a2417646bb8d7623a238dc833049a) (ReplayFast.packedGroup 6 0x1f6c0e1c7ff1002407c2998cc105462eca0dbca4d0a0e2d5c2c586fb17c905f603f84f1000e2b44283892f17820d541998737201a05ec0be81190eb20e4a0bec333116d046602f84c902dd01fe03f86f117d101fe03f86ed17d1003601a800c80ff01fc08c8be917b613442668bcb1b2a2f4a08cc00715a2255c5e04109800e01f203fc00715a22fa45f2849d007e2f045e98a4d16ae13bc229832f2245001e003807f021206145cf4109830a2f0452184f30dd62f0c08c82510de614140848bbe8233290c5a68bb701322efa065ce8916ad001e003807f036e05f4003807f04a204640c28bf717f213cc28284530a2e200481387590ffe1e4c49d86eb17f614dc57286491d9a176c2ec85dd006a02c405981fd17e211ac464810f0cda1e2420d85f30c72181c06581cf04c505f6003807f02fa06de0c28a5282fb001c03f8119030a2d745fb84f308a620ec74280c50a0a18ac5f94119800e01fc0c286f317f1018e33382ae800f0614003807f013204642bb811900c6142c3844119884e05f42f78c5d14f631bc22983350a0a07743ff87e7100205940e18119018a0e2c73a4119868e0dbc19081270276056c3aa869d19de088408c82cf036e0a9c1b041c3962631ca0bec427066a14143758ce502fa13345398c5b18be0426229810882fb1bac21383350a0a1454400817d162629f20bec6eb0a162c4c6388453038603140a6817d045619a20e1c6eb064234bc0ad8525052e07845984109962642d2079c8012215001e0c2807f013203cc2138007066a141453d8b7918de04242c585d9167e31ca079c07f0132109c00385ef066a29ec282801f9d0e2de2003c295084e018c37581c3066a14140038a3114f229f45399127099a41e43ed40078a0a001c2668b7118b6162c62f400798fe13cc282801f018a05f40038453110230aa003cc7f0a0a144c6e987ff1002200c47d8b6716ee2dec5b887930eb21cfc1ab86050d9e15d4235816f01e6211405b80b3021e001c124401f8a1634bc7198e2b1b1202c4075801e884f00fc0c2809912c618ac06283b394f62de41868c6e872313c422985370a2e17644008d1d1c1d0c362298dd285b706c422f42cb8c92416405884b4846f31942688c52844b13347434209a04e1d6419f864915ca1b5c058810b0bb220e2101c4630b2d068e22981a31d11066e22d819b1296392c11284c30cb1066e30883b5033602341d48d628187134c213407f8406030c03f8ba683fb09bc577407f8406030c52682030186082403f8b5706e213cc74490190eb20c341a88099100207f45d98be50bb2198c16d8b3f066a13345e942038406030c11b816514be13cc198901b011e2d8c3da803f0721080e11b82030186297a101c23701860b2c128850506a6308438f82930e46080c2ec844b089e303466e8c02859708dc1b8909d011e1ed43ac80c316c631d46104237846e082406182ca860f365454342cb86e20d4c1658f650a0a0cd40a284f302ca140c2758475060e0cc41bc87b50f721d643d885bd0a3202c422586b2860f0594870830685970d4c2858ed102160b2c6eb868d04de127a165c49d028a3c7411cc5450eb908de11b820900ff00fc03f41199e4a09fc168407f8692059428185ff1d0201fc59f867b06de13ac2d4847b0652437408c8239076508de06182090662023c3dc87b106a60dc411b84f301320b2c24582db0a0a0cd40a2875d0dc61e3c80d846d970e134c5bf42cba0362e5a11bc1650d1a1822104c0c306e2072628580990e1106067448b9a822f1b1411b40c38dd6030a084c20903f9030e08b80c302120944282818114c228fc278833306a61c3c24684d1099a112c52a859714ad0606229846d17521c8c1a88cdb1739042608b80c3021228b45308a3f224e40fc6884109822e030c0848ba9176e2d22084c45306e20d4c084872312c60cd2084c371213a023c3da87591d122d92061c6270302030c0e485fb05960ccc1bc87b5068e0dc428d9039021117ee19984f104a21414313837108a604b428b85d910021d6481390c1201e341c14b810b0cd606920e4c18104a2030c28281650bf60b2c7688f65021613340e445fb818614142368bb50bd70d442f5446d8a0a11b22f5c4f30662122a0c0c5fb0bd613c40e1818114560b2c3e441818386189c1b882950bf617ac229818103061414391858b06a22d2a0c0cacf028a1abc0c0887b0c0620b45a545eb949e2d6422985eb1d0917ee198816506a60de43dc87b10bf613c43e489330cd6258c0c185052216122c51a8609824216722fdc35306620de43dc87b102ca17ec768810b12c6060c88581c983922a4a2fdc46d0bd7258c282818288db114c19884f309190726343859c822f045c0e486f3174907260e480c304a21bcc5f38bb106a20ccc27885050e1e1c4414984d1099a112c2ec8bc919ba2f420e4c6f314962f9c5aa84f120320d440e18bb0822f17ac12881170c1214141a986f3183e13c4199872305261c3c225844f0bb213346008cdd1815045e2f58353022e1bcc55280c314d607240d4c1a90a350726199834706e20a5c51381090f6a072208bc5eb068e094410f83530de6045c2828f65099a018c64b41178e3e1ed43ac84f106a61414199870f099a331c14985570f721ecc3678ed10a6616f414d80b701661d4410685e1103e208c3d3874b0f56)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc00a84f30a0e145440487250ffe407c07c81811982411453140ef815a02d41a4813b011217540d380150669025e07780ad016a0d2409d81bf0a0e099c38082870f0e0a34742844f08a6025c642428d812e11b2143c27104eb141c7448e850eae114c80f8c9f1982311a138c1291719099e07781bf04861e1c0568267012e4342133c4bb037d090e25d85ee837f03bc05a80ad00f602245e28ac309e61e1c0df80b91d122bcc3ad87010e7e090c07a40ef81de005405a4243889e114c04b8afa81df03bc2838e8701de02b405a834902761bc40c0c335106a1ffc80f8cc116d503be05a80ad00f602240fa81810e0203bc58080b908a6190a0c0c33501df141474340b5815a0604090822f016a03bc0c18a7b0682099c4c940ef830202d4279801f045e02242688aa7143629ec54380ef14da165c097844b05a5060605a801f015a3c740be8236816b06840908243016a038c0778e1f0cd609e46ad81812162312a121c1a1024202b40fa80e3068203bc70f89930cd60c9411d8061030508ee5cd8b6b0ade3b320fac0891585068600f80ad0342326426684d3030605f464341a1815a007c05a80e303420d7c283858b03ea1e1c04b863f1ab61254742866b0bb2112c2198865008e353c312820981b609ea0fac183099a1bec64a41a18252060c236817d8f0e025e04b83c301b60682094c4cd170d03be1a08275015902d611780ad00f602245798b1115860d7c7448d5b0ebe03bc335884d018a05f41438161085609c200fc01f045e02b404482b109e60a3423e81210486141c28a88010eb208241a08993054607d44498a3d14de08ec1c58359016a02ec1188f270252002c3a341f5856204841a08993054613cc28385151002409c23e81f509e628bc42e83590385082627985070a2a2004813820914f9090e2798a1d0486200441a8278851b007c279822f015a095453d8341051a141c28a880110121d6411d82ab112628f4549838b0176043c085899305460b0e5378359046211fc79342ab89e61d6411d90270d9e0cfc299905905360a8c51d82230f5e0d64536428d8112007c50d42798b72060a0fac1f521d5090e81382099d9a19ac104401f8346141c11780ad003e090c1a08b33064613cc1ac8f27018a0d7c16142438682141c7438b6b02770a8c09d8992834708bc044824303461bec57a4243845e02241218af284eb0a8c599424395861bec18742378a16375a117c37101c506fe1b881bf159e17520fac66b1c3d06fe5798ac31042286a0d3c505037e069c27985150ffe407c6608c2c834f14141aa81a6837f13cc28a88090e4a0dec55d8e87142105662858099109d04ee151896f023a1652056c0890a161fec2858089015a18941638b2304e902b60e4813b0a160224845836d02c61894591827904e60c8c193822f037e02b40ac413b8a160224151896f211604742ca822f046a1f0459180550bc504760b4838881c7142c0c580898112061407182370de60dac190815b05a210ac08e8ab104e207d413d852d0d99048e0aa86cc823b0a6413840898112061428580e31a5d0226091818506920aac08e8463064204ec0a0815b0632090c67786230c3a02241ae82d1054e0eba121c32102b60d2467b853b072640ac0a0813b06d605941468243042e0b121c9c34906d633e4332835c86331bb41a4836b05320e4c345867b048209d2091c50b030a196c155811d08c60c840ad81230e120fec18c877308550c6614282768247118c190815b030a0474285865b055614ec67b836b093a0c8c18c842b037e393432f812304821664224449d84e209ec30b829888c7035c06e859504390aae151814312de0c8410e80d70b2904760a2811d08c508fe11f9083055511ae04a816288c71e1c307445f94de07747428b6c869f141419a42c98c461af416440ad86820db41b390ff06520d3c05682c8884f115c20b441b87be3faa11bc6850cee1b1411b43af836209021c9c27107260c8c6734393894a09c216dc32305b60c7a1c5c33b09e605ba091cce70246152a1b3c323054e0904139435d86d6059487f8089059d08ee3248e91147908de1208cee83bb31242298a6e82fb449c586410988ca05f437d810882fb04241ae803f0a0e06dc00386f70de216e4279838b02fa0d9c0ee8a8f04762e120eec5b909e61bdc01f835b0a0e07f451d8f1d224e077467e815f044105f601f835b0a0e08dc44d817b154628ec062817d20422a1a1c5ccab03fa2a9a1b3c35b218a21d40e1435d8212001c37b86fb007e1bc45888a1b15862edc586430f86ba2c320d1cb0f143a068c56242af99fa20340af86b70615077622b84e509d207720e1c33f038509263ac902706cd08de19f86ca845702a400e42219082212c80f901502f23f9457241fd88a61a8a0f0c597046d017e279835b0a0e08c4793851500be033c400902703c1070e28382311e4e14540e1880083c31fd418741dda0420f0c2758dc3075d070e3ac8118836f01fc0db8b9f0dee01fc5d341b780fe28fc00384bb158d05f6269817c80ff042437b807e823b04740b1411389e60d5428387ff1002407c3ac8ed1201a05ec08985bc82fb13c4893844d0a2101fe0be807f000e2b441a081b717a607745ab82510a0e13c40e186990a2e0e3c5e541dd949a141c742844b089e165c5e541b7868206dc12884cd0a0e) (ReplayFast.packedGroup 6 0x424003809909a2127c1d18afc8133025c158800d002a0424282800700fe145440487250de2344457940978562025c006c4f305620054084800d015a01fc04480b509a2026205ac2b1002a042400684d1015a01fc1ad8089024211f428280bb01f9003627982b1002a0424282851510121c94400875900fe0d6c118812b0ffe3c9c06880cf016a02b4044847d0186344463f80ef202e3a444ce800c81870d6c1588c7f01de05bc0b88915001902d605680890562005408480b509e613441a0807f06b6048423e850501863c34335809901f904663b08cd281fb2e6c19f80fd1d99030e27984d1018602661ad847d0a0a026419d8aa7150e03f436b87f50bb2252c55140c389a208ec05dccdf16fd02d627982b1002a042428285151002409c03f835b218a0d0404480ad08fa02d4786866b017643ac55340bb947a21740e140b586b608c409790c514de219c0e140ad8de20ac40448945002a042403f84f3015a134405a8099060d02d651d84bb16f102b61ad8505218a14541188809025e1c940f58d11145d0226158801502121414251800701122f140568e87143502b61588097802a001c5614089815a13cc15880150212128c03f835b01120a8c04b8099046e20d411888011012049c3ac8725202e34440858a7b0682093204cc23319a5025e27984a304e2431451d408986b613cc2518089012e026411b8231025e29b204cc4a30df602d204bc4a3012e026205ac4f304864312056c2b1002a001c28587fa813309d4536409789e6128c285812f046209d46eb408986b6128c13890c5046204bc51740158112142c80980890a1602d40e0850b0112005405a80bb162a025c0568098816b08bc0618097002a022405a81830a0a046408e81291d0e1bec508412989a22c441018afc823b141450d83951619046604b81f481fb2104425901f202a03f2089c44b03c103f60bc80efa03e1b3c0bd81930231025e2858089002a025c58a818b015b1dec0d881210d0e10ac16a834106be429415382a50159025e044850b03161bec04b40c38b72005204bc113012e030c00a81210a1604e4384834101fa060c0778235023a0a8c741896f025103be27985070a2e04ec66087630eb2409c74480ef154d04ee0ee8c47176e29b209cc1130a0e13cc28b8b9708a628ea089c7ff203e025c28380890a16044c0bb818a8227044c3ff901f1002030c28380150272330413c4139a04e1d6422f8e890fea29aa089c7ff203e025c0618507022605dc0e441138186025c00a81c906da200481387ff203e0d0414180fd030633045b68ecd0a6619ac38681b106cd03f6141812108de03f484785d90002096a07ec12106820b2407e81130e1a0b3c0d882a70482175a089c68f0cfa0f2207ec2db0cfa10aa061c0890a1602d405dc6fd031502d600a868d0242025c16a89210e1a10ac18e82a7054a06c4056c2410411026655d8af514222bc42c5850502b204e200fc32f0f92122c5494015802a022404c801f0dd62b0a00ac01f0dd602b404c801f002a09c2056c01f0dd6141c27989750132007c3788b788133007c37580890132007c0568015178902b60568089013213cc00f80b504320dc400a834f1d0e283a05ac08906a2406450d40ad8112026400f86f115e5026600f86ed003e1bac04c84bb015a005411b40ad8676254204cc507003e026474284530dd61bc46374099803e1bac3788a7a803f02b400f80990112282a04cc099003e02b42798255056202d406180ba81c70cfc3ac90271b7e05ba061ca351476133426980f901fa28ca05dc355067e1b3c2838515061208c44008759100e044c08c40b5803e02b451d86f71461026600f80ad1479007e04c8089016a007c05d80ad14322854893884b0f6220d4061862501f21e3c50940bb803e02b40448a1c803f13cc05a833b0d36007c05680890a16070437d8a7a803f04ec05a84f30a0e1454404872510021d643ff901f015a0954748901701762a4c449810f208a29f4071801f02ee0b0a09dc0b509e602b419e85070a2a20043ac90270dae1a6c80b810b1d22088c875866b224e1ffc3678a790682074c299868114d502d605a80ad0112285450d84cd0d4e03f407c4129835e007205ac099015a02d428586f70252213c07c84cd152504a637b850b0252174c53984cd109e03e2094ca8f099a134c07c80fd150902d611b8acf0a0e3c7453680b501360d64553822101df1fd455140ad8112142c09480ad038203bc25d813b0a0e13cc09485150ffe407c056850b02fa060c66086f719b22d9a09dc0ef0a0e3a1c094c13b030204a423681830c4a1e3a0c0c13b034203bc28384f31c6e12ec3ab901f030217bc37d817704e90606742845303421e1c04c8cab0896356c33582a10c4a036c223413b81de04ec25d817d0306133437b8b7082fb1bdc0ac413b81de1bdc2838e85097602642298c5b099a382c0c140fd8d521abc07e8d2c81df03bc071c6f701c503f62d9824081df02240568bc516222b0c5db8aff161a134c22d8619037102b60d185071d0e07240d184f30a0e14543ff901f01de060c3c3809705060d7c1a080ad06b23c9c062862512f6125c77d8323032903be04b8cc1015b141c0bb8b6a812f02b405a809702422cfc34680fd05a1025e056850b012e03bc78e817d1bad03be05a86f1012e02b405a83490276)) (q (ReplayFast.packedGroup 6 0x425c1c88c6f0bee0602060c165076a09bc1b784ff028603f40cc80c1086e1afc09a411389e2431408986a28307007c02f803f066a060c0c78aa7032a2d0c5f44195865a023c3dc87b1221622d464c8c87065a023c3da8759056213cc067418f83062a9c25d8b108307017c63941818ede0c4202fc05f19da007a0bec2f1208505ee3ac80ce80bf1bc402f4089876a115c20e871280bf061402f407f86ae0ba202fc01f02f6017c04486f7007e060c28284f1036e045c19c807f06861bec1b18ad117ca2f4c27f84530a2e44743ff88011006176480f87590faa330432480cf176602c45e5843701fa13441cc83ab07520b9c58c8289049e0c8c10a821302d641b2044c6f71499017e02f817b003e00fc0c186f70a0a13c437d8089161a114c28b8537100217643ac90270c922b9476680b1021619ac0be8add02a22054788417d8a0a13c4229851710021d6432480b110061f5429b85d9022e35dc57f876f15de2bf41cc84d105ce2adc1448f74811313c424386a3218a112c04485970239017e0bd817d00be1bdc50d405f803e00fc37b81831116017c05684e3046d05f637d86f7154505ee0bd86f717d105ee0be86f702f613cc0fe8b1082fb1bdc553417b8df61bdc65541778702372a0acc4f302b105be196879e82b3317c83a82d8829306dc81a8bb882830d5427984d10d320c4c0e1413f836e40d45e8413d992e045460f405b8d9e35dc15a82bd0e8a07bc0f8820b00b6071c350413b866e20043dd88088253071414e82fd025104e6278832d224504ae0ea834b098903be2379073027e052407785a281c713e4071412986b217a2092c5350aa9005627f80148243059c1b24107836e2e8a068c21f01a1018e083806280ff0ac403f411f808e1004819848f00e2029484b410986ae0baa065c1650c89007e092801f0a0e048406584f30212047c068800d0df604a466884570162165c5b28b9902720732094c6f716fd033e1d1903d039a042c058812917d615ac0674125803e141c09080cb09e6047c27f80d1147a28cc2cb83a30896145c4008759204e04aa00fc1210196047c00f80d1158a138c55e40cb823e032c09082788197049408480d101961bec5cb40cb8d321ffc80f80d1003e04940908ac310021d6408f844d198213fc51d8b9b16d6334c19f911d0c92032c2ec80b10c4a10dc2bc86b90752092a068c1090df60342094cbeb0f2211c434940d18252049408f80d10a0e048422b859719560e54553412b859613da068c1290a0e047c084812b024a2a1c1ca8e870df616e4068412b8252141c084812b024a1bec4e682f3154504ae094850705e604940908aa68253042437d811f003e04a4090812b14322c3c24a85d90edd04ae08f801f024204a4095850504f104ae1ca8a1d071e4482094c11f003e0484279812914322bec22781f309a209e2094c1210212007c37b8a1b176e2c4208fc129023e042437b8b86823f04a4095811f02761c14084411f823e04aa09dc00d16c640d45cd412b824a04ac094813b172e141c2778a3b0272372a09dc129024a00345b1413988a639f2095c01f0252210c084412982121bec00f8129024a2bfc0958507072a3252095c129024a2a42094c1290df60422094c1210252141c092812b027240d41ca8caa827300341ca8c1c8257048400681250a8d04a6090801f001a049450d8129206a2c42094cadf176e2b6a092c6f7021104863788108823f1c04084411b8236316a08ec4cd1929046e6388117831e442a084c01f00f903f609e811a81f3165c54340ef82d2425a068c089193d030e1a98854804f04940b38f1a803f061400f816500c2007c27f836f02ca003428588b104de13ac1da8473004e0d3404b865d0e1220a422d80c3085e1afc046409782ca0ed404b8683022d025e0b284ff09d611cc1b7859d012e09fa013c01f001a059427f84eb08e609bc1b7802719de03441908199023e127c892907100820872068c02719de1bac0b284ff09d611cc458836f0286050441e80c301b21b74051859c804f05941da826f0c42186c06880270642056c2ce40d1887a0d842fc88d2819f383c84740c38a76429c69f40bb87561522056c4d1150d02667518f9709563e2a04bc11f0756127a044c4d11909007e044801f012e061462e4097812e14144b1857c812f022400f80970112007c04c8395030a1bcc62d401f9162022400f8a91170e13cc80d8bd2803f258c4588007065a02242be8505003e28d45a784f306a6122c3798b84803f141400f84f3072a406c3798bd0803f14142798a4506a61bac379801f151d025e0c28b70811302240c2862b018a02b404b903512c631cc37683b2815b022431580c5066202b400389631b9640d43ac87b50176023c5f48b57061a1bb45f240bb949a344451d40ad9a420226056857d0a0a442c40087591b960222056c0ad09de00341b883350a0a133488588010eb2372c1988e8716c6003466d86f316b62d841a8848a815b003407c910b10021d640568185075902b607c910b10121c944008759001a372c516822d14a2336c52f4099830a29ca04bcd21000d02260c2800d066a294c1128b5c802b059c894400d85620054003850b03161bdc04c800d01120ac400a8109000e02b404b40b58e1e04a458640ad8a0a047450d81291d0d026627980890d1a00341588121002a) (ReplayFast.packedGroup 6 0xbd41168d0100b61afc384853f02a6035c06e857902d60b940038e830e721dc400e83170366209c2b2820082a7016c0a9821b8662022c0e9813d00560d4c81481a682a71c24116814300b60da44a280070dc6054c0b585e7062e0bba0a9c0fd028614fc87a821b0646054c00e80a308d508b611682518056022a126c05b03e204f46e08154824311bc21140f3825a03cc090424b879643da124c40d008e4332006c00d0f59001e00385ac8487001c248423b800e118211bc0070fb908d600387168467001c28e4231800e3d62117c007185108b60038f34844b001c5d74223800e1e72110c00714d108660038a48842f001c54e4213800e329a106c007195108260038a768407001c26a41fd800e13620fbc00709b507d60038bec83e7001c61941f1800e310a0f7c007188907ae0038c7683c3001c61c41dd800e31620eac007179d074e0038c90839f001c64941cd800e326a0e4c00715f1071e0038ad8838b001c58441c3800e2c1a0e0c00718d906fe0038c508373001c63441b7800e2d7a0d8c007181106be0038bf4834f001c60c41a3800e306a0d0c0071471067e0038b90832b001c5c1418f800e2e4a0c1c007163d06060038b2482fb001c5954177800e2cea0b9c007144905660038b3482ab001c5a24149800e11520a0c007154104fe0038bde827b001c5f0413b800e323a09cc007188104d60038ca4825b001c6414123800e2a0a090c00717fd04760038bc68237001c5be4117800e305c37a8c1c822709f40be8a710b95040e0038a7714d20bec52d40f980e20f3a079c007206a31da076c2491aad03460a5848881870aa42e680c309ce0fac7ed40c387ee3902060c00716ea067c5fa40bb9eea3ddc7b783ed000e3dd47bb8f6f1cb61fc4241907e816b0aa42e68fc507e23eca056cd811ede0fac7b9408b800e2a7a03ec007190100fe0038a5b007e2a82035c61706da0a1429c85af04e61afc10b84a1063d016e0038c6a8057001c015403f900a2a32018c3d10115007e19c86cf053a00c467d401586a64124669400da04e1d6419f86491d9a416440380b30aae1382003c03f002a007c006806b16d2001a00fc015003e01f4003401f80b602b400f405b807e1bcc00a81b70176016c52f8add099e02d205dc6ed007d017e312836d04e500fe02f803f001a02b65a1806a80bf007c01f801500be297402d84bb16862b6a02fc01f015a0944282803f00b602ec00a805f0a162d0c66c8a0d0bd62b4a05dc2510a0a005405684f300b600fc02f850b06aa02d419987370916330466c8a50816b12ec53040ad803e00fc375805b002a297c25d8b4315b9016e00a805f00b62b5401f807d9686007a02dc05f02e601f201fc015000e01aa00ac0150de601ac0568015012e016c00f8251007e045c36784f316860cb428280d1002a2a3c09f89c90e3e0d4c3d987b502761c4449982931da21e4c3ac88b5089619c433782b50bb2044408681cd18f21d1429380b1016603a410684330bc20e9440f81550bea17c467781cf20c9016e01f84f3003e2d0c00a8097003e094428280b5022e0cb400a8a4510ea0d4c38f848d12660a4c76887b50f6e112c226866b057617642ed862f0f0629fc865852700b602c451184330b7e0e94091403f803e00543758173056200fc14783531da2025c09e403f803e094428280150dd62d0c279803f012e02ec2298a4f01862a4a05dc32d091a2f548548176815b01ac02f801f04a2141400a86eb168613cc19b80bb022e025c08d80ad029226042298517025a1ffc40085dd0bb61e643ac90271aee40f40e686d50222043415a80b30cde336c612835702120ba434f8131097102ee02f801f002a1bac1288505007e31c453e8453012e056205ac4f108a614ac28b40ad94fa045c5394015803e01ac05680b5002902b6035805f0182007c00a850304a23a04376866b015a325408e81f6815b094405d8505065a13cc00a82b10916114c1a983510a2e200440487590e4a0dec1808dcb17a630ec59e827d015902ee54880bb0dbd030662e801f1b96094405dc75901e502b61088d2906960dbc0b28d010242040c06e80ac816b00fc1cb40ad896e1b8418a8d2280d7017c03e4015815a02d4035818300be007c01f8335022e12ec00a8b4315fd005600f806b00be142c00a40ad816a01ac0c1805f003e00fc19a8117067213c454880c1143602b4400813b0eb2409c1a881710dae29b405885d9028603f405d8aee815b141427880ac8183045c07c40b580d6060c02f801f007e0cd408b850b18ba005610880150e120a042fb827708b60e3406d406b816a0dbc0b281130306017c00f803f066a045c282821f0a1604d40358bd301da0d445d9826f212e19741c880c117c903b608b8bd30a0a0ce4278848b02762f9445a85f70ede2f2a035c505067213c436783530e3e122c3d987b50f72224466387230e1e1d64338866f1da205c40c98111021a0ad405980ed01d21d1410685e1103e1e9c2f885f50f5a0edc0e784a700d504d608b850509e229345488353027602b628a8517071e02b205ac1130306017c00f803f066a06d408b8339026a04e426780b515fd04e625d8ad0816b1414278848b099e02d209ac117143603e64458a910272050422580f88227017c5e0805f0306007c01f833514f6045c62e850509fe044c579816504de))) (q (q (ReplayFast.packedGroup 6 0x37607980dc80431604010403990e600e208ec26d0071046e2a181248233159c124411787ce012a083c6f5009e2402081c037095612a475640f382a63af4259900281df164449f40e19d4200dc2568f9481bb3adc7f584ad1fe5034623c8240819f12fc12d40cd80d21dfa061c0c30832012a046c165009e066a031d0a30119014e20b80dd0097012c02981bf0dea018a029c18900a6048c37d808f176e1bc4096407d88b218943e0839d088e03844374053803e046a025c0630dea012c09686eb00f9012e025835106a60d54029811d1c4e0722025c23b00c613e4368832d024600ac1b880f306f203bc27f87b30f6a13dc19a901f0eb2409c23882cb0752025c123804b00a5018e031807d0312314c03e8afd0eda1ed43bc86ef190d018e0c3807c80bf357c2568d5880ab018c2e7405380a6308c0c481f280a7015461a805f00a62b8202fc18703e5015637781f280a71db44b981f2809733040e440218192078c85d401f8042061400f808b007e1bdc3788b230096014c09e81c5041a033481a810300a9014e108805e80971bdc0d34021830a007c04586f70df61bc46768021107e1194591803f03b2083402581a7027a071466984f9206a1d8c0e987591aee033c1188f76809707642e480d1038e041c6698763204e2c8482c8ecd00a6012c2ec8aef0485034609e81c519a613e481a876302f6074a010cced003e1bc437b818501160d0c371810b041a180c01f81d9027a069c0e28339019a13e481a811703a603440a38020822f143c3bb86aa8217061459140d19c4638b40f1813d034e08341318d770f2901ae06d80ae804340dc47b85d900c21b5c08c8464803f33b437886f7041a0614035803f003e0d8c37b834301a2119409e815505120d6c0108cd281a3034400f402189f20cfc36787630eb2409c59081710dae06b405885d9049e081c10a816b1ef5007e0c286f106c61bdc045803f06860554144802108ca07c40d3820d038a04f40668cc106b21424097801f0ec61d9487e820b204e1e6c08882e91d99008601081f503de40d41334021807e042c0e381a3020e03341ac833f0b721a541218d1f1d9a3df471788410042407c14f8175040e0b8c19490a71f59042e1069035020716e40e9408b805600fa02ac1f1027a07140d38129039900fe0458901030a04d408b89010de60dbc110820906a20cc40b286eb02821b3c0818d4906ee19ac3da8759204e2b940858097007e0d1c79281a51e0614cc0a8829b054a0a5c3a2818d0c160152081c141044208241a8810305fe06a40b9413599b6240208bc1170de6068409a82190dee023c27c89f3041104d609a8e27120104d6110813506a21bdc10441358de6023c0d08901030a08242ae81178dd6050205ec08f0dda023c379820c811f04fc05e8135005605340e186eb0426023c09c81b9022e0a7417d82bf012e04ea0a6c6eb0426023c09c81b90056045c14e82fb057e0cac09d80ef0669023e09f808f031504fe37b8134811f389c09f814d022e06140dc832d011e1ed43ac8dcb0276053c04b8708829f053408b8e27027e02f40c281b9065a023c3da8145033e1d646e5813b128e0e5a0a2c32d0289053601580bc828b02e41144121809e062a06fc02b030103760d9822d042e09446d640d98f4a3b8205dc0bb036d032e0c785df026902ee0d185df022d02d627e84ea815b041c6e581d4809f061c02740839b96074a027cd21028a06141b7832105da1d7412a80c50d3a013c0158787029a0864110819902c60cc404a82610469013e0418197028a258c19082ed030a348406c875d0d7a001c05a809502420874027817d03f6194c38485c1052a02b427a40b58106065c0a289630642061412a808b018a0dbc003814f0332160c05a807b00fa05dc0fc87411eea0f9c7b740b5828a0c840cb80cb06de06642c184ed0106258c0c282551a4203643ae8007029e048410e810b015a02d406e811c815b02b42818708815b1bb432985b120ee090c7be4083832e051419082ed1a42061412a82250eba1a7406f80d9018a0dbc4b18007029e128c05d81610146020c0b7819903d6160c05a80ad0ca6172205dc007035e02ec14b865702ee0cc40ac41af8b92194c1264083830a34840a2832105da258c0cb8255044a022c06c8007024208740b7804f03d6079404185c90ca636020cbc1450471053e0a28051029e33f427280cb0c55053e3158185030e051402880d9032e1e1c0a781af0242433473f85670d8205f20d7c14500a2065c23b84c70f0e03140c28963030e001c0b2807b02c2376c18b811f08d20954030837b0f6a409c0a1803f048603cc3a08fc707e63f220c1c5f90a5d06060d781dd206a07020bec20103ca08bc0b7417782ee3ec47d983f31f6905de0bb8fc107d23f120bbc3ed07ce3f0a06ec33101b905be0be8181030605dc6e5905502dd07ae11d850103d5099e2dc81e082b306fc08e81f304c2056212ac96300b5094611683dd1b6d08b60d9821707e60f6c6d7421787ee0fd420d41b38b7619541fc83e31fd1054e25484ab1d81050e3f19033104d02f610b86f515450156103827a807300e402a8327063600042ec80bc81af059c2748169003a162403a84c680d71bdc0e2400784a2035c116805b000e01ac09e8331011e1ed437681a71aee083206ec35316a5035e0c5822d0286) (ReplayFast.packedGroup 6 0x33dc5b787c1052a0342013c4370de2009c24c849f08de0e1c01f802b003205845b7808901a2012c05d4027886e00fc06980490056009a069c6f105a2090c1c382d1000a3ea47be82b70175012e00282b91f4a363c0258f888197032c10640d19ede3dc40968f74819b03347ea8d9f028e3f32066c0cd009604d47f340cd9b5604b46d940a18ace158c6e2408d9a8a048c6a54089811236c46dc812d1b4902260448fdd028e3f4a044c04b026a3fb2042cea71d4603cc75240778c761722004c0091f0a3e5c0a98d88802b01dc042803f0116001c0468947066a38e419881a7027a0d4c00a8373038a1ed40b28145031e04ac04484ff06221c22046ce3900ee086c042c05b00ef1ac4407818a80c31484029405d83520694097816b1f190166036805280af036c05a80d1073900ce0208444806342e4221402f8bee0232016c1f5206a0782014cedd0fe50026004814f022e360a004cd8700963e0a002c02f1cf23b5c00282df1d8900160108d651dae00a477081ed1dbe04940178e7900b20014018802f1cf200a47708ed70e5640bc0648ec4800b00846b28ed700523b840f68edf024a00bc73c8059000a00b40198dcd1db2015c2558edb07fa00242168ee30c5e05cc4098819103614a426090af02660c141818f5f065a03ac13440578e620662014ced7004235940178e791dbe00a4774882f00ae06643f5902f1bd23b1202bcedf004235940148ee904663b6c0a7804b00123b64210843b1b9a37f40738421083e158401f40299dae00846b289af00423594014802f1cf2015c02e80211aca016476f83ff1db200cc0df80311dce1cbc2b286c7159207540aa405d9dbe00846b2814f028e012c1d080091db63b6431e842108763b946e68dfd005a028407380851d8a1cac12f80d280af00840fd402f9dbe00846b2802f1db2012c01980a701b23b7a017c02f1dc200846b28edf19d6015c0a7814700123b6c21d80770872209425f82f880af00bc77080211aca0ffc014c0291db500be0108d6511c6017440d802f00ad0176030805d0042359476f81250746166c67585a70aa2153c7738ee31a7a033c214810480bb1604762402f8042359401781cc80af1f8485780610042359476f81250b3600c402b8dfd019a017476d40cd87fa10fc0ba40618042359476f81251db2018406680330aa63334833818c819b008447540618b3600840618d651dbe049420a857b035d008601080cd08023b6c2068ee10afe01840a48ede82b718bc11b40d989060732066ced900c2008476f80cd1db603640a4c1c700c205dc01040d99db2033476d858d1d89033601084071dc23b7c0b082231c7d029e0c0906b032d018603084a3014e002401080cd1db6101c200843f1dc23b6477280d90aa615ec0d088170fb20522066c15b1dbd01860108edf081e10142058ee11db63b641118e3f00c23b7c010840f1dc2102c76c84051db615fc1118e3f02ba39e40cc80670381018676f84ab02ba39e2010cedf00423b6c09c800908b63b5c76f80211db60504770812d1db2159c1358ee9027200240238ec50b1a01a417080611e26075c0ec844504ba276c6fe40619dbe008476d81411dc204b476c856704d63ba42548ec50b1a0332010c17b001211640bd8009087201c476f8ceb00420f3c21d81b31dc2074476c8e4b00c20b047738481020e074a0d9c17b001210e47728edf02d63b6420f8ee30c52116c047402182f6002421c8ee51dbe164c7708ec502d6057c76c8e79083e3b8c2a7862900423b5a0bdcedf19d6045c0798ed903a23b820bac00901b205220adc4ab02be39e2014cedf028e26c476f80291cf212ac0ba40298392056c02e8edf1c7e00bc018872f159200a47738485030100a60dc807b04ca05ec76c80290762014c363872b205e06cc29d84a302e906ce16b81b283ab197c363818108fa1bbc34841c982f63b64204845d1dbe05d42558e79037201ec7708ed7040a07b40aa8ec50392206c8578a21039b056c71f41c99dbe20443628ee682eb01740ba8ede838f1f3c5648198838706640e0c7ed02f905d60cc87eb1c2a05d20dcc1b91dbd05ee76f81b9076201ec1cc84151dbe05ec36381c082f70ec403d8399082a1644209817b08ce070c2db90aa83870ec403d8399082a3b7c28681c19dce06fe24089ab0f862b240c0417b806601740bd87c70e6626c4018417b876201ec1cc84151dbe26ac773817b0d8e06e61198ee882f70ec403d8399082a3b7c4d58ee7082605ec0ec86510aca3b7c2e1850d1dd212a477e87cf1592066c23e808b1d8505ee76f803300ba00c43958e151dfa3ba40bd85851ba906ce7898ec4835f10e477240118022111a0c1cdc30abd03fe07f8182835b05a40b3837e82df05bc51441a99f0e3e3c0968f9e834b3e140a08f80822b04540d341a187a216820cfc3d10b49066e1e8820283330f440fe419787a20e6a0c6c3d11c2d06061e881f682fb0f441df417b87a20ef20bbc3d1077105d61e883ba82e70f442d5414987a20522025c3ef009505be2cf804a82d70fb402540818102012a0acc4510095054e1f5804a82a30fa4025414f87ea012a0a6c3e50095051e1f1804a82830f84025413f87be012a09dc3dd009504e61ed804a826b0f64025412f87ae012a096c3d5009504a61e9804a824b0fe4025412387ee012a079c3f30095)) (q (ReplayFast.packedGroup 6 0x64426384e50a9a0464251806505be00a473880f7221a1d3c249803b086a3c2c05f896a805303240148198800700d40af800900aa01bc26384e50086132c2a680470732058404484a31cd23abc06c85810006102c1bf80011f6e3ef42a7862f00923efc2b886c5086a420405f80cb05323dc2024c4850092066a001ce7f20663bb47df81df000500d6004805500de057c0b0803500a23ee2037c04700e2100404e4051808e128c028809d00de01c408c90331d6a39bc7f58cf51fdd014620082531d6a126c737403580aa057c25183b100d216342a68119006a3ac475e81e300a2102c0be80011d761f4475f881b0a9e18bc0cf40519d7a04ec02d8eba806b01540af83b10a9a04642c6806902c2128c01a83c105be1f3c3e9909f1dba04dc88780f7035500d602a815f07621534021858d00d206440048161094639ac07b805102fa0dfc3e9809f0c1a00d401d8de51de244447ba405182323f1409d805b1f81011602880f3008901460288139022e3f42028c0511fad0026004805580b60302004c05b012202540af80010012131c0218383003a02a405d40098136013c04880a50002002404a8161011216e4041808f023e39fc23b82d1003a02a405580bf088e022c3738054818300040504083819e020c2754051825a3fa2022c059028205ac7e6403994362a9c0688a7a800300040838051004a11bc39691071a1e011412d816101190096045804f0002022406085630ada17f4061803910c2009403e8245121a18fa060c0c1007211d412585ec81830004300906300fe00e438e900b00fa0302067c04f02d213aa022c01501a6011201cc04f020e000421282af09d60e7c0b48039003a0f2c00a808d014a018e020802a80a315ac0838001009e1b6c2dc90d721021a4423a8df3101a096400a808c8003193c2ec8001009e018c028815f0d7a156a028c0e701da191c029808d00a211bc12d40518fc6033c02840ed81ce40ec31b83ff0881039e32380c281c7038c09c81171f01038e7c5812d1f05037e7c68f9702523e1202cc0591faa3f3c09d8fda80b301647f3812f1fed016609481511fd5001e02c80068023004400340d18ae6001a013c027000d032e37f80068183060c003405780ae001a03ec07d000d02d605a8006817b0e7400340bb8a82001a05bc703000d02ce37c8006815b1dd400340a19b8a001a04bc8ff000d023e2b0800681171bbc00340898312001a03fc187000d01de37a800680c31c1c003405b8a42001a027c4fd000d00fe3bc8006805f2b2c2d34025800e0f0c012402d88ba001a015c91f000d00660308007800e00fa00ac5c900321702006c005135a076c0f38d74800f003437d802b00b600540168007001a0284313818b017a0dec3da875900ee0a2c017401f824a3e3a00ac05b0316013c0068627002a02f45b48225003d016e016805a80ef31d40c7404f805a001c0068627009e02f427c8821031d013e00680a1018206ec0028d1b052100b6379800c803f0ccc00680ed0141003600686f1001a007c016808f041a2edc0c7402d8dee00360c5802d0dd6003404b80de805b016c006c08f06e2013c384818b002a0cc4015800d03ea068c1a884f906f2331c44887b30f6a17742ed87930eb22b9432480b70166025c0d880e30cda043c45880ad039600b413180c501ce34bc6bd402d86e2023c30188cf0ba23d9a006c371009e1c24015818b002a00340f78097005900361b8804f01121c2419882fb0f3e1ed43ac8dcb204e1ecc3cc808f06a20a740c5846500ee1b3c7669059176e2b9432481930e8a176c088810d0166003410787150bca0b74098869f0fed00363ac864901662b940868111204e3b34338866f09f21b3c3cc829d021201fc258869f095e003203bc097039d013e04586eb034e404c3758371000e0dec3da8759009e22c46e5813d03a605141cb818e80b302a484240118ac213ac22c891f0b0e01f480e8010808711dc2634009801211640a58043056600240a5804300a2247a021c0430a460f3435a8441088601dc02c40a3824a03cc6c3407b9b163e640a78f9e8087010c03d8477003a00240a585870152150425e82f480f7052c394807b02d2020e0b3801c80f702d400440439c26052c004846f0e5213ec2a680fd21c205a400e80a30086058a004c121129e00240b0803f0106022c00f807b0b721a541218e67022a02ea041c387024101ee027818b0216013c0c585030b7200fc045800900f6052c37e801f068a1c040688103011e056402e83cb01fe10dc05880f50e7a1d6404180ca81ff3d5407f40bb832a356c0e74009820e0ab4027814b128e058c01f818b1646022c1c280090d4a01440a1824301763e6c0a78d8e8207034c17a40e1829e04e408b8d9c81b33eec08c8fae81a7172400c905e811b02340698d47024a32ea069c14f01e632fa046c08d197903460238142802b061400a40cb836223d40db40bb8056090c28f40a18df6022c3138015017a1bcc27c86d1000e090c02d89df00590226083870880ef01dc00c8a648097040c070404995960682013c4fd0869006600c8521014200662b285b10b6a0064740801f0e1100662d8803f0ac615942da80190a0613fc013802b0486032c7d440278b6216d400c8503070e1c2200cc5b10b6e15a42b385630aca16d421b8027000e005400c81210ace) (q (ReplayFast.packedGroup 6 0x3b3403b866b0ce6003408d801e8023003c19a8509000e02b480f8f571982005c03b8011165e044c5e0401780ee30b2008c00f18e62edc5bc400986a22b9a002c09b00120012007c07f004201dc1b8808b0071003602d800d001e17140158041002201c403f8025006202747b1908712ce0f3a008c029002d003e059805b00ee003c05e804900a5003e059805b0116013c03b80150186023421687e3016a003c25f801b08ea0f2c3ae85ed00210036059805b00a2023c6cc804d219a14c4016808d003202d4022807d08ee0f3400680af052a0072016c02d000603e2016c08f017602f4054806d0c4a010a013c0050039008e0598cd100b6111c221871d06c20f1c08081ff07690086044807714f5007e016830a801f0e9c007401b897a006a004c0b30011005e20880348027016c21a400f8026003c1d590e4801b01341154009870e0a62003c1d900b6001c004806f003e005c0078075078e025c0108023001a0072011c56d06e90036004800703b2007c037805b009e003421a402180b614d4866808d0769005e0ec80070012013c00b83c5074a0e9c0598021070e0a5c14c80230a8607fc1668df30c3e01aa011c0230bda15e2010c009000e076400f806f21cd007e88980b7010d007600f807a802f0764003800900de016c02780b3010e023405a8017086a218400083cf214214f412b83ab0ab23c4487340178012076400380b3010e01bc8738009000e076403780b3010e003688881e48013016c02781d900a210c401b800903d202cc04490d28013076401b805b009e10c402880070b26191c26b900900c2101c0de800c800f007405e805b009e07640048435000e014c03b850e800f016c02781d9003a002421a800108ca00ac4308089016602f405d806d1c06057c023801700ae037414b80068013016c03f80bd017600840048033004e37d2010c05b00fe02ec026802100a6111403683a500ae3d8a010c0b3017a159c03b8e18803b02ec02d804f03b205a40b380790bb210d4028804d003a036c039806d0166022406b829700a611942b380ef009500262098008803f028c6c481231f2d001e002859b084e007a002c021013602240018335000e00bc2258005007a01bc0af804b0dc602f2010c02f000a02cc0018077007604e407980211f1d00ee017800500ee02cc0018f9f02763e34010c2f702be21ec17a8058800f01fc0108063000d008604480b300de000c19a803b00422cb201dc06f005e0014027803b035a346403b815902dd00ee002802f02be02240018335009600ec7cf862f0c5a3e8402e8fa280770014017815f0112000c19a804b007618bc316805f09563aac02e8ea880bf3e447c9805d8ada005a010c331156a09a406280ba800f00bc2258005004200f40034021800a0274038805c800f00140b0800700be3dd2003c007004200de02880fb0055001e0b0802f0896024c01b804f0f22127c46a847102ae00742b58007044e111a01bc15f006e0bd443d8077164d00de0ce81610112014401587bd01620b4415b8aad16362c743b69055158100be0028161006e0194016802e80773e3c2558ea6806f00bc044840b0802057c0018099066900be02d808900060cd40028f971f3205047c582f702be3e742568084800b02240418005006e01a40174037894603540af805b0131001625180d5081e00140af8098800b057c2068067006e103c04d84a301aa0244241804f014210c407d80050076029a048cf8109563a7a034c0890166103408c856700ee16e482f8015066a057c0254037811202cc68b8069081a04642b381d100ee16e482f833502be00da034c08900d2020e001833480d300bc203809b1f0a3dd4059815f1d4a012c07b850d047e3e92017c44b005e000c06a406782c2398c0b08e5d0112045c203816100060cd40af88ba807b030c0b08403007a396c73281e31ca100f6061816100be019c7c3803d0906029a033c22303c63caa032cf971f063e641118e6080bf3dbc7bb82231cb501665368159188d006e437801b199500562c9801480ab017c6ae4051809e016c2174045811e02d402690cd0a6a14c41be847a803f007c02240498b1e005200fc049028e007a024cd850282362a022cf9f1b1205347c6404380fe039201ac04500b100be07180de8053002403f80278082013c05d842f00da3d8c2b1811d00ad002606680e1019a00246d081291b590026066813f02a63f3a001c00900aa01bc00180291e9e002402a815f00de1534017840b00860dfc0008027005200d4001811902c2128c7a88e551d9634146fb8198804f25ac05f802680530154004806f008e00a4251815f00aa0024037854d0232000c265840b000201247b48e971ece3d6c2a780670afe18bc0be87d110360682024c0491eba3a6402885850dc63daa028c1c7143d01262bf81990fd61f7c70a881b02fa019c74a8e9b0c5e153c0d0403582be002402a806f0006153408c8f410012015403780031e76057c02a803508160004001840b1d1e3cf47a1806702b500d6001805502be0024037854d02323cfc79d81411e81000e001858d00d200d425181c3005f0154004806f008e00a2001c055001201bc02380030053111405d4003800600d402a815f001201bc2a6811900860584251840b06fe00040148eb71d7216040f1854f005e0662014c09f0816) (ReplayFast.packedGroup 4 0xfe0024001804f00ee001c00585c70f6a1d6401f80010ede004c0588ac101163262000c0090006003400585c70f6a00fc3db87210eb21ecc80f800706e201dc02d83550bb20004010833504d232d406280110036049c04b8ac10c0618c42cd800f000a030c21686e300a9003e2ff85fd00463262005c3310005001e0018331001a003c00480030b8e1edc390873f009e008400980b1002e031404b86030c6a016c03b80bb002a009c00c8025003e1ed43ac87b3203e001c1aa801d043e05c40b684dd09be05e40c9800b0ed605fc11e40218b8e1edc390805b06e217640008633066a180c13480c5012d00760048003001a171c3da803f0f6e1cfc3ac87b306aa01dc010801d01162e6a010d01f001e05c40b6801909ba391a004c077000e2adc0018331001a00a40458b11007e00843da8ac306f2044c0044029800601dc19881b506f21ed401f808b162100560598014801f056400740258102003a010cbb7001d007e063800e803b02e4007401b81d2003a00cc0f5001d005e078800e802303ac007400d80ee02cc006808b19550036059800301a22c32001c089000602cc03b8c6e80070224045800300ee2bca001c00300ee31ca001c0110006016c2dc8025011e02c4324875f109a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32360 : (runProg 6 (evenMask 217) (s32360,get4 s32360 0) p32360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h72 h76 h80 h83 h92 h102 h103 h108 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s32360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7820 u108 108),(R u1 Z3 1)⟩,⟨(R (R Z1039 u83 83) u92 92),Z4714,(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1848,Z5613,Z1848,Z1848⟩,⟨Z2782,Z7085,Z2782,Z2782⟩⟩,⟨⟨Z154,(R Z4028 u72 72),Z154,Z154⟩,⟨Z1231,(R Z4862 u72 72),Z1231,Z1231⟩,⟨Z2150,(R Z5780 u60 60),Z2150,Z2150⟩,⟨Z2985,Z7312,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z441 65),Z4332,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,Z5299,Z1424,Z1424⟩,⟨(R u109 Z2361 109),(R Z6410 u83 83),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3305 128),Z7525,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4525,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5488,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2579 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R Z7643 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R Z4789 u72 72),Z1101,Z1101⟩,⟨(R u102 Z1963 102),(R Z5650 u60 60),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R Z7105 u83 83),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4198,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1267 29),(R Z4896 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2188 u108 108),Z5858,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7334 u24 24),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u76 Z501 76),Z4382,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),Z5353,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6486 u24 24),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3335,(R Z7548 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z904,Z4547,Z904,Z904⟩,⟨(R Z1737 u38 38),Z5515,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2649 u60 60),(R Z6841 u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3585,(R (R Z7668 u24 24) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R Z4814 u72 72),Z1135,Z1135⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),Z5698,(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨(R u128 Z2874 128),(R Z7204 u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u102 Z292 102),Z4236,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨Z2231,Z6010,Z2231,Z2231⟩,⟨(R u127 Z3044 127),Z7386,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u76 Z543 76),Z4430,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1527 93),Z5406,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6578,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3397,(R (R Z7582 u83 83) u92 92),Z3397,Z3397⟩⟩,⟨⟨Z933,Z4652,Z933,Z933⟩,⟨(R Z1791 u39 39),(R Z5539 u60 60),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2675,Z6887,Z2675,Z2675⟩,⟨Z3633,(R (R Z7705 u92 92) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3994 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),(R Z4836 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z2067 102),Z5738,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u113 Z2927 113),(R Z7230 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4287,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨(R u45 Z2304 45),(R Z6242 u83 83),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3209 u125 125),(R Z7506 u24 24),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4476,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1582 93),Z5439,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),(R Z6736 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,(R Z7608 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z997,(R Z4682 u60 60),Z997,Z997⟩,⟨Z1826,(R Z5578 u60 60),Z1826,Z1826⟩,⟨(R Z2757 u38 38),(R Z6974 u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3694,(R Z7751 u108 108),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3764,Z7844,(R u1 Z10 1)⟩,⟨(R u29 Z1044 29),(R Z4724 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5633,Z1856,Z1856⟩,⟨(R Z2809 u63 63),Z7089,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z164,(R Z4036 u72 72),Z164,Z164⟩,⟨Z1238,(R Z4866 u72 72),Z1238,Z1238⟩,⟨Z2157,Z5838,Z2157,Z2157⟩,⟨Z2989,Z7317,Z2989,Z2989⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨(R u29 Z1470 29),(R Z5304 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),(R Z6426 u83 83),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3316 128),(R Z7532 u108 108),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4529,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1659,Z5494,Z1659,Z1659⟩,⟨(R u49 Z2589 49),(R (R Z6822 u24 24) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3525,(R Z7649 u24 24),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1116 u24 24),(R (R Z4796 u60 60) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 Z1967 102),Z5658,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2841,(R Z7110 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z221 65),Z4204,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5193,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z5866 u60 60),Z2197,Z2197⟩,⟨Z3028,(R Z7338 u24 24),Z3028,Z3028⟩⟩,⟨⟨Z524,Z4402,Z524,Z524⟩,⟨(R (R u93 Z1499 93) u125 125),Z5367,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2494 49),(R Z6502 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3347,(R (R (R Z7567 u24 24) u83 83) u92 92),Z3347,Z3347⟩⟩,⟨⟨Z920,Z4564,Z920,Z920⟩,⟨(R u102 Z1755 102),Z5519,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2653 u60 60),Z6846,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3593,(R Z7679 u24 24),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,(R Z4821 u72 72),Z1142,Z1142⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z5703,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨Z2878,(R Z7208 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z303,(R Z4244 u60 60),Z303,Z303⟩,⟨Z1353,Z5224,Z1353,Z1353⟩,⟨(R (R Z2238 u108 108) u111 111),Z6082,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u128 Z3083 128),(R Z7491 u83 83),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u76 Z547 76),Z4446,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1533 93),Z5418,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6610,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R Z7589 u83 83),Z3413,Z3413⟩⟩,⟨⟨Z944,Z4657,Z944,Z944⟩,⟨Z1800,Z5547,Z1800,Z1800⟩,⟨Z2679,(R Z6920 u24 24),Z2679,Z2679⟩,⟨Z3642,(R Z7720 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4002 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1177,(R Z4844 u72 72),Z1177,Z1177⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨(R Z2942 u125 125),(R Z7239 u92 92),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z357,Z4295,Z357,Z357⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨(R u109 Z2324 109),(R Z6350 u83 83),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7510 u24 24),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4491,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5449,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2552 113),Z6796,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R (R Z7613 u83 83) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1004,Z4687,Z1004,Z1004⟩,⟨Z1830,(R Z5584 u60 60),Z1830,Z1830⟩,⟨(R u102 Z2768 102),(R Z6994 u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3718,Z7770,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z4773 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z5638,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2819 103),(R Z7097 u83 83),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4040 u60 60) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1248 u72 72),(R (R Z4886 u60 60) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2171,(R Z5844 u60 60),Z2171,Z2171⟩,⟨Z2993,(R Z7322 u83 83),Z2993,Z2993⟩⟩,⟨⟨(R u14 Z476 14),(R Z4359 u60 60),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1477 29),(R Z5310 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2456 u64 64),(R Z6454 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3320,Z7537,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5499,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6829 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3533,(R Z7655 u24 24),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3852,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1121 u24 24),(R Z4802 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5666,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7121 u92 92) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨Z1307,Z5198,Z1307,Z1307⟩,⟨Z2208,(R Z5978 u83 83),Z2208,Z2208⟩,⟨(R u127 Z3032 127),(R (R Z7346 u92 92) u108 108),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z532,(R Z4411 u60 60),Z532,Z532⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5371,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2506 113),(R Z6526 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R (R (R Z7571 u24 24) u83 83) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z924,Z4576,Z924,Z924⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨Z2667,Z6851,Z2667,Z2667⟩,⟨Z3613,(R Z7689 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3895 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z4826 u72 72),Z1146,Z1146⟩,⟨Z2049,Z5712,Z2049,Z2049⟩,⟨(R u128 Z2883 128),(R (R Z7215 u24 24) u83 83),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z317,Z4254,Z317,Z317⟩,⟨(R Z1357 u92 92),(R Z5232 u60 60),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2247,(R Z6126 u92 92),Z2247,Z2247⟩,⟨Z3158,(R Z7495 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z554,Z4456,Z554,Z554⟩,⟨(R u29 Z1554 29),Z5425,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6674,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3427,(R Z7599 u83 83),Z3427,Z3427⟩⟩,⟨⟨Z957,(R Z4663 u60 60),Z957,Z957⟩,⟨Z1818,Z5568,Z1818,Z1818⟩,⟨(R u49 Z2688 49),Z6949,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3649,Z7735,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4011 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u83 83),(R Z4849 u72 72),(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u109 Z2115 109),Z5748,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2964,Z7259,Z2964,Z2964⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4306,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1408 u83 83) u92 92),Z5264,(R (R Z1408 u83 83) u92 92),(R (R Z1408 u83 83) u92 92)⟩,⟨(R u45 Z2332 45),Z6362,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R (R Z7515 u92 92) u108 108),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4498,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z6800,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,(R (R Z7634 u24 24) u92 92),Z3493,Z3493⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4699 u60 60),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨Z2773,Z7039,Z2773,Z2773⟩,⟨Z3730,(R Z7780 u108 108),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z4780 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),(R Z5644 u60 60),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2823 103),(R Z7101 u83 83),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z183,Z4190,Z183,Z183⟩,⟨(R Z1253 u72 72),(R (R Z4891 u60 60) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2183 u108 108),(R Z5850 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R Z7326 u83 83),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z488 76),Z4372,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1486 93),(R Z5337 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6470 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,Z7542,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4542 u60 60),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R Z6833 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3572,(R Z7661 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R Z4808 u72 72),Z1127,Z1127⟩,⟨(R u103 Z2009 103),Z5688,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u128 Z2868 128),Z7174,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u14 Z261 14),Z4227,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨Z2212,Z5994,Z2212,Z2212⟩,⟨(R u127 Z3038 127),Z7365,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z537 u12 12),Z4422,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1507 29),(R Z5379 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),Z6546,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R (R Z7578 u83 83) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z929,Z4584,Z929,Z929⟩,⟨(R Z1786 u39 39),Z5535,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2671,(R Z6864 u108 108),Z2671,Z2671⟩,⟨Z3618,(R (R Z7698 u92 92) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3947,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,(R Z4832 u72 72),Z1161,Z1161⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5733,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2889,(R (R Z7220 u83 83) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u103 Z341 103),Z4270,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1362,Z5242,Z1362,Z1362⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6186 u24 24),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3183,(R Z7502 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z564,Z4463,Z564,Z564⟩,⟨(R u29 Z1565 29),Z5429,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6715,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R Z7603 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z989,Z4668,Z989,Z989⟩,⟨Z1822,Z5573,Z1822,Z1822⟩,⟨Z2734,Z6953,Z2734,Z2734⟩,⟨Z3665,Z7746,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4023 u72 72),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1199 u83 83),(R Z4855 u72 72),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u109 Z2128 109),Z5770,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,(R Z7308 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z420 1),Z4322,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1412 u83 83),Z5272,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6378,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z7520 u92 92),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4507,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5461 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R Z6808 u83 83),Z2575,Z2575⟩,⟨Z3500,(R (R Z7638 u24 24) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z1034,Z4704,Z1034,Z1034⟩,⟨Z1838,(R Z5605 u60 60),Z1838,Z1838⟩,⟨(R u102 Z2777 102),(R Z7056 u24 24),(R u102 Z2777 102),(R u102 Z2777 102)⟩,⟨Z3739,(R Z7800 u108 108),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R Z7821 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z1040 u83 83) u92 92),Z4715,(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨Z1850,(R Z5614 u60 60),Z1850,Z1850⟩,⟨Z2787,Z7086,Z2787,Z2787⟩⟩,⟨⟨Z160,(R Z4030 u72 72),Z160,Z160⟩,⟨Z1232,(R Z4863 u72 72),Z1232,Z1232⟩,⟨Z2151,Z5781,Z2151,Z2151⟩,⟨Z2986,(R Z7313 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),Z4342,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5300 u60 60),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6414 u83 83),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u128 Z3307 128),Z7527,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R Z776 u111 111),Z4526,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u80 Z1646 80),Z5489,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2586 49),(R Z6819 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3512,(R Z7644 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z4792 u72 72),Z1105,Z1105⟩,⟨(R u102 Z1964 102),Z5653,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2831 127),(R (R Z7107 u24 24) u92 92),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4199,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1281 93),(R (R Z4898 u60 60) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z5860 u60 60),Z2189,Z2189⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7335 u24 24),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z505,Z4384,Z505,Z505⟩,⟨(R u93 Z1493 93),Z5357,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z6494 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R Z7550 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z905,Z4548,Z905,Z905⟩,⟨(R u102 Z1749 102),Z5516,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2650 u60 60),Z6842,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3586,(R (R Z7669 u24 24) u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,(R Z4815 u72 72),Z1136,Z1136⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R Z5699 u60 60),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨(R u128 Z2875 128),Z7205,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4239,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1342,(R Z5219 u60 60),Z1342,Z1342⟩,⟨Z2235,(R Z6050 u83 83),Z2235,Z2235⟩,⟨Z3049,Z7390,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z544 76),Z4432,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1528 93),Z5408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6582,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,(R (R Z7583 u83 83) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z934,Z4654,Z934,Z934⟩,⟨(R u103 Z1796 103),Z5540,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2676,(R Z6889 u24 24),Z2676,Z2676⟩,⟨Z3637,(R Z7706 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3998 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1171 u24 24),(R Z4838 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 Z2068 102),Z5739,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u113 Z2933 113),(R (R Z7231 u24 24) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4288,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1370,Z5252,Z1370,Z1370⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6246 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7507 u24 24),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4486,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5440 u60 60),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2549 113),(R Z6793 u83 83),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,(R Z7609 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z998,(R Z4683 u60 60),Z998,Z998⟩,⟨Z1827,Z5579,Z1827,Z1827⟩,⟨(R Z2759 u38 38),(R (R Z6975 u24 24) u108 108),(R Z2759 u38 38),(R Z2759 u38 38)⟩,⟨Z3710,(R Z7752 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3765,Z7846,(R u1 Z11 1)⟩,⟨(R u29 Z1056 29),(R Z4769 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,Z5634,Z1857,Z1857⟩,⟨(R Z2810 u39 39),Z7093,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4037 u60 60) u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1240,(R Z4883 u72 72),Z1240,Z1240⟩,⟨Z2159,Z5839,Z2159,Z2159⟩,⟨Z2990,Z7318,Z2990,Z2990⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨(R u29 Z1472 29),Z5305,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,(R Z6430 u83 83),Z2435,Z2435⟩,⟨Z3317,Z7533,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4530,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5495,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6823 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3527,(R Z7652 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R Z1117 u24 24),(R Z4799 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1968 102),Z5659,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2843,(R (R Z7111 u24 24) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z226 65),Z4207,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5194,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R Z5869 u60 60),Z2198,Z2198⟩,⟨Z3029,(R Z7339 u24 24),Z3029,Z3029⟩⟩,⟨⟨Z525,Z4403,Z525,Z525⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨(R u49 Z2497 49),(R (R Z6506 u92 92) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,(R (R Z7568 u24 24) u83 83),Z3351,Z3351⟩⟩,⟨⟨Z921,Z4565,Z921,Z921⟩,⟨(R u102 Z1756 102),Z5522,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2654 u60 60),Z6848,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3594,(R Z7680 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,(R Z4822 u72 72),Z1143,Z1143⟩,⟨Z2030,(R Z5705 u60 60),Z2030,Z2030⟩,⟨Z2879,Z7209,Z2879,Z2879⟩⟩,⟨⟨Z306,Z4246,Z306,Z306⟩,⟨(R Z1354 u92 92),Z5225,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6115,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u128 Z3089 128),(R Z7492 u83 83),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u76 Z548 76),Z4450,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1535 93),Z5419,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R Z6630 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,(R (R Z7590 u83 83) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z953,Z4659,Z953,Z953⟩,⟨(R u103 Z1808 103),(R Z5548 u60 60),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2680,(R Z6946 u83 83),Z2680,Z2680⟩,⟨Z3644,(R Z7725 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z113,(R Z4003 u72 72),Z113,Z113⟩,⟨Z1182,(R Z4845 u72 72),Z1182,Z1182⟩,⟨(R u45 Z2084 45),(R Z5744 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R (R Z7241 u92 92) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z360,Z4296,Z360,Z360⟩,⟨Z1382,Z5261,Z1382,Z1382⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R Z6354 u24 24),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,⟨(R u128 (R u127 Z3291 127) 128),(R Z7512 u92 92),(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u14 Z688 14),Z4492,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1593 93),(R Z5451 u60 60),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6797,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R Z7619 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z1005,Z4688,Z1005,Z1005⟩,⟨Z1831,Z5591,Z1831,Z1831⟩,⟨Z2769,(R Z7002 u108 108),Z2769,Z2769⟩,⟨Z3725,(R Z7776 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R Z4774 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z5639,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2820,(R Z7098 u83 83),Z2820,Z2820⟩⟩,⟨⟨(R u76 Z176 76),(R Z4041 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1250 u72 72),(R Z4887 u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2179,Z5845,Z2179,Z2179⟩,⟨Z2994,(R Z7323 u83 83),Z2994,Z2994⟩⟩,⟨⟨(R u14 Z477 14),(R Z4360 u60 60),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5322,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2457 u16 16),(R Z6458 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,(R Z7539 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4536,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5500 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6830 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R Z7656 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1122,(R Z4803 u72 72),Z1122,Z1122⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5667,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7129,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z249 14),Z4215,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1315,Z5203,Z1315,Z1315⟩,⟨Z2209,(R Z5982 u24 24),Z2209,Z2209⟩,⟨Z3034,(R Z7355 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R Z533 u12 12),(R Z4412 u60 60),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1504 29),Z5375,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z6534,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,(R (R Z7572 u24 24) u83 83),Z3359,Z3359⟩⟩,⟨⟨Z925,(R Z4579 u60 60),Z925,Z925⟩,⟨Z1773,(R Z5529 u60 60),Z1773,Z1773⟩,⟨Z2668,(R Z6856 u108 108),Z2668,Z2668⟩,⟨Z3614,(R (R Z7690 u92 92) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,(R Z4827 u72 72),Z1147,Z1147⟩,⟨Z2050,(R Z5714 u60 60),Z2050,Z2050⟩,⟨(R u128 Z2884 128),(R (R Z7216 u83 83) u92 92),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z321,Z4258,Z321,Z321⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨Z2253,Z6150,Z2253,Z2253⟩,⟨(R Z3180 u64 64),(R Z7498 u83 83),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z555,(R Z4458 u60 60),Z555,Z555⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6678,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3428,(R Z7600 u83 83),Z3428,Z3428⟩⟩,⟨⟨Z959,(R Z4664 u60 60),Z959,Z959⟩,⟨Z1819,(R Z5569 u60 60),Z1819,Z1819⟩,⟨(R u113 Z2708 113),Z6950,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3651,Z7736,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4012 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u83 83),(R Z4852 u72 72),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u109 Z2116 109),(R Z5750 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R Z7272 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4308,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),(R Z5265 u60 60),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6366,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 (R u127 Z3295 127) 128),(R Z7516 u92 92),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z724,Z4500,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z5458,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R (R Z7635 u24 24) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z1027,(R Z4700 u60 60),Z1027,Z1027⟩,⟨Z1835,Z5602,Z1835,Z1835⟩,⟨(R u102 Z2774 102),(R Z7040 u83 83),(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3732,Z7785,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),(R (R Z4781 u60 60) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5645,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7102 u83 83),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u76 Z187 76),Z4192,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1254,(R Z4892 u72 72),Z1254,Z1254⟩,⟨(R Z2184 u108 108),(R Z5854 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,(R Z7327 u83 83),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z489 76),Z4374,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1487 93),Z5341,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6474 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3327,Z7543,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4543 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1734 u38 38),(R Z5506 u60 60),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2628,(R Z6836 u92 92),Z2628,Z2628⟩,⟨Z3575,(R Z7664 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,(R (R Z4810 u60 60) u72 72),Z1132,Z1132⟩,⟨(R u103 Z2010 103),(R Z5690 u60 60),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u128 Z2871 128),(R Z7176 u24 24),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u14 Z264 14),Z4228,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1323,Z5211,Z1323,Z1323⟩,⟨Z2215,Z5998,Z2215,Z2215⟩,⟨Z3041,(R Z7370 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z539 76),Z4425,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5398,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2511 113),Z6550,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R (R Z7579 u83 83) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z930,Z4649,Z930,Z930⟩,⟨(R Z1787 u39 39),Z5536,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2672,(R Z6866 u108 108),Z2672,Z2672⟩,⟨Z3619,(R Z7699 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R Z4833 u72 72),Z1165,Z1165⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5734,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2893,(R (R Z7227 u24 24) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z342 103),Z4274,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1363,Z5243,Z1363,Z1363⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6190 u92 92),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u128 Z3195 128),(R Z7503 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4464,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1567 29),Z5431,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R Z6719 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,(R (R Z7605 u83 83) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z991,Z4676,Z991,Z991⟩,⟨Z1823,(R Z5574 u60 60),Z1823,Z1823⟩,⟨Z2736,Z6957,Z2736,Z2736⟩,⟨Z3668,(R Z7748 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u72 72),Z141,Z141⟩,⟨(R Z1200 u83 83),(R (R Z4856 u60 60) u72 72),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2133,Z5772,Z2133,Z2133⟩,⟨Z2979,(R Z7309 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R Z429 u13 13),Z4325,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1414,Z5273,Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z6382,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7522,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4508,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5462,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z6811 u83 83) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R (R Z7639 u24 24) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1036 u83 83) u92 92),(R Z4710 u60 60),(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨Z1844,Z5606,Z1844,Z1844⟩,⟨Z2778,(R Z7082 u83 83),Z2778,Z2778⟩,⟨Z3741,Z7810,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7825 u108 108),(R u1 Z5 1)⟩,⟨(R Z1041 u92 92),(R Z4722 u60 60),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1851,Z5615,Z1851,Z1851⟩,⟨Z2791,Z7087,Z2791,Z2791⟩⟩,⟨⟨(R Z162 u12 12),(R Z4031 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1234,(R Z4864 u72 72),Z1234,Z1234⟩,⟨Z2152,(R Z5783 u60 60),Z2152,Z2152⟩,⟨Z2987,Z7314,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),Z4344,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5301,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2383 45),(R Z6418 u83 83),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3308 128),Z7529,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4527,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5490,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2587 49),(R Z6820 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3521,(R (R Z7645 u24 24) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R Z4794 u72 72),Z1112,Z1112⟩,⟨(R u102 Z1965 102),Z5656,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7108 u24 24),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4202,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1286 93),(R Z4899 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2191,(R Z5863 u60 60),Z2191,Z2191⟩,⟨(R Z3023 u60 60),(R (R Z7336 u24 24) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4394,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1494 93),Z5358,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),(R Z6498 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3339,Z7555,Z3339,Z3339⟩⟩,⟨⟨Z906,Z4562,Z906,Z906⟩,⟨(R u102 Z1750 102),Z5517,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2651,Z6843,Z2651,Z2651⟩,⟨Z3589,(R (R Z7670 u24 24) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z4819 u72 72),Z1137,Z1137⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5700,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2876,Z7206,Z2876,Z2876⟩⟩,⟨⟨Z300,(R Z4242 u60 60),Z300,Z300⟩,⟨Z1350,Z5220,Z1350,Z1350⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6054 u24 24),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u128 Z3079 128),(R (R Z7489 u24 24) u83 83),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u76 Z545 76),Z4442,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1530 93),(R Z5409 u60 60),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R Z6602 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3405,(R (R Z7585 u83 83) u92 92),Z3405,Z3405⟩⟩,⟨⟨Z941,Z4655,Z941,Z941⟩,⟨(R u103 Z1797 103),Z5545,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2677,Z6903,Z2677,Z2677⟩,⟨Z3639,(R (R Z7712 u92 92) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4000 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R Z4839 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z2070 102),(R Z5740 u60 60),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2934 113),(R Z7232 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4290,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1374,Z5253,Z1374,Z1374⟩,⟨(R u109 Z2314 109),(R Z6250 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7508 u24 24),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4487,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R Z6794 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,(R Z7610 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z999,(R Z4684 u60 60),Z999,Z999⟩,⟨Z1828,(R Z5581 u60 60),Z1828,Z1828⟩,⟨(R u102 Z2763 102),(R (R Z6985 u92 92) u108 108),(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3715,Z7761,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),(R Z4771 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R Z5635 u60 60),Z1860,Z1860⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7095 u24 24) u83 83),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4038 u60 60) u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1242,(R Z4884 u72 72),Z1242,Z1242⟩,⟨Z2161,Z5841,Z2161,Z2161⟩,⟨Z2991,(R (R Z7320 u24 24) u83 83),Z2991,Z2991⟩⟩,⟨⟨(R u14 Z465 14),Z4354,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1474 29),(R Z5307 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2440,(R (R Z6450 u24 24) u92 92),Z2440,Z2440⟩,⟨Z3318,Z7534,Z3318,Z3318⟩⟩,⟨⟨Z830,Z4531,Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5496 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6825 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3528,(R (R Z7653 u24 24) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1118 u24 24),(R Z4800 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u102 Z1969 102),(R Z5660 u60 60),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2846,(R Z7112 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z232 65),Z4210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z5195,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z5935,Z2199,Z2199⟩,⟨(R u127 Z3030 127),(R Z7341 u24 24),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z529,Z4404,Z529,Z529⟩,⟨(R u29 Z1501 29),Z5369,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2502 49),(R Z6510 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3352,(R (R Z7569 u24 24) u83 83),Z3352,Z3352⟩⟩,⟨⟨Z922,Z4568,Z922,Z922⟩,⟨(R u102 Z1757 102),Z5526,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2664,(R Z6849 u108 108),Z2664,Z2664⟩,⟨Z3595,(R Z7685 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R (R Z4823 u60 60) u72 72),Z1144,Z1144⟩,⟨Z2047,Z5710,Z2047,Z2047⟩,⟨(R u128 Z2880 128),Z7212,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z308,Z4247,Z308,Z308⟩,⟨(R Z1355 u92 92),Z5229,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2243,(R Z6118 u83 83),Z2243,Z2243⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7493 u83 83),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z550,Z4451,Z550,Z550⟩,⟨(R Z1552 u78 78),Z5420,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2522,(R Z6634 u108 108),Z2522,Z2522⟩,⟨Z3422,(R Z7597 u83 83),Z3422,Z3422⟩⟩,⟨⟨Z954,Z4660,Z954,Z954⟩,⟨(R u103 Z1809 103),Z5566,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),(R Z6947 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3645,Z7733,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4006 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,(R (R Z4846 u60 60) u72 72),Z1184,Z1184⟩,⟨(R u45 Z2096 45),Z5745,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2952,(R Z7250 u108 108),Z2952,Z2952⟩⟩,⟨⟨Z366,Z4298,Z366,Z366⟩,⟨Z1383,Z5262,Z1383,Z1383⟩,⟨Z2329,(R Z6358 u92 92),Z2329,Z2329⟩,⟨(R u128 (R u127 Z3292 127) 128),(R Z7513 u92 92),(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4494,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5452,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2554 113),Z6798,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7625 u83 83),Z3489,Z3489⟩⟩,⟨⟨Z1009,Z4694,Z1009,Z1009⟩,⟨Z1832,Z5593,Z1832,Z1832⟩,⟨(R u102 Z2770 102),(R Z7016 u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3726,(R Z7777 u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z4777 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u108 108),Z5641,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z7099 u83 83),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4042 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1251 u72 72),(R Z4889 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2180,(R Z5847 u60 60),Z2180,Z2180⟩,⟨Z2995,(R Z7324 u83 83),Z2995,Z2995⟩⟩,⟨⟨(R u14 Z478 14),Z4361,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1484 93),Z5330,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6462 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3323,Z7540,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4538,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6831 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3538,(R Z7658 u24 24),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R Z4806 u72 72),Z1124,Z1124⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5670,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7130 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z255 14),Z4216,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1317,Z5204,Z1317,Z1317⟩,⟨Z2210,(R Z5986 u92 92),Z2210,Z2210⟩,⟨Z3035,(R Z7363 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R Z534 u12 12),Z4414,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1505 29),Z5377,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z6538,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,(R (R Z7574 u24 24) u83 83),Z3372,Z3372⟩⟩,⟨⟨Z926,(R Z4580 u60 60),Z926,Z926⟩,⟨Z1774,Z5530,Z1774,Z1774⟩,⟨Z2669,Z6857,Z2669,Z2669⟩,⟨Z3615,(R Z7691 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,⟨Z1148,(R Z4828 u72 72),Z1148,Z1148⟩,⟨(R (R Z2051 u38 38) u39 39),Z5715,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2885,(R Z7218 u83 83),Z2885,Z2885⟩⟩,⟨⟨(R Z323 u39 39),Z4262,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1359 u92 92),Z5236,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2264 u12 12),Z6178,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3181 u64 64),(R Z7499 u83 83),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z557,(R Z4459 u60 60),Z557,Z557⟩,⟨(R u29 Z1556 29),Z5427,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6682,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3430,(R Z7601 u83 83),Z3430,Z3430⟩⟩,⟨⟨Z960,Z4666,Z960,Z960⟩,⟨Z1820,Z5570,Z1820,Z1820⟩,⟨(R u113 Z2720 113),Z6951,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3656,(R Z7741 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4021 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u83 83),(R Z4853 u72 72),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u109 Z2121 109),Z5768,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2975,Z7285,Z2975,Z2975⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4314,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1410 u83 83) u92 92),Z5266,(R (R Z1410 u83 83) u92 92),(R (R Z1410 u83 83) u92 92)⟩,⟨(R u45 Z2335 45),Z6370,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z7517 u92 92),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4502 u60 60),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5459,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6806 u24 24) u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,(R (R (R Z7636 u24 24) u92 92) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z1028,Z4702,Z1028,Z1028⟩,⟨Z1836,Z5603,Z1836,Z1836⟩,⟨Z2775,Z7054,Z2775,Z2775⟩,⟨Z3733,Z7789,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,(R Z4782 u72 72),Z1091,Z1091⟩,⟨(R u102 Z1961 102),(R Z5647 u60 60),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2828 127),(R Z7103 u83 83),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z190 u72 72),Z4194,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4894 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u108 108),Z5855,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,(R (R Z7332 u24 24) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z499 76),Z4378,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5345,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2476 80),(R Z6478 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,Z7544,Z3328,Z3328⟩⟩,⟨⟨Z883,Z4545,Z883,Z883⟩,⟨(R Z1735 u38 38),Z5509,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2634,Z6839,Z2634,Z2634⟩,⟨Z3581,(R Z7665 u24 24),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,(R Z4811 u72 72),Z1133,Z1133⟩,⟨(R u103 Z2013 103),Z5694,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2872,(R Z7202 u83 83),Z2872,Z2872⟩⟩,⟨⟨(R Z270 u38 38),Z4231,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1327,Z5212,Z1327,Z1327⟩,⟨Z2229,(R Z6002 u108 108),Z2229,Z2229⟩,⟨(R u127 Z3042 127),(R Z7377 u108 108),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u76 Z541 76),Z4426,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),(R Z5400 u60 60),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z6570,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3393,(R (R Z7580 u83 83) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z931,Z4650,Z931,Z931⟩,⟨(R Z1788 u39 39),Z5537,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2673,(R Z6867 u108 108),Z2673,Z2673⟩,⟨Z3620,(R Z7700 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3989 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1166,(R Z4834 u72 72),Z1166,Z1166⟩,⟨(R u103 Z2061 103),(R Z5735 u60 60),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u49 Z2895 49),(R Z7228 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z343,Z4276,Z343,Z343⟩,⟨Z1366,(R Z5244 u60 60),Z1366,Z1366⟩,⟨(R u45 Z2297 45),Z6214,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3197 128),(R Z7504 u24 24),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4470,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R Z6724 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,(R Z7606 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z992,Z4679,Z992,Z992⟩,⟨Z1824,Z5575,Z1824,Z1824⟩,⟨Z2745,(R (R Z6959 u24 24) u83 83),Z2745,Z2745⟩,⟨Z3689,(R Z7749 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z147,(R Z4025 u72 72),Z147,Z147⟩,⟨Z1228,(R Z4857 u72 72),Z1228,Z1228⟩,⟨Z2136,Z5775,Z2136,Z2136⟩,⟨Z2982,Z7310,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,(R Z5274 u60 60),Z1415,Z1415⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6402 u24 24) u83 83),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u128 Z3303 128),Z7523,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4514,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5468,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6812 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3503,(R (R Z7640 u24 24) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1037 u83 83) u92 92),(R Z4711 u60 60),(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨(R u102 Z2779 102),(R Z7083 u24 24),(R u102 Z2779 102),(R u102 Z2779 102)⟩,⟨Z3756,(R Z7818 u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,Z7835,(R u1 Z9 1)⟩,⟨Z1042,(R Z4723 u60 60),Z1042,Z1042⟩,⟨Z1854,Z5632,Z1854,Z1854⟩,⟨Z2794,(R Z7088 u108 108),Z2794,Z2794⟩⟩,⟨⟨(R Z163 u12 12),(R Z4032 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1236,(R (R Z4865 u60 60) u72 72),Z1236,Z1236⟩,⟨Z2156,(R Z5786 u60 60),Z2156,Z2156⟩,⟨Z2988,Z7315,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),Z4347,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1468 29),Z5303,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),(R (R Z6422 u83 83) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3309 128),Z7531,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4528,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5491 u60 60),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2588 49),(R Z6821 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3524,(R Z7646 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z4795 u72 72),Z1114,Z1114⟩,⟨(R u102 Z1966 102),Z5657,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2840,(R Z7109 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z207 1),Z4203,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1287 93),(R (R Z4901 u60 60) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2193,Z5864,Z2193,Z2193⟩,⟨(R u127 Z3026 127),(R Z7337 u24 24),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨(R u93 Z1496 93),(R Z5360 u60 60),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),(R Z6499 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3341,Z7559,Z3341,Z3341⟩⟩,⟨⟨Z907,Z4563,Z907,Z907⟩,⟨(R u102 Z1751 102),(R Z5518 u60 60),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2652 u60 60),Z6845,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3591,(R (R Z7671 u24 24) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R Z4820 u72 72),Z1140,Z1140⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R Z5702 u60 60),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨(R u128 Z2877 128),Z7207,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z302,(R Z4243 u60 60),Z302,Z302⟩,⟨Z1351,Z5222,Z1351,Z1351⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6058 u92 92),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3080,(R (R Z7490 u83 83) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z546 76),Z4444,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1531 93),Z5410,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6606,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R Z7588 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z943,Z4656,Z943,Z943⟩,⟨(R u103 Z1798 103),Z5546,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2678,Z6918,Z2678,Z2678⟩,⟨Z3641,(R (R Z7715 u92 92) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4001 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1173 u24 24),(R Z4843 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2073,Z5741,Z2073,Z2073⟩,⟨(R u113 Z2939 113),(R Z7235 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z354,Z4294,Z354,Z354⟩,⟨Z1380,(R Z5255 u60 60),Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z6274,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7509 u24 24),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4490,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5443,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),(R Z6795 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R (R Z7612 u83 83) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1003,Z4686,Z1003,Z1003⟩,⟨Z1829,Z5582,Z1829,Z1829⟩,⟨Z2764,Z6992,Z2764,Z2764⟩,⟨Z3716,(R Z7769 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,(R Z4772 u72 72),Z1065,Z1065⟩,⟨Z1863,Z5636,Z1863,Z1863⟩,⟨(R u103 Z2816 103),(R (R Z7096 u83 83) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4039 u60 60) u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1245,(R Z4885 u72 72),Z1245,Z1245⟩,⟨Z2170,Z5843,Z2170,Z2170⟩,⟨Z2992,(R (R Z7321 u83 83) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z466 14),(R Z4358 u60 60),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1476 29),Z5308,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2446,(R (R Z6451 u24 24) u92 92),Z2446,Z2446⟩,⟨Z3319,Z7536,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6826 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3531,(R Z7654 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1119 u24 24),(R Z4801 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5665,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2852,(R Z7115 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R Z244 u101 101),Z4211,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1304,Z5197,Z1304,Z1304⟩,⟨Z2205,Z5974,Z2205,Z2205⟩,⟨(R u127 Z3031 127),(R Z7344 u92 92),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z531,(R Z4409 u60 60),Z531,Z531⟩,⟨(R u29 Z1502 29),(R Z5370 u60 60),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R Z6514 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3355,(R (R Z7570 u24 24) u83 83),Z3355,Z3355⟩⟩,⟨⟨Z923,Z4572,Z923,Z923⟩,⟨Z1762,Z5527,Z1762,Z1762⟩,⟨Z2666,Z6850,Z2666,Z2666⟩,⟨Z3596,(R Z7688 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,(R Z4824 u72 72),Z1145,Z1145⟩,⟨Z2048,Z5711,Z2048,Z2048⟩,⟨(R u128 Z2881 128),Z7213,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z314,Z4248,Z314,Z314⟩,⟨(R Z1356 u92 92),Z5230,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2244,(R Z6122 u24 24),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7494 u83 83) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z551,Z4452,Z551,Z551⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3424,(R (R Z7598 u83 83) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z955,(R Z4662 u60 60),Z955,Z955⟩,⟨Z1815,Z5567,Z1815,Z1815⟩,⟨(R u49 Z2687 49),(R Z6948 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3647,(R Z7734 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4010 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R Z4847 u72 72),Z1190,Z1190⟩,⟨(R u109 Z2110 109),(R Z5747 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2953,(R Z7258 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4302 u60 60),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1407 u83 83) u92 92),Z5263,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u45 Z2330 45),(R Z6359 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7514 u92 92),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4496,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5454,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2555 113),(R Z6799 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R (R Z7633 u24 24) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R Z1011 u24 24),Z4696,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1833,Z5598,Z1833,Z1833⟩,⟨(R u102 Z2772 102),Z7029,(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3729,(R Z7779 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z4778 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u108 108),Z5643,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2822 127),(R (R Z7100 u83 83) u108 108),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4043 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1252 u72 72),(R Z4890 u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2182,Z5848,Z2182,Z2182⟩,⟨Z2996,(R (R Z7325 u83 83) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R Z483 u12 12),Z4362,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),Z5335,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6466 u24 24) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3324,Z7541,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4540,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5503 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R (R Z7660 u24 24) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3856,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,(R Z4807 u72 72),Z1125,Z1125⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5687,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2867,Z7165,Z2867,Z2867⟩⟩,⟨⟨(R u14 Z258 14),Z4226,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1321,(R Z5205 u60 60),Z1321,Z1321⟩,⟨Z2211,Z5990,Z2211,Z2211⟩,⟨(R u127 Z3037 127),Z7364,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z536 u12 12),Z4415,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5378,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2509 113),(R Z6542 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,(R (R Z7576 u24 24) u83 83),Z3373,Z3373⟩⟩,⟨⟨Z927,Z4583,Z927,Z927⟩,⟨Z1785,Z5532,Z1785,Z1785⟩,⟨Z2670,(R Z6863 u108 108),Z2670,Z2670⟩,⟨Z3617,(R Z7697 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3931,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R Z4831 u72 72),Z1160,Z1160⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5732,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u128 Z2886 128),(R Z7219 u83 83),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z340,Z4266,Z340,Z340⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6182 u83 83),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3182 u64 64),(R (R Z7501 u24 24) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z558,Z4462,Z558,Z558⟩,⟨(R u29 Z1564 29),(R Z5428 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6683,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,(R Z7602 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z962,Z4667,Z962,Z962⟩,⟨Z1821,Z5572,Z1821,Z1821⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z6952 u108 108),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3661,Z7742,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4022 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,(R Z4854 u72 72),Z1198,Z1198⟩,⟨(R u109 Z2122 109),Z5769,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2976,(R Z7307 u83 83),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1411 u83 83) u92 92),Z5271,(R (R Z1411 u83 83) u92 92),(R (R Z1411 u83 83) u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6374 u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 (R u127 Z3297 127) 128),(R Z7519 u92 92),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4506,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5460,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,(R (R Z6807 u83 83) u92 92),Z2574,Z2574⟩,⟨Z3498,(R (R Z7637 u24 24) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1031,Z4703,Z1031,Z1031⟩,⟨Z1837,Z5604,Z1837,Z1837⟩,⟨(R u102 Z2776 102),(R Z7055 u83 83),(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3735,(R Z7797 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R Z4785 u72 72),Z1095,Z1095⟩,⟨(R u102 Z1962 102),Z5648,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u103 Z2829 103),(R Z7104 u83 83),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z194,Z4196,Z194,Z194⟩,⟨(R u29 Z1266 29),(R (R Z4895 u60 60) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2186 u108 108),(R Z5857 u60 60),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3019,(R Z7333 u24 24),Z3019,Z3019⟩⟩,⟨⟨(R u76 Z500 76),Z4380,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),Z5347,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6482 u24 24),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3331,(R Z7546 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z894,Z4546,Z894,Z894⟩,⟨Z1736,Z5510,Z1736,Z1736⟩,⟨Z2647,Z6840,Z2647,Z2647⟩,⟨Z3582,(R (R Z7667 u24 24) u108 108),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,(R Z4813 u72 72),Z1134,Z1134⟩,⟨(R u103 Z2022 103),Z5696,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2873,(R Z7203 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u102 Z283 102),Z4232,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1330,Z5216,Z1330,Z1330⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨(R u127 Z3043 127),(R Z7378 u108 108),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u76 Z542 76),Z4428,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5403,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2513 113),(R Z6574 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R (R (R Z7581 u83 83) u92 92) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z932,Z4651,Z932,Z932⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨Z2674,Z6876,Z2674,Z2674⟩,⟨Z3632,(R Z7702 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3990 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z4835 u60 60) u72 72),Z1167,Z1167⟩,⟨(R u103 Z2062 103),Z5736,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2921 113),(R Z7229 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4286,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,Z5245,Z1368,Z1368⟩,⟨(R u45 Z2300 45),Z6238,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3199 128),(R (R Z7505 u24 24) u108 108),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4474,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6729,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,(R Z7607 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z993,Z4680,Z993,Z993⟩,⟨Z1825,Z5577,Z1825,Z1825⟩,⟨Z2749,(R (R Z6971 u24 24) u92 92),Z2749,Z2749⟩,⟨Z3691,(R Z7750 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z148,(R Z4027 u72 72),Z148,Z148⟩,⟨Z1229,(R Z4861 u72 72),Z1229,Z1229⟩,⟨Z2140,Z5777,Z2140,Z2140⟩,⟨Z2984,Z7311,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),Z4330,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R Z5295 u60 60),Z1418,Z1418⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6406 u83 83) u92 92),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u128 Z3304 128),(R Z7524 u108 108),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4516,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1640 80),(R Z5470 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2578 49),(R Z6815 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3505,(R (R Z7641 u24 24) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z1038 u83 83),(R Z4712 u60 60),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R u102 Z2780 102),(R Z7084 u92 92),(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3758,(R Z7819 u108 108),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32360 ok32360)
