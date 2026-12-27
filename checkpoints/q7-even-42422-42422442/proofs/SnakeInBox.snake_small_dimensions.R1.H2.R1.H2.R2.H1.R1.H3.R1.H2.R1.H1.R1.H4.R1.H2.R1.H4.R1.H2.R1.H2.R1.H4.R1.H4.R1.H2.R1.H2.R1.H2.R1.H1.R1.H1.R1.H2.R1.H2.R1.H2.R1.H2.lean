import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s38078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 107764488110136) (lf 57349)) (node (lf 88255274414894044227608610) (lf 12214362166) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564851) (lf 1008900880974118956) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 891802896575283236) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1140924421) (lf 3547567) (lf 7305793448880598712356) (lf 1140924421)) (node (lf 15637749897) (lf 9371720687753653223440) (lf 15637749897) (lf 15637749897)) (node (lf 614467) (lf 8855401024664405458996) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1130537662727225452) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480971) (lf 3211631) (lf 10671480971) (lf 10671480971)) (node (lf 16174669997) (lf 864776895999770652) (lf 16174669997) (lf 16174669997)) (node (lf 1486246156182241290) (lf 1144037459110920276) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13503584177088541540398) (lf 1153049057083326472) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 963870386419851410) (lf 878296495940796446) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9002857884217955877012) (lf 8855446048566051340318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 972862741596012564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 107762072190996) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597579) (lf 3473693) (lf 17181474884) (lf 1597579)) (node (lf 30239724216359) (lf 13423108168) (lf 30239724216359) (lf 30239724216359)) (node (lf 499765) (lf 8264952088618760306734) (lf 499765) (lf 499765)) (node (lf 942187) (lf 1130522264866586662) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 3244363) (lf 9076861023945032040484) (lf 1138699)) (node (lf 1417261) (lf 1143993478645710864) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858498) (lf 1008906378532257846) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960349040712) (lf 9002677715489687502856) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731956877) (lf 3211639) (lf 9731956877) (lf 9731956877)) (node (lf 16174817425) (lf 8855401011470265925660) (lf 16174817425) (lf 16174817425)) (node (lf 15973728398) (lf 698139315229851656) (lf 15973728398) (lf 15973728398)) (node (lf 62129856946257) (lf 127552744914956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1261056277933637652) (lf 1144021518340046878) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 105015777091751) (lf 98967321215016) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564376776) (lf 137998776270870) (lf 14564376776) (lf 14564376776)) (node (lf 2089087) (lf 101165136543766) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 134154915053656) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 9371846805035894243374) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 1071957876786708536) (lf 1597603) (lf 1597603))) (node (node (lf 9731940491) (lf 3539287) (lf 7969885260326791331908) (lf 9731940491)) (node (lf 11611185293) (lf 8855193845887406506012) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852103) (lf 8265042170506912530496) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110232232) (lf 134149546344456) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1946329093) (lf 3383707) (lf 1946329093) (lf 1946329093)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 137997836746760) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 82472901722126) (lf 1990771) (lf 1990771))) (node (node (lf 103914386137229) (lf 94563637682220) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 12349300792) (lf 2056403) (lf 2056403)) (node (lf 141304358904033) (lf 9076536757075279380502) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 92919941079177) (lf 6641530507245635469328) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 9371765743541136310324) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1130537660177088582) (lf 15638241445) (lf 15638241445))) (node (node (lf 25839664226315) (lf 3195235) (lf 1153055659521900632) (lf 25839664226315)) (node (lf 11142328850567594852366) (lf 9371729701549977747484) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 99135164195684672269221896) (lf 139650862661696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177963) (lf 8560117987306438590472) (lf 16175177963) (lf 16175177963))) (node (node (lf 2080563219) (lf 734173611149213724) (lf 2080563219) (lf 2080563219)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1130493675819008012) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706416615604) (lf 7305649321597894688782) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 999903581552459926) (lf 11677491246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565532897460) (lf 8855247897879028072492) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338079) (lf 16846258284) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 11006509092) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 127555697705016) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 105564055699520) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 8855401020266358947884) (lf 1466539) (lf 1466539)) (node (lf 1585320401323098192) (lf 1044925283906158628) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 4899282953) (lf 3260741) (lf 9002893903664964468772) (lf 4899282953)) (node (lf 3154485291) (lf 7379508356586416799760) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 123157382692916) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1108016360619688046) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 3309935) (lf 11745353871) (lf 11745353871)) (node (lf 12953444497) (lf 105563585773596) (lf 12953444497) (lf 12953444497)) (node (lf 15906611341) (lf 123159664394326) (lf 15906611341) (lf 15906611341)) (node (lf 17114734831) (lf 81373255860236) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675913) (lf 900806791724818462) (lf 1543675913) (lf 1543675913)) (node (lf 31339772698647) (lf 139648580960286) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 1130537656821645332) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365750) (lf 129752305074196) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1089541) (lf 3408159) (lf 135253218738246) (lf 1089541)) (node (lf 56628540203047) (lf 123156241842260) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 7084369475098456277038) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1071947981182058534) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3244369) (lf 1153022670817132582) (lf 11476770955)) (node (lf 59927477723173) (lf 9372026932528314974224) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736550504384708614) (lf 8265105215404137693238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960348811304) (lf 675614716265152520) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1204243) (lf 3342711) (lf 1204243) (lf 1204243)) (node (lf 1080969475363537040) (lf 123155772080156) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 62127843385361) (lf 10402988040) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171728) (lf 135249326424076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 253979) (lf 864783498371137576) (lf 253979) (lf 253979)) (node (lf 135802102669479) (lf 8265006128515753967656) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1130531059885998102) (lf 761939) (lf 761939)) (node (lf 1720444884026638398) (lf 129752439291926) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 134155988795496) (lf 11074117765)) (node (lf 57727112241189) (lf 15033720928) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341855) (lf 1144009971320127534) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3440987) (lf 1098986069003206724) (lf 95117487743109)) (node (lf 15906218125) (lf 6641602571436743295004) (lf 15906218125) (lf 15906218125)) (node (lf 48933166964745) (lf 1008911876090396736) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960523) (lf 6789140484234552836104) (lf 7449960523) (lf 7449960523))) (node (node (lf 5704687637) (lf 3506559) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 95668115193886) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 1130531058946473992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7718199347) (lf 108861181181966) (lf 7718199347) (lf 7718199347))) (node (node (lf 990895282651873428) (lf 11543273516) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953558569) (lf 9371954888128416448552) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 16845930564) (lf 6510321749) (lf 6510321749)) (node (lf 141304291786976) (lf 828744800177422358) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 8560036937906308562980) (lf 4765048839)) (node (lf 15637749927) (lf 9371648630159615164432) (lf 15637749927) (lf 15637749927)) (node (lf 175926223028284) (lf 8265006135112823734324) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547845) (lf 138004547862608) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750407) (lf 3342691) (lf 25840603750407) (lf 25840603750407)) (node (lf 16040452267) (lf 7896017197248293535772) (lf 16040452267) (lf 16040452267)) (node (lf 128107668906183) (lf 8855401035659521736776) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175177901) (lf 882780299124572168) (lf 16175177901) (lf 16175177901))) (node (node (lf 5838725143) (lf 810733698323603484) (lf 5838725143) (lf 5838725143)) (node (lf 103916265447589) (lf 7896107270340352737310) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1130537656284774412) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443539636) (lf 1153012773601722382) (lf 16443539636) (lf 16443539636))) (node (node (lf 303139) (lf 98961684193332) (lf 303139) (lf 303139)) (node (lf 516157) (lf 819749695819005996) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 16846323828) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 130852890460196) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 135252279214136) (lf 1335429)) (node (lf 125906229502117) (lf 1080969474624847936) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056347) (lf 123156845821996) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 1130537657895387172) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110512261111941) (lf 3211591) (lf 8707755005684329529380) (lf 110512261111941)) (node (lf 7181033515) (lf 100065222246416) (lf 7181033515) (lf 7181033515)) (node (lf 11953940559313576148996) (lf 139650057355316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 140754334695542) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 3457393) (lf 44531361898509) (lf 44531361898509)) (node (lf 11611218065) (lf 109961632350236) (lf 11611218065) (lf 11611218065)) (node (lf 15839494284) (lf 139652339056726) (lf 15839494284) (lf 15839494284)) (node (lf 140203773485231) (lf 6051207673089068548108) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972877321) (lf 963857187447791646) (lf 5972877321) (lf 5972877321)) (node (lf 65424633258023) (lf 9371720700947792756776) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 10403102742) (lf 6510288981) (lf 6510288981)) (node (lf 9372058511608756486326) (lf 6125057704176870785044) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 15838576720) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1335380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 100067235512366) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3424597) (lf 1153049059096592422) (lf 24740957888523)) (node (lf 11068532857727317475340) (lf 7379409283991684235292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503909063) (lf 8855446061760190873654) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 101164197019656) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 7379454321087469649950) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884049936) (lf 747682759421771784) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175194349) (lf 7231862344203410636812) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302683) (lf 1080956280485314600) (lf 1302683) (lf 1302683)) (node (lf 135802505322647) (lf 8855337967672552390696) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955020955674) (lf 1130537656955863062) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304358887615) (lf 17181098006) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 135255768875116) (lf 13221798021)) (node (lf 31338833158153) (lf 16107044931) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114341567) (lf 9371909855430677545006) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637))) (node (node (lf 11611021453) (lf 3375457) (lf 1098987168514834502) (lf 11611021453)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126030764565946538) (lf 1153011673687425032) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 99516339626117) (lf 819744752043212816) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987412501) (lf 8264952079822667284510) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 1130537656016338952) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157))) (node (node (lf 10551816850382935736334) (lf 819750800632234030) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543157) (lf 7895990184446622285868) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 1269840) (lf 6241820701) (lf 6241820701)) (node (lf 1157564758318907584) (lf 1062931982679932950) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 7305739405685070168100) (lf 13355786375)) (node (lf 12416524453) (lf 6715371526736136437776) (lf 12416524453) (lf 12416524453)) (node (lf 17248559295) (lf 900818887158333492) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 1130531064315183192) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3309929) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040583343) (lf 9371756723147742019612) (lf 16040583343) (lf 16040583343)) (node (lf 119310502109321) (lf 9372026963314640552008) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856929839) (lf 7969885227341442498568) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47832447049751) (lf 900827138327379996) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 1008893184392724510) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 137998239399950) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975162455) (lf 1107963581578215438) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351843) (lf 864791188308672547) (lf 1351843) (lf 1351843)) (node (lf 516139) (lf 9371765739143089799212) (lf 516139) (lf 516139)) (node (lf 1827031) (lf 2097179) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 101166210285606) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 118760409858116) (lf 1335431)) (node (lf 8412490009117514285188) (lf 109956800512035) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575901) (lf 139649520484396) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1130504672680280102) (lf 876645) (lf 876645))) (node (node (lf 7379454313395251101828) (lf 3342663) (lf 9076770951952484466724) (lf 7379454313395251101828)) (node (lf 15772000427) (lf 9371810759746200797200) (lf 15772000427) (lf 15772000427)) (node (lf 13490495621) (lf 105565330604086) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 78074452492296) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851340) (lf 3228021) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16174653585) (lf 1080949679992766492) (lf 16174653585) (lf 16174653585)) (node (lf 16040648847) (lf 139654083887216) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 107761535320076) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155861) (lf 10940039198) (lf 5973155861) (lf 5973155861)) (node (lf 93696104730989123407855638) (lf 95668786282536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 1130494776001740822) (lf 123709622509769) (lf 123709622509769)) (node (lf 208914994790460) (lf 8560027921910960783380) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2097232) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 139646433132611) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 8265006131814288850990) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 1130522266074546232) (lf 1925315) (lf 1925315))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 1062950674377605176) (lf 9887580933094851559428)) (node (lf 11611234445) (lf 9371657643955939688476) (lf 11611234445) (lf 11611234445)) (node (lf 44535120453701) (lf 9372026953419035902006) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 118756383326216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161436819) (lf 3473789) (lf 14161436819) (lf 14161436819)) (node (lf 92487031301390908245950482) (lf 6641602572536254922782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 882790748243132424) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 8707601870102859120652) (lf 16175177961) (lf 16175177961))) (node (node (lf 10478020865789331144716) (lf 819749701120606252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653869361651925142) (lf 1080956277062533160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 16845668388) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106302) (lf 7305649325995941199894) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 17181818990) (lf 1543577607)) (node (lf 10920724715757726105608) (lf 17046683715) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12819226783) (lf 131953073193006) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1130522267014070342) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611119757) (lf 3490145) (lf 140751984590928) (lf 11611119757)) (node (lf 61026049777679) (lf 7895990175650529263644) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 8855446067257749012544) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584194661) (lf 8560036922513145774088) (lf 7584194661) (lf 7584194661))) (node (node (lf 98966046916740) (lf 10939924496) (lf 98966046916740) (lf 98966046916740)) (node (lf 64324987297813) (lf 819741999237611550) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1130484879725854732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852564533) (lf 17181032462) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572064459407374) (lf 963865988708352046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107974313) (lf 7379508371979579588652) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810589) (lf 16846094424) (lf 1810589) (lf 1810589)) (node (lf 3195139) (lf 91270471270436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 8781478931584518651940) (lf 11208417415)) (node (lf 128105521160357) (lf 6641602564839673528336) (lf 128105521160357) (lf 128105521160357)) (node (lf 17248559289) (lf 1008905279020630068) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 140751985139800) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3244397) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 8264961085922410414108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 972888033719779464) (lf 14362001492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438291503) (lf 1098953083654373384) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532423) (lf 10469531676) (lf 118208171532423) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 1130493676355878932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086115580952630) (lf 82473304375316) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1351717) (lf 1080963977066709046) (lf 1351717) (lf 1351717)) (node (lf 1548467) (lf 105564659515436) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 1130494776941264932) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 130853024677926) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 108863999754296) (lf 90117)) (node (lf 88255274378863047984037892) (lf 13087719478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 1080958476085788716) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 1130512369127571492) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2751602697) (lf 3178821) (lf 7969876235535350530084) (lf 2751602697)) (node (lf 128105521160329) (lf 783705505637187600) (lf 128105521160329) (lf 128105521160329)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 140754334613612) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222795) (lf 3244399) (lf 11745222795) (lf 11745222795)) (node (lf 12953444521) (lf 7896071240443822080028) (lf 12953444521) (lf 12953444521)) (node (lf 15906611397) (lf 16107044948) (lf 15906611397) (lf 15906611397)) (node (lf 140203907735787) (lf 1153051256106614792) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870385950048390) (lf 783715955963707422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1130522263658627092) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 9932767252) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3490077) (lf 13288210502) (lf 1335443)) (node (lf 30239321546759) (lf 13422362691) (lf 30239321546759) (lf 30239321546759)) (node (lf 4094009373) (lf 8855247898978539700270) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1044926383417786406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3293515) (lf 1153051257985663012) (lf 1006739467)) (node (lf 24741897609229) (lf 117657408552976) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027664485213765386246) (lf 1080963973643927606) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960349040680) (lf 82472499068936) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956873) (lf 3252619) (lf 9731956873) (lf 9731956873)) (node (lf 864786797510852752) (lf 117658213859356) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 130856783495310) (lf 1130484879457419272) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856913489) (lf 129751768203276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056277933637640) (lf 774711505823563816) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 105015777091735) (lf 7379517376979811090472) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687688) (lf 972862741730230294) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975227967) (lf 108861718052886) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 135254426697816) (lf 11074084997)) (node (lf 1384489) (lf 1144031966183538774) (lf 1384489) (lf 1384489)) (node (lf 8523341879) (lf 963865983540953134) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 1130534360702631992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246859) (lf 3277145) (lf 9002902928456405270596) (lf 10537246859)) (node (lf 15906218149) (lf 92369446043676) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874311) (lf 109964048269376) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992018976014504) (lf 135249057988616) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3557007381) (lf 3408255) (lf 3557007381) (lf 3557007381)) (node (lf 16308953267) (lf 7084333437505344225310) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 972862740790706184) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 90169483231246) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 1008900885470511148) (lf 121506572181645) (lf 121506572181645)) (node (lf 35737953558581) (lf 9371909852132142661672) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 16845832248) (lf 1728667) (lf 1728667)) (node (lf 141304358904001) (lf 1153011674626949142) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 7231871364596804927524) (lf 4764852231)) (node (lf 128104447402149) (lf 702640712344371216) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047702584) (lf 7379562419573154644020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204103) (lf 3228003) (lf 1153056760107286632) (lf 17043571204103)) (node (lf 11142328850567594819598) (lf 7084360458003596869660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502125765) (lf 1080973869248577608) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726061) (lf 8707691939896383438856) (lf 15906726061) (lf 15906726061))) (node (node (lf 3691175955) (lf 878288799225069596) (lf 3691175955) (lf 3691175955)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 1130504670935449612) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443654324) (lf 7969732108252646506510) (lf 16443654324) (lf 16443654324))) (node (node (lf 999903581552459918) (lf 1144009973803499566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717040857256) (lf 98967589650476) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523604055) (lf 15973179502) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 118758262374436) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 129754720993336) (lf 1106053)) (node (lf 99517145063557) (lf 105558753960000) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466523) (lf 117659287601196) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 1130533259848810532) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 1153029267752779812) (lf 79791760605864921497911300)) (node (lf 3020251147) (lf 810727103401459728) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 9371954894725486215220) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1130538762373087342) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 3342703) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174817455) (lf 9371810766343270563868) (lf 16174817455) (lf 16174817455)) (node (lf 15839494340) (lf 9371954913417183887446) (lf 15839494340) (lf 15839494340)) (node (lf 140203907735727) (lf 6051198665889813790732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825393685) (lf 900806791725080606) (lf 3825393685) (lf 3825393685)) (node (lf 65424767508519) (lf 7895981175048344272936) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 1130538756333289492) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280234678) (lf 134150351650836) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 872488965) (lf 3440927) (lf 17181491270) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 131952334995540) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559213) (lf 819750795330633774) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 1130534359494672422) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3293521) (lf 891803991053746214) (lf 11476787339)) (node (lf 59926403915789) (lf 139647641436176) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430052551) (lf 8855401025763917086774) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960214593576) (lf 1153003977105915912) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475363504272) (lf 9371954881531346681884) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 62128917192721) (lf 16845438984) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792527921232) (lf 17181016076) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 221203) (lf 900812289283219496) (lf 221203) (lf 221203)) (node (lf 135802102669463) (lf 8855301938875533361192) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 1130533258909286422) (lf 761883) (lf 761883)) (node (lf 14093884494345342271550) (lf 130851950936086) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 135255500439656) (lf 13221601413)) (node (lf 31338833174537) (lf 15033172035) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 8265105211006091182126) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 138001863278660) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940485) (lf 3490139) (lf 8560262135479863541828) (lf 9731940485)) (node (lf 103915460010125) (lf 6715389547731715719196) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 1080969471202066496) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 7969732104954111623176) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465157) (lf 3539327) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579237) (lf 7084360459103108497438) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 1130533257969762312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 9530114062) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873420) (lf 13087637548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543159) (lf 131952670539816) (lf 4362543159) (lf 4362543159)) (node (lf 794717) (lf 13288128539) (lf 794717) (lf 794717)) (node (lf 141304291786944) (lf 1153029266813255702) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 8707610890496253411364) (lf 9597689991)) (node (lf 101716168335497) (lf 6641539514444890226704) (lf 101716168335497) (lf 101716168335497)) (node (lf 175926223028280) (lf 8855301945472603127860) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 138004682096720) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 3178857) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819226791) (lf 8264952078723155656732) (lf 12819226791) (lf 12819226791)) (node (lf 119310502125705) (lf 117661166649416) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 7969876220142187741192) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447573) (lf 8855337962174994251806) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 10403037198) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 828740402130911246) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 1080962877555081268) (lf 319523) (lf 319523)) (node (lf 499763) (lf 7896026213243641315372) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 16509747227) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 134151425392676) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 17181376568) (lf 1597573)) (node (lf 125906229436549) (lf 12886237248) (lf 125906229436549) (lf 125906229436549)) (node (lf 9224227824150015983770) (lf 9371954890327439704108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668568) (lf 1130538757407031332) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110512261177481) (lf 3227975) (lf 8560262117887677497380) (lf 110512261177481)) (node (lf 90068884478223274941366282) (lf 9371765723749927010320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 7379562420672666271798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 5460866824533992112136) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3482023) (lf 44531361898505) (lf 44531361898505)) (node (lf 16174653609) (lf 9371846795140289593372) (lf 16174653609) (lf 16174653609)) (node (lf 129757137633420) (lf 131956428636256) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 90169349013516) (lf 16040943791) (lf 16040943791))) (node (node (lf 5973155863) (lf 963877533244899358) (lf 5973155863) (lf 5973155863)) (node (lf 65425170161703) (lf 7084333443002902364200) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385289) (lf 16845553686) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 6789140490831622602772) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 15972810832) (lf 1409392645)) (node (lf 100617059377319) (lf 688195) (lf 100617059377319) (lf 100617059377319)) (node (lf 12684992669) (lf 9371765740242601426990) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582149) (lf 3473749) (lf 1153052357631524902) (lf 24740152582149)) (node (lf 11068532865973856059404) (lf 7895918118056491204636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430036103) (lf 123157516910646) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 107761266884616) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 8264898036627138740254) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 7305649320498383061004) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269907) (lf 11275624488) (lf 1269907) (lf 1269907)) (node (lf 135801968320663) (lf 109962437656616) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 1107970730551590934) (lf 1827037) (lf 1827037)) (node (lf 140204310388927) (lf 6125057705276382412822) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7231862348606289805445) (lf 3408175) (lf 17181802604) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 16107724912) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292335) (lf 8855446057362144362542) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3408225) (lf 1153049061244076102) (lf 95118293049477)) (node (lf 25841409253391) (lf 9371720694350722990108) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 8855401031261475225664) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 6789149491433807593480) (lf 1941613) (lf 1941613))) (node (node (lf 810733704834072708) (lf 79170474893328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339638464533) (lf 8855247890182446678046) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1107970729612066824) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679253) (lf 130851414065166) (lf 7852679253) (lf 7852679253))) (node (node (lf 10551960965571011592206) (lf 864786796906020910) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825639465) (lf 8264925065921484406828) (lf 3825639465) (lf 3825639465)) (node (lf 761885) (lf 2056272) (lf 761885) (lf 761885)) (node (lf 141303352131776) (lf 1098960780235767830) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 7969822192339821985828) (lf 10134610055)) (node (lf 11342749833) (lf 7379454313390888255504) (lf 11342749833) (lf 11342749833)) (node (lf 12953559225) (lf 109963242962996) (lf 12953559225) (lf 12953559225)) (node (lf 7449944167) (lf 1130533263338471512) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 3342697) (lf 96216999387275) (lf 96216999387275)) (node (lf 16040452239) (lf 7379517370382741323804) (lf 16040452239) (lf 16040452239)) (node (lf 128106595131529) (lf 139651399532616) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856897071) (lf 9002902895471056437256) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 100615985488019) (lf 89620667334684) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025301) (lf 1080950779504394270) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 698140415546802196) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975031351) (lf 1153049057485979662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 100066497560630) (lf 1368227) (lf 1368227)) (node (lf 417835) (lf 7896071249239915102252) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 2097307) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 11140726822) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 127556503011396) (lf 1597575)) (node (lf 8412526037914533249156) (lf 109956800512067) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532541) (lf 7084360467899201519662) (lf 532541) (lf 532541)) (node (lf 827427) (lf 1130511269750145062) (lf 827427) (lf 827427))) (node (node (lf 900812293645844612) (lf 3424585) (lf 1153040262869221412) (lf 900812293645844612)) (node (lf 11745452171) (lf 109960827043856) (lf 11745452171) (lf 11745452171)) (node (lf 15369543813) (lf 7896107283534492270646) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 1152999579059339272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250851336) (lf 3277173) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953395345) (lf 10469670940) (lf 12953395345) (lf 12953395345)) (node (lf 15973728454) (lf 137997836312584) (lf 15973728454) (lf 15973728454)) (node (lf 9372026984762366017710) (lf 108861046964236) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5973155849) (lf 10603749406) (lf 5973155849) (lf 5973155849)) (node (lf 101717107957927) (lf 7379508369780556333096) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687688) (lf 1130504671606538262) (lf 123159866687688) (lf 123159866687688)) (node (lf 208914994659388) (lf 9003056024455457079316) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 127557845188696) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 1080981565829988387) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 105564793733166) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 1044936279022436408) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3408215) (lf 1153040264211398712) (lf 9887652990688889487364)) (node (lf 15906218155) (lf 6641584557038233780252) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964805) (lf 139650191573046) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461608) (lf 127552476479496) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 774706002963824670) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 1130511267736879112) (lf 16309182611) (lf 16309182611)) (node (lf 17248952557) (lf 8781388846397831544844) (lf 17248952557) (lf 17248952557))) (node (node (lf 10478164998020038606868) (lf 864785697394393132) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9076626847213796245654) (lf 11274977320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 11141341222) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 7969732112650693017622) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 135256305746036) (lf 2617319431)) (node (lf 10920940896786378440712) (lf 17047249022) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 17114325167) (lf 139649654702126) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1130531063107223622) (lf 15906709733) (lf 15906709733))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 140753863868496) (lf 6346382602072256233604)) (node (lf 11142112669538808283150) (lf 8264925057125391384604) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933703852041) (lf 123158187999296) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194605) (lf 8707610875103090622472) (lf 7584194605) (lf 7584194605))) (node (node (lf 810733704834072708) (lf 9664225296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 10403020812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 6125057700878335901710) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014031999119) (lf 1008901984982138926) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719529) (lf 810742496564248620) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826911) (lf 15570526312) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 101166076067876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 9002839860469435924516) (lf 13355901063)) (node (lf 128104447385737) (lf 6715389541134645952528) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231151800) (lf 1080962874132299828) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1130538761970434152) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 3260781) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745468585) (lf 100066027552796) (lf 11745468585) (lf 11745468585)) (node (lf 1044945627757707400) (lf 1144031961552699476) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503584177088541573222) (lf 140746615816200) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 118209782210711) (lf 13087506460) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 8855401012569777553438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1130494775867523092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 6051207677487115059220) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29140078370853) (lf 1080963973643788342) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548459) (lf 109962706092076) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 828752501791981604) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 134151559610406) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 12348686392) (lf 548869)) (node (lf 88255274414891845003001860) (lf 1144014371850010678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564827) (lf 11543412780) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 972867689868099620) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 4899086345) (lf 3195205) (lf 8707745998485074772004) (lf 4899086345)) (node (lf 8560118005452542083208) (lf 95667175669776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1614019) (lf 9371909858729212428340) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1099009161364930670) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480967) (lf 3260783) (lf 10671480967) (lf 10671480967)) (node (lf 11745435793) (lf 8265006121918684200988) (lf 11745435793) (lf 11745435793)) (node (lf 14832672909) (lf 1144046255204073556) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 1153055654153191432) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870386419851398) (lf 819744752982736926) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1499191) (lf 9371954882630858309662) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1071941933398343700) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310192311) (lf 118757188632596) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3522845) (lf 118760544075846) (lf 1597587)) (node (lf 56628540153895) (lf 13423370312) (lf 56628540153895) (lf 56628540153895)) (node (lf 499757) (lf 98967723868206) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 1130531060959739942) (lf 1892581) (lf 1892581))) (node (node (lf 5033287691) (lf 3178833) (lf 8560118003799113007142) (lf 5033287691)) (node (lf 59926403964965) (lf 123154966773776) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 12214501430) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807456308923179341512744) (lf 6124994647185017716744) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940489) (lf 3277175) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475363537064) (lf 9371909845535072895004) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 62128917192777) (lf 698140414741495816) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 130851279847436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1261056277933621256) (lf 783718705078321192) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 135802505339063) (lf 8264961092519480180776) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034163400) (lf 1130522263792844822) (lf 15034163400) (lf 15034163400)) (node (lf 1720444884563640382) (lf 10066984982) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 17181638744) (lf 13221568645)) (node (lf 31338833174565) (lf 1080987066810892384) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228243487) (lf 1008901980485746734) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 1130537659237564472) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3359067) (lf 972885277557784644) (lf 11610988683)) (node (lf 12684992653) (lf 9371702679952213475356) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453641) (lf 9371846814931498893376) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 17180983304) (lf 1925227) (lf 1925227))) (node (node (lf 5704491029) (lf 3441023) (lf 5704491029) (lf 5704491029)) (node (lf 16308920467) (lf 7895990176750040891422) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1130522262853320712) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 91268994875406) (lf 7852679219) (lf 7852679219))) (node (node (lf 846763051944411276) (lf 1080958476085649452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 31339772813353) (lf 8855446054063609479208) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967398977690) (lf 13153894427) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 141304358772929) (lf 7305658333195195957270) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 7305658340891777351716) (lf 2617434119)) (node (lf 12416524455) (lf 8855139796094808195088) (lf 12416524455) (lf 12416524455)) (node (lf 1441187619047702584) (lf 864790090139303988) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 138003205521488) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3260771) (lf 1153052362329145452) (lf 25840603766799)) (node (lf 11745452199) (lf 7379508363183486566428) (lf 11745452199) (lf 11745452199)) (node (lf 128106595147973) (lf 13422461000) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177957) (lf 1153022668803866632) (lf 16175177957) (lf 16175177957))) (node (node (lf 5838659603) (lf 756694358065217564) (lf 5838659603) (lf 5838659603)) (node (lf 134702591025331) (lf 9371810767442782191646) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 1130512367516958732) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 9002749776382260445198) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8191210140077751713934) (lf 819754099167117364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565532897448) (lf 9371756731943835041836) (lf 105565532897448) (lf 105565532897448)) (node (lf 6376054815) (lf 16846274670) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 127554355527716) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 130854232637496) (lf 1138821)) (node (lf 125906229469349) (lf 1008911880586788928) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056371) (lf 9371909854331165917228) (lf 2056371) (lf 2056371)) (node (lf 141302345474265) (lf 1071946881670430756) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 110512261111943) (lf 3342661) (lf 7969885242734605287460) (lf 110512261111943)) (node (lf 7181017131) (lf 98965710602256) (lf 7181017131) (lf 7181017131)) (node (lf 11953940565910847266882) (lf 131953475846196) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 1130538762775740532) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 16174669969) (lf 900805693018800156) (lf 16174669969) (lf 16174669969)) (node (lf 14765555852) (lf 131955757547606) (lf 14765555852) (lf 14765555852)) (node (lf 16175194287) (lf 6789068428839538032652) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972877333) (lf 89620801552414) (lf 5972877333) (lf 5972877333)) (node (lf 65424767508503) (lf 8264916056523206393896) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 140747891441684) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 135249863294996) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 14496235600) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 131948912214083) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559197) (lf 7896026214343152943150) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131))) (node (node (lf 765696608578928779) (lf 3375445) (lf 8560262118987189125158) (lf 765696608578928779)) (node (lf 11068316684945203691532) (lf 6641539521041959993372) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503794375) (lf 117659958689846) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 90169080578056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 1080969475229286544) (lf 131951865233436) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1513271053890756680) (lf 738675560167014408) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107241) (lf 6125057699778824273932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221195) (lf 92364614426664) (lf 221195) (lf 221195)) (node (lf 100617327796375) (lf 105564391079976) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 1130534358420930582) (lf 778323) (lf 778323)) (node (lf 141304358953199) (lf 134150485868566) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 17181769832) (lf 11074183301)) (node (lf 57728185999399) (lf 15033983072) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 8855401021365870575662) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 1130522266879852612) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 3539291) (lf 972886377069412422) (lf 95118293082253)) (node (lf 130303739076749) (lf 7895981168451274506268) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 12885590080) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 1335363) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864371) (lf 7379508364282998194206) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 118756785979406) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414155484147122316) (lf 1144008874291871788) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825655849) (lf 139649252048936) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 13288824902) (lf 6510321693) (lf 6510321693)) (node (lf 141304291655872) (lf 1153030366324899862) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 1153012775078117412) (lf 10134560903)) (node (lf 128105521160359) (lf 86871082516496) (lf 128105521160359) (lf 128105521160359)) (node (lf 175926223011896) (lf 105565196386356) (lf 175926223011896) (lf 175926223011896)) (node (lf 15369543845) (lf 138005084799056) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448974183116652550) (lf 3211625) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11745419407) (lf 8855247889082935050268) (lf 11745419407) (lf 11745419407)) (node (lf 128106595147913) (lf 123158724870216) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152620) (lf 9002893888271801679880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 47830836371475) (lf 819744752848519196) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859493557) (lf 109961766567966) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 16845488142) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260759) (lf 1153022669206519822) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 16510050422) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 135250937036836) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 108864805060676) (lf 1138823)) (node (lf 6641602578041397330052) (lf 12885450816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575925) (lf 131952938975276) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 140754334023716) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 756683911430455428) (lf 3260743) (lf 8707836070477622345764) (lf 756683911430455428)) (node (lf 11745468587) (lf 864770298930003984) (lf 11745468587) (lf 11745468587)) (node (lf 11953940565910645915652) (lf 864791189650931766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 76974940848136) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3178869) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953428113) (lf 963856087936303132) (lf 12953428113) (lf 12953428113)) (node (lf 16040845511) (lf 9372026976508780085344) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 91268860657676) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825377289) (lf 1080953531370700830) (lf 3825377289) (lf 3825377289)) (node (lf 65424633159703) (lf 783718699776720936) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 738675561106538518) (lf 6510288969) (lf 6510288969)) (node (lf 2056435) (lf 7231862348601457147924) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 16375513168) (lf 2483134469)) (node (lf 100616656707719) (lf 1597524) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 864786791604420654) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515))) (node (node (lf 24740957921293) (lf 3490133) (lf 882806687403638840) (lf 24740957921293)) (node (lf 11068532865973856010252) (lf 8264852999531353325596) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8486466154191170060422) (lf 9371954895824997842998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 108860778528776) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 7717953587) (lf 8855193846986918133790) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 16175194345) (lf 7969732107153134878732) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269899) (lf 1144006675268616232) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 9371846801737359360040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 1130538756467507222) (lf 1810643) (lf 1810643)) (node (lf 140203773386943) (lf 6789140491931134230550) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1105927) (lf 3457327) (lf 134156391448686) (lf 1105927)) (node (lf 57727112224777) (lf 1144046257687216240) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292319) (lf 123156980039726) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246853) (lf 3440993) (lf 1044953867785797712) (lf 10537246853)) (node (lf 61026049810471) (lf 6641611578635998052380) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 117660629778496) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194667) (lf 7305658325498614562824) (lf 7584194667) (lf 7584194667))) (node (node (lf 85771907383428) (lf 963877532305375248) (lf 85771907383428) (lf 85771907383428)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 1130538755527983112) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852679221) (lf 134149948997646) (lf 7852679221) (lf 7852679221))) (node (node (lf 10551960982613777399830) (lf 95668451049518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543145) (lf 95669054717996) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 14496235547) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 140747555340310) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 15637749925) (lf 8855193839290336739344) (lf 15637749925) (lf 15637749925)) (node (lf 141300197728441) (lf 9371846808334429126708) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 1071975468972752984) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956875) (lf 3178861) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 819740899725983772) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 1008923970718318676) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574767) (lf 972852292208951304) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 963856087936163868) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 10603888670) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 10403086356) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386258998) (lf 1153051256509267982) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1400995) (lf 100061195821110) (lf 1400995) (lf 1400995)) (node (lf 11584834534455200006170) (lf 8265006130714777223212) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14967038111) (lf 2097403) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 118758396592166) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 134153572876356) (lf 1204363)) (node (lf 8412526040113556504708) (lf 963880277192015939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074925) (lf 810743596075876398) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 1130512369261789222) (lf 876647) (lf 876647))) (node (node (lf 900812294115631238) (lf 3457353) (lf 1153049058962374692) (lf 900812294115631238)) (node (lf 15772016811) (lf 1080943082922999824) (lf 15772016811) (lf 15772016811)) (node (lf 1026930679425286276) (lf 8265042165009354391606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 81372987424776) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250834952) (lf 3309941) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16174817449) (lf 1144000075715477532) (lf 16174817449) (lf 16174817449)) (node (lf 14899789966) (lf 138004682096667) (lf 14899789966) (lf 14899789966)) (node (lf 1974385) (lf 9395896332) (lf 1974385) (lf 1974385))) (node (node (lf 1261038683465875464) (lf 13087522846) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 101717107957911) (lf 810740297540993064) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687688) (lf 882790749182656534) (lf 123159866687688) (lf 123159866687688)) (node (lf 208914457788476) (lf 90170020102166) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 129756868477016) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 1080981571400237142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523358271) (lf 8855337970971087274030) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1130531062167699512) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3424599) (lf 1153049060304551992) (lf 86321394720907)) (node (lf 95119232770189) (lf 7895963154052764991516) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 900825484228100160) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855486620552901755048) (lf 129751499767816) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7895981169550786134046) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 891797947497889800) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952553) (lf 9076536751577721241612) (lf 17248952553) (lf 17248952553))) (node (node (lf 10478164998020038606860) (lf 900814488306475052) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653869361651826838) (lf 1144006672785244200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 16845684774) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 8560027923010472411158) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 17181868148) (lf 4764803079)) (node (lf 11342766245) (lf 5829873768000938803216) (lf 11342766245) (lf 11342766245)) (node (lf 17114325151) (lf 8264961099116549947444) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 1130533262130511942) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3539297) (lf 1153049062452035672) (lf 1171471)) (node (lf 11142328850567594852390) (lf 8855220867485170778140) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874249) (lf 9371954901322555981888) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 1153012773199069192) (lf 7315693613) (lf 7315693613))) (node (node (lf 98966516703364) (lf 13087408144) (lf 98966516703364) (lf 98966516703364)) (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 16845471756) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724904574675183108148) (lf 6789140487533087719438) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 855771350710796430) (lf 1080959579020197934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703145) (lf 7896017206044386557996) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338135) (lf 16846225512) (lf 6510338135) (lf 6510338135)) (node (lf 3227907) (lf 107763145932836) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 9076626836764408348708) (lf 13356032135)) (node (lf 12416524425) (lf 774698306382430224) (lf 12416524425) (lf 12416524425)) (node (lf 565315) (lf 12080283700) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 140754334580840) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671497359) (lf 3309933) (lf 10671497359) (lf 10671497359)) (node (lf 12953444525) (lf 9371765730346996776988) (lf 12953444525) (lf 12953444525)) (node (lf 1044953874296258696) (lf 1080987063388209236) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503521126143666995246) (lf 8560262102494514708488) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 819742003734659206) (lf 756694358199435294) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002857885867424759956) (lf 117658348077086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1130504671472320532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421687) (lf 90169885884436) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078338053) (lf 12214255651) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548443) (lf 9371846803936382615596) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1130504672546062372) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 135251071254566) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3244303) (lf 118759604551736) (lf 548871)) (node (lf 88255274414894044026257412) (lf 900825483422728227) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056383) (lf 1144008871808499756) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 1130522264732368932) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40134926016521) (lf 3227973) (lf 8781532974780047196196) (lf 40134926016521)) (node (lf 1400875) (lf 9371729694952907980816) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 8855446060660679245876) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1130537662861443182) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 16174669993) (lf 8855301932278463594524) (lf 16174669993) (lf 16174669993)) (node (lf 15906414733) (lf 17046683732) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 78074720927756) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 131951999451166) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 1130534358286712852) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280365782) (lf 127553281785876) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 127556637229126) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 117653516222531) (lf 30239724199943) (lf 30239724199943)) (node (lf 499741) (lf 9371756733043346669614) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 1130533259983028262) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3211601) (lf 8707691956389057855526) (lf 9597722763)) (node (lf 59926403964941) (lf 131951059927056) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821732469624815622) (lf 1144014369366638646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 7305586267904576503816) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79724123619464) (lf 3309943) (lf 79724123619464) (lf 79724123619464)) (node (lf 1080959579624636560) (lf 8855446047466539712540) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 53331750363153) (lf 1130485978969063432) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171752) (lf 134149814779916) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 237595) (lf 819747502097350696) (lf 237595) (lf 237595)) (node (lf 101717107859607) (lf 100066832859176) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 1044920335768289302) (lf 778333) (lf 778333)) (node (lf 1720444884563509310) (lf 118757322850326) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 10000375941) (lf 3457321) (lf 130857453863016) (lf 10000375941)) (node (lf 22542605918217) (lf 15033172003) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341871) (lf 11677630510) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 1130538758749208632) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720901) (lf 3391835) (lf 1062957271447371844) (lf 86321394720901)) (node (lf 15906349229) (lf 6420241642551826022428) (lf 15906349229) (lf 15906349229)) (node (lf 57730333745223) (lf 963875879145603136) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939))) (node (node (lf 3556941829) (lf 3473791) (lf 3556941829) (lf 3556941829)) (node (lf 8929043885775664726162) (lf 8264925058224903012382) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 1044920334828765192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896947) (lf 101164599672846) (lf 7986896947) (lf 7986896947))) (node (node (lf 990878240020267148) (lf 11544059948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825655861) (lf 123156577386536) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 13154607172) (lf 1810525) (lf 1810525)) (node (lf 141303419248833) (lf 1153012774138593302) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 7969741127546529169444) (lf 4764917767)) (node (lf 11342766217) (lf 85771570872336) (lf 11342766217) (lf 11342766217)) (node (lf 1441187619047702584) (lf 7896071253637961613364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 138004279394384) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 3309923) (lf 1153056760509939822) (lf 25840603750411)) (node (lf 11745452175) (lf 810733700471226396) (lf 11745452175) (lf 11745452175)) (node (lf 110514274869385) (lf 1144024264971288648) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 7305793433487435923464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691241495) (lf 783715955829489692) (lf 3691241495) (lf 3691241495)) (node (lf 99517816152213) (lf 900806792530427934) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 137998105182220) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 747675608838094862) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1335331) (lf 98966985932852) (lf 1335331) (lf 1335331)) (node (lf 105565532881064) (lf 7084369473998944649260) (lf 105565532881064) (lf 105565532881064)) (node (lf 8523603999) (lf 16375832692) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 134152767569976) (lf 1204357)) (node (lf 99517413499013) (lf 1008911876090257472) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056363) (lf 8855446056262632734764) (lf 2056363) (lf 2056363)) (node (lf 123709958095064) (lf 1130534359360454692) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110510650499205) (lf 3162439) (lf 8560181053094384680996) (lf 110510650499205)) (node (lf 3154468875) (lf 9371756716550672252944) (lf 3154468875) (lf 3154468875)) (node (lf 11953868501719538221060) (lf 9372026952319524274228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577847527) (lf 140754334679156) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 3408241) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953428137) (lf 8265042150715703230492) (lf 12953428137) (lf 12953428137)) (node (lf 15839297676) (lf 9372026971011221946454) (lf 15839297676) (lf 15839297676)) (node (lf 17114718443) (lf 8559955859918876213260) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825393673) (lf 86867056287774) (lf 3825393673) (lf 3825393673)) (node (lf 30239992635415) (lf 94569274638376) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 10066550806) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050110474928310) (lf 17181081620) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 15570108496) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 688163) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 8264961095818015064110) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3391829) (lf 1153040263003439142) (lf 1155085)) (node (lf 11068532865973856059428) (lf 6715326497336932417564) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512007) (lf 9371909859828724056118) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 91268592222216) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 139648446742556) (lf 1466419) (lf 1466419)) (node (lf 1513262256791027728) (lf 1130493675550572552) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 141303419363565) (lf 6789140486433576091660) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286299) (lf 1008898681950502947) (lf 1286299) (lf 1286299)) (node (lf 105015642742935) (lf 8265042157312772997160) (lf 105015642742935) (lf 105015642742935)) (node (lf 778267) (lf 1098963531296833558) (lf 778267) (lf 778267)) (node (lf 141304358953183) (lf 135249997512726) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 134156257230956) (lf 13221666949)) (node (lf 57727112241161) (lf 16107462768) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 117659421818926) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 1130531062973005892) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537279629) (lf 3318163) (lf 1062958370958999622) (lf 10537279629)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 1144019866924777536) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 878296495001272336) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 810734799982854174) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 1098963530357309448) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 127552879132686) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 810743601377476654) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 783720898799976492) (lf 35737953542185) (lf 35737953542185)) (node (lf 761941) (lf 16845946950) (lf 761941) (lf 761941)) (node (lf 1157564758318907584) (lf 972859988790345750) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 7231952429390097743908) (lf 11208302727)) (node (lf 128104447402121) (lf 9371657637358869921808) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575609) (lf 9371810779537410097204) (lf 12953575609) (lf 12953575609)) (node (lf 9003074085041038983332) (lf 1044953871208480856) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448981879765196806) (lf 3228009) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16040452263) (lf 98966515908636) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906181) (lf 131954818023496) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 891787498379329544) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371463) (lf 864780749122306076) (lf 47830836371463) (lf 47830836371463)) (node (lf 101716973625493) (lf 963857187447930910) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1130512367651176462) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260727) (lf 1098956382189256718) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (node (lf 516147) (lf 100067101294636) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 16846340214) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 17181212708) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 13153992772) (lf 1204359)) (node (lf 8412526040113757855906) (lf 13087801408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575917) (lf 9372026947921477763116) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 828753601303609382) (lf 843877) (lf 843877))) (node (node (lf 900799099506311300) (lf 3293511) (lf 8781623046772594769956) (lf 900799099506311300)) (node (lf 11611234443) (lf 105562780467216) (lf 11611234443) (lf 11611234443)) (node (lf 15369576645) (lf 8265006136212335362102) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 1152998479547695112) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224988445433233416) (lf 3195253) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16174817453) (lf 1008892084881096732) (lf 16174817453) (lf 16174817453)) (node (lf 14966907023) (lf 139653010145376) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 101164465455116) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972860937) (lf 10603487262) (lf 5972860937) (lf 5972860937)) (node (lf 93694038668630720082395158) (lf 8264925063722461151272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 1130493676490096662) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056427) (lf 7969732111551181389844) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 16509747280) (lf 4630618117)) (node (lf 100617059360903) (lf 139648916504660) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592311) (lf 7896071250339426730030) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 138001057972280) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 3539285) (lf 972878680488017976) (lf 24740957888517)) (node (lf 11611234469) (lf 86871887822876) (lf 11611234469) (lf 11611234469)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 9127460872) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 7717969971) (lf 92369580261406) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 1130504670667014152) (lf 16309215443) (lf 16309215443)) (node (lf 17248952559) (lf 8560027917512914272268) (lf 17248952559) (lf 17248952559))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 1008898681950863400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 11007123492) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 7231862349700968775702) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 135255903092846) (lf 1006706695)) (node (lf 57728185999369) (lf 17046986878) (lf 57728185999369) (lf 57728185999369)) (node (lf 17114325175) (lf 9371954891426951331886) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 138001997496390) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988677) (lf 3473761) (lf 1062968266563715152) (lf 11610988677)) (node (lf 61027123585063) (lf 783712102706954268) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259970569) (lf 9371909865326282195008) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 7969741112153366380552) (lf 7315742765) (lf 7315742765))) (node (node (lf 98966516703378) (lf 1008895936393117712) (lf 98966516703378) (lf 98966516703378)) (node (lf 64325255864341) (lf 9371756724247253647390) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 140754333794312) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564565) (lf 135249460641806) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613777399822) (lf 95663149309998) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719541) (lf 7084360466799689891884) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 14496784472) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 1153049058022850582) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 8707691955289546227748) (lf 13355835527)) (node (lf 101716168319113) (lf 92368640737296) (lf 101716168319113) (lf 101716168319113)) (node (lf 17248559293) (lf 963869282075836468) (lf 17248559293) (lf 17248559293)) (node (lf 7047274567) (lf 1130538760896692312) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 3195245) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 7896026204447548293148) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258756) (lf 1080981565829988436) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438324271) (lf 1062924286098538504) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488007) (lf 10940022812) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322458773) (lf 1144001175227105310) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 16845537300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798700558169410289718) (lf 1153052356020912142) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 8855301941074556616748) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 747687708499165220) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 127554489745446) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 135253084520516) (lf 1335435)) (node (lf 1368103) (lf 13422362659) (lf 1368103) (lf 1368103)) (node (lf 4094074909) (lf 7896017207143898185774) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 137999850012710) (lf 942183) (lf 942183))) (node (node (lf 900812294115631236) (lf 3539273) (lf 8781713118765142343716) (lf 900812294115631236)) (node (lf 8633859947400709554314) (lf 9664364560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 7969660047360073564168) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724190736521) (lf 3162487) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174620817) (lf 8265105201110486532124) (lf 16174620817) (lf 16174620817)) (node (lf 15973531790) (lf 1130481580922486792) (lf 15973531790) (lf 15973531790)) (node (lf 62129856946281) (lf 118756651761676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056275651919880) (lf 1144003926154002462) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 135802102669491) (lf 8264952085320225423400) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034163414) (lf 1130512368188047382) (lf 15034163414) (lf 15034163414)) (node (lf 1711431637323710524) (lf 91269531746326) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 130856380121176) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 14362632278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309039) (lf 109962840309806) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1130533261190987832) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 3490135) (lf 891820483728162884) (lf 95117487743115)) (node (lf 12684992677) (lf 8264898035527627112476) (lf 12684992677) (lf 12684992677)) (node (lf 40136939708425) (lf 7896107289032050409536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 130851011411976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308936883) (lf 8264916051025648255006) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1130512367248523272) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 1153011673955860492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85837127663780156267462668) (lf 94568939421740) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 8265105207707556298792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 12348489755) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 8781388851895389683734) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 17181884534) (lf 1543626759)) (node (lf 101716168335525) (lf 6346382602065745772560) (lf 101716168335525) (lf 101716168335525)) (node (lf 9371810785588483047582) (lf 100067638165556) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 1130534361642156102) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204107) (lf 3162467) (lf 1153051261475323992) (lf 17043571204107)) (node (lf 11142328842320922066958) (lf 95667980976156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57730333745161) (lf 131954281152576) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429734148749317144620) (lf 828737103596027912) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1237015) (lf 1144021517400522768) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 9371765731446508404766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 738675560435449868) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443654372) (lf 7231862345302922264590) (lf 16443654372) (lf 16443654372))) (node (node (lf 999886538786652302) (lf 11678277678) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864792845495992488) (lf 8264952087519248678956) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8523620447) (lf 15838961772) (lf 8523620447) (lf 8523620447)) (node (lf 3260675) (lf 108862657576996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1153022670682914852) (lf 1122313)) (node (lf 15637881001) (lf 94567664025616) (lf 15637881001) (lf 15637881001)) (node (lf 581699) (lf 1144013269855010868) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3162479) (lf 11745239183) (lf 11745239183)) (node (lf 11745468561) (lf 7379562406379015110684) (lf 11745468561) (lf 11745468561)) (node (lf 1044953874296242312) (lf 15033172052) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13503584177088541573166) (lf 1153040260990173192) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 963857191810515078) (lf 774708756708950046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002839869819446395028) (lf 9371909846634584522782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1130512368053829652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 101165002326036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 55528894341157) (lf 12215148598) (lf 55528894341157) (lf 55528894341157)) (node (lf 2056381) (lf 963864884029325356) (lf 2056381) (lf 2056381)) (node (lf 53332690018385) (lf 882795697320525860) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244301) (lf 17181229094) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p38078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167a930c66923ad44462429110a4bf0e5492548f390e623cc351525d8d02155c25347f7919e1fda92dc06d01350ef634a807109690eee1dd84010779496632e86bea36307a48d8524b83d6492a92bc1eb0716093411791e10d5149564918806a4a7159c25a5251801e002c0be524f801605fa926c63f0c620bb403a823ca49719e4032822e870713d404e437f87060fe41bf52498be212ac2bb514f80fa453a923c5eb0c2149162fb87090f6d456622d9158a487106c2128bd6830b06147bf8197200d06160ca819b1f0906060c280170301490692092431fca0944804524384aa095c7ed52419d763ac41298eaca47f41747f783591f1d48f674e8ec106b23ab291dc1f10092085291cc43b0bc2469a91bc3d518d93de67bc8f85200e062c7d34f79a46e3dfc0c98f78a46f06640c68fa08ed304bc0a947638ed218a43b15235803a030c88b5233856648c649c884f9226213a917c6770d4d48b614482e0a45719b410e5229814e036a0f1c3fd07ee17bc0f152278202009a912c6ef0a35090622a84590481488e22983b4a44304bc0bf521f8c4a4876313871aa20f441c170521b90e623ca90cc665227d485e3eb88ea840707a401a82ab040548560978158a427029c08552118be217123c7c7930f990d1e89a84130e9e0d1a3c5c78b0c621e3a897c1b1225e1712907c697048148362ea91b28c2b16cc28d41e18bf20782309c6150b66184a438c3f5110221c2905c399128a21964958864a4131a3c3d68788a2b711648ad52078f121e1c1d98578839706bc0e55205889a1c6a901c5ef0c1d245e4978916a40307d414b8026a3bf01748ef51ff871608ba3ebc7d7111e12928fec0190c8547ee08a9034a3f31a14252c47f094947de17887b10e3547d623f8069094d246e483891aa3e70cec20951f187020f9a8f7c04f02a947b60f986930c8547ae88687f2a3d304dc2af853ca3cf17ac28e51e580d646b28f1c92f0fe9478688688ea9157233c45551df88fe1294045888f125a1fca8eec4dd098634fa6c4ce4506a636222a3c54723b724dc458c92b1161476638c810b0a39475e24284f123ab011424e51d38c861e548e8c74d0b89473e2fe87d2a39b1a1c35d51cb801220cc49687d4a3930fd443a894110cd24ce21c84648fd324cc3f491c791a6180a8e2c41b0f31124623e8490894311fc25051c390664706496888ea37f16e428651bd83d2080a8ddc06d012d46e6038851ca36f10843cc51b588fa192c2678490a36717ac30751b186a6193401c8204a35f192c26986a6a35b0a54055810aa35704bc0aa51a98bf611743de51a7a33a180a8d2c7930be61e143dd51a3835211040b381d4a2f310e48bc51a18836172c2ee919f8c0a4676234919b91b2236c43e5199836207828cbc5ed0f261f148cac4510f79464e3f5882a84ef069c3018543037505763cb85f70e1e1ef420186d082af055c007815c813f07c4021866b06e209dc10d409d813e002c04e47db80da02723ecc0090fb61f628c8c605231f1ea48c6d0f311a1205e4958816a317116c3df518983e60e9c136823ea30f19341014f539ea63d141798ff89ea70bbc1768f52a30b159425a518383e61a34134823ca303197435d517f8686104a8bec33b076d45ee0278158a2f3106c2345177925a23aa8bac12f03051efe3c987bea2e712140f88051004d24768b886a691ff24b447f47e38fc624728b8c8ed106b24bc41a516f8e961e328b6c34907c145860988412907701341bb81588fcf1f9c41d40ad836a02b2172c2eb05ca104a461c90711851fc641886050fe22372413d161104d45ae3c982410d261a5c3df51698d2e08fa8b3c1f30481459609a817ca2c704bc0be5161928223428afc5192045457645f8604a2b717e40d8810903c5452e0d7914aa2b31e4c2fb87190f79455e0f9869904811ffe49187fea29306bc8a448f9924623e28aac74b0ebd454e2ea850ca2a324bc442514f8d3208fa45cc9411171453640e88d2909b24d442648bfa1fa234a45ec8db117d1fae3f588bca29717648a4c42d0395451e44588cf107143b62ec90eca28b217c495881e8f731e4c3dc51438d4e4506442892f11d944fe36586ec921b243439446c390be24ac49b46c18d821894361493f8fde24ea488c68f0f11243649f894112191fb63f68910a24b108c892513da1e624c289dc3eb073144e61df840905f144de06a81caa26b07d40fb8412a26721dc40ec935103944c688d8464a25f04dc0f0485d926a2172896c4890b8944ae29a855aa253035c10782cea24f1b6c15951258ba6448e36d879ca2430cec88fc295085e104a88ec1a70ba606ea88dd0fd10ed4466104832aa22f072c0e3843102b1445617083f30731444e2e9879aa22319a424e510f90664436496883ca21743bc23551099296119443fc7f110fd237e3eb88df0c45441e3d4894710ab244c42a510588b611343e5485192822142881c12f004d44060d881e2a1ff1ca43ce890f21fb24d449950fb835210ec23481d721f321d487bc941104d43d64a4882f91b620ba879c941127d43c623490ef927e250443a50ed835e036421981ca904710e4405c419034e11a405a887d037a1fbe3f7882288db207449a880a839306bc0e4446b88da0fa423550eb834e173420c81ba8c1306a42f0843b03a9181e30485a70c0d43a61e5843708d5) (ReplayFast.packedGroup 6 0x461a0ddc1a7037507460d481d083af06a40eb48cb8bb244da100c1e90401081e0f48206840b07a410241bd834e06f20dfc1a7037d06e60d381b8891b11f4246448f88fa123a24ac47d092907660d481d883ab06a40ea41d38352074a118c1eb0461129e23f84a6845b07ac116422b83d608aa254c47f09512206269926490632204418482591022092408c881102121b646d886c916b236c46c487391b622d240cc8db10310ce643983388fcb21cc3f247f990e61fe2434c8cf10d11f8646787e0912f233c44b4801919e200244ec9131139211e4898846901f244c407489b9256226a42fc92b10bd21ae49a886a909324d4424486f928221ba430c94110c11f7e48387de9193241c492450192461402454c92311511ff649787fc8fab24b43ea462391d2188a463c8e70c45231647286229147238c31145b1919a16c2450c8c90b6121be46285b090db232c2d8486b918e16c2280c8a10a0121a6451850087eb21bc1fa485b90d60fd242cc86d07e9212643483f48673216c19c47df90b20ce2149c849052500263ef80088fbb1f7400447d58faa00223f0c7e100111f963f28008a4d3198c93453318c6e1bb2955c06325554cbe2eb9202a51701a494543bd890e0ef2120c1f3048148ae0f8922a8407194c10151e9891247a2922c793248947e603491f8a363094c8d851958f26465209dc1b302750a7e0fa829e8f6f1e4c3db47bb8f261eea3dec7930f7908f60f9823c847707cc11d41c5835e07120e3c1af038d07360d781cc843b07c410e421b83e2086a10bc1f1042d08660f88218847307cc11c46d18f2e1b4225ac487096914f6244853c842b07c410a41df8362077a0f2c1b103c907760d881dca227109c889516980f245a2956c5f725594b8e34a92e2a31301e48c452a983ea4aa28c1c0752305469622b91a4a3531e4c8d4515780fa455a996c40908060eda3edc26702461f6a995c26702460262994c27d264f049404a532581e2009a982c4d326094c8e13e87daa64309ac8a7531f8e961e42117c67903d64c04117531d80de07cc13382ed04794c6e13e93198246025298bc71f0d41186637e86190d454c56091927ea4cb00ec93253138cea4c0492f52b589d6121c2b283bca2ef16cc28e483d8cee20f48bb922ea243114c890447588ea4ad2988c34902b121164398844a56f1eb43c5488f849a4ada41ec1eb08fe20f4447822f094e0e142a68182a61f0e6c20948079246201c075530d82160c8c909832b01561cec16752f38d1e4bca985d1e10d494c2602284f124b54c1e33b9216a60b00ec8d7914124c94c0e12691ff26034784353516983e60ecc8b4526da4da1a921d4c1f307521a5c11d52ff8bf2146a11fc1f3047e08f41cd82e4a46b176491a529583e64a52457c935115d499623e864b24c94bf6132914ea5f744cc23152e988fe4ba297cc2c90659124e23e8492a5ef192435352f583d608ba95bc1eb0cf24ada954c6cd25514a160f592ab05b24a12979c7ad0f0d4bc6087808aa41f01e40f983b3241d4bbe33b84a4a5db1864352514f83e6453a975c103004d4ba62a884a6a29f0e9c8a752e78c9248ba94ac6972529486e3fc921b0d494ab638c918a8ae315c4956525380f6494a972c5170b894b8e243807b0aea12d2970c6c711c31bf43118901125e238296ec28125b94a4e1409292920b24944838904a323177c8c852df88960ee296ec7350d7923de49788f6a5b719542a2875ca5b3073c0bf4803925a200a481c92312054b5e020809aa513197c94452d58f824b4e2f6861090cf250443383f4a52f1a2c94b52d18572049a967c42f07014b3695c92aaa597185c25252c98ff221cc44c84a388fe128a963c38925154b160208096a50701a4941928aa58707cc8a752c180820252940c06925014afe03491ff25074a0c42252bd8fc61d7224ec48509394aee25292b981da4954449529b8d121aea442c885125e01a494d461b8c36185c95bc389045d4ad61b583e6a5034a0493b91ff83d647fa959c6c70dbd0e961cf83a505714ac632f86ba83c3078490952538d16121c2749252a3070bb48c1525d88fe0e5492e928b24ef49dc44b52af8a0a171294bc65f252d4ab62b585c4a30b121c34484e923094aae33e84a4a5530b9c15d80ab053d4a9e2fb87bea54b09a439c86baa547139435e43a3873a0e8c20952a1925e2384311488b83e608fa3f1c7e31115247e496891ea53f1a2c272929d8cbe1afa94dc89123f14a660f5805b23ff1a0c8ff529789ca1ae294ac3a9047d4a262429288a5271cd43605291903a20a28f1c29d08251de68f188848eeb07040ad461f8ef2187c3ba528f80624752944c04f25114a3634682690e7a1aea945c1eb0d0a08ba8c4c68d23114a26277849ca50f1eb434281eb08fe48243c586370a9a1c6c25382d1250b225c93b822ca50721cc44c91f8a50311fc340854f094d49fe13e809ca4fb117493dc5fb233123ce4798844a49719e41c4924b23c249c215cc2c50572104a93cd151112149de46788428faf1f5c44152758d1e1eb490492738c6e1c6a938c6470d4d158e2b1855f8abe1712485c8450d8e1c7c439890b0df949be353926da38223aa935c2c5038248a2934c6ed0c6e1d7a8eac47d0caa14fc249457f890e139c8ea457d8afa16ec2bf52678e9619a432152658a82124a931c5a50956)) (q (ReplayFast.packedGroup 6 0x3eee84c90829f6b1a9c30b86490c961c8c7e090889f67017c13e8243096e139c2788fb320e241cc46d91f9126a4a0c83e91c120f20e1434788eb120e45bc83d4fb380be223c421889723f2064c84640e181c23d0a7c8c8eb1b2f47048fc40e184fa090c0b284b71fc203847de8fb31f6a19e46cb8fbf096e3ee48fc91c111d64a0c9a2838500c23ef430b871d230e3f0a6cbcfbd1f6619e4030827d1b2a365c0498091048612dc27584e71f761aa47db869521324c148d783851ef623b48a88fbf131214547888807900e3e4c7c885c49f271d343c64f9183860552403c01d026604c42e281c301b60b1415c815706f61ecc98f40e182ca090c25b80e1100e3e4c1218f9120ca418c0318f978cee1294325926e9f23492c03082431f2e3e4497a508b8bf644027e0d0870c32422a7cbc843221a225c47591f92102381632586a6900f03844038165048612dc7028f93a11e41a49418f91870a0604799c5f90a39381613e8243096e3f84702907120c219dc8fc91c111d6141c79690769c0b090c25b8e0520ca018c33b84a5238223ac938850720d538169258e049e5b191c39286a49c0b018412184b70a0e38141c2838b1fbe47e449a91c111d6185c938871d2142427c8c390a29c0b018411792f50c8e210c848889723f103864038165011a12dc27584e701c1287683a86791f2503861218fe101c23f9209bc5d50a1503867ec81eb00c219e450e908308fa192c84c838503060604094812f026e17e47cb803b0922220c443910d0faa22a470280e1045938167038e050b8a142429887252129287633c80611fba42649828385030604bc7be480784fa05940468243096e3f848fb929325e6201c5b48a1d20ca3f048314a1d83d649ac50e847d21012da67998f2d1e6247e432591c111d648ba50ec0a300c2492c9359081006e2da2403c4b704864a4c04684f125da06644038f331e5a3c2c0978a1d2505201e08880a3268241947c880630cee12949108893039e201a9a0d26b1fbd4bce838906124d63cba976d08d20ce49ac79a5293a11e41a479b926b80c2028c08891f92506224c1c292550302073c07551f784fa059404684eb1315450e33c9142a133192c1174b699312220c88687d525ea04a450ec3850305262e6118f7d1fb606647f1416582ca01bc4c58a1c8faf41d479787d720dd2876903926a9317099c0b24989806e46d230cc74b25e50ef632a849282cb05949a7929282cb3d0c7ec91f702ca0ef404e810d0c3204947ef805f23f2224c92a898923ee05a46754989a13203aa30cc6191f390ef60b291f70c3209f41218f9d1fbe3f649b38fda82cb47dc30c8fe100e20ef404e809b021a00a4022803f268e3e7402f8a1d16d2262c0b289892133028c7894a1d80be3f947ec816102d23c4c7ee81eb143a028c9a043bda3ee01c499b83bd04fa42647f04fbf9f7a3ecc7df806105b21c8c1168841221a240c47592ed0df94d761fb83bea66b4d7407651f78b4247da925c6790d0a423a8fbcfe1249601c48fb9334a5274a4c28f536d80de099c04c536b885a07229b4c45503b94d9e1c49282a13342647ed4f93a0de3e4c83a930520e54d9619e813aa6c71ccc35c536184de01bc04c535f8bb2071a9a0d34123692626075898926bb49543ee47d7806e46d433b87d6a6b7099c03792669f8319dc03180370fae46d2355c8a9110d1aa67de8fb51f6e3f047d9864b00c2250230bc6ab0c2e1aa29acc5ef03bd4d5e47586a0a6ab3f7c7f185511f394d4e3328510a6a31cf4360534f80e247da9a6c6870a3d4d2e2fd81e4a69323a428f4e019c02380c2e2513988a644e29a3c5f903bd4d161c4838b1f814b2e9658490a687196c39686bca6831f54441461980da186492bc00f24ad4cfe7a181111e254cf68a09338a67743dc0ea53398c961a9299bc6910969186630c806d1fb609f404d53359fca13647f15333a4ee4a2a30cc06d01360a0430c532b80664c6e2a0848ea54b4a948fc46198c3201b47f08097263601b413381251e86495c7ef8fd91e26018c094812f08fe07ac8fc80a31efa2244994c0330fb14c6e03684b525c6481c3488f4321333f947ec8fed21323fa2611c12f24ad16ee2dd851c8c333f8430c806d012e0f04036828104ce0c7c1828f431fca3f6492b84c3099e04bc7ef8fdd1efa12d4930869106fe3fac7f483570e460b6461146198c323f82925cfe309823f7a30cc24300da0a04133924b25c6186426c8fe4a6071cdc19252e7817a009a96ec5ef2201450e01b864b228646d2963c5d7038d492e925908d0986424a952c899108a08b2943c7330d814a162f58520a4d7147c933c2ef24cb1a4c11e525d8bf21174880509980c21c8c89346199ec6424c833909900c218648ff525782fe060c22a90978bf2440230cc67900c2210c44b8619211a130c2524619a21a23ac42089030cf212d43488619212d492e26c84c1211d481e34c84b4a3ef1a2c25a46198e460b6430c51878d1e4a1a13bc5cd04ed45ae331875ea26f1a5c903423f84ca08fa893c67924ad445e0d79116928319e498149358cfa4a12497c24d249524b60f9916a92571094893492580ea4caa491c03f2651244e035931a920f131c97348e98d0e4b7230dc0650c35239e32d92a491cb048493548e3890a499a46dc06924b9236603492c6919f1cdc8fb48cd83d2) (q (ReplayFast.packedGroup 6 0x47de3ea87fb0175461e24891410d4945be01d83530409459e27a804304f6496a8a1c06507124bd2450c8b11141423e01e84bd211e0812851cfb911d9428619d84530771427e33084ed0d161afa84cc0d10a1d425613d804300de41ea848c6610431423e41a88ed245d42364788616a11300f432c908506a6421e44687e7040942162a08492a1073e4435242cb85960852840c68726c541f632c91bd228e124a83dc68d0cc241e6445823d0436448410c50738cda086a838c66d043141be9ad851ea0cb0b0410c506380da02527efc67912393f7602182149f8319e47dfd1b10c9a24727dec5f10a413eee037826701293ee641a82049f6f01c427680989f6b17e48cc4fb3808a13cc04c4f9d88623e662ec81c89f2b19343534f7b912e23c47b2c6791c093cfe01e931104093cf633c824f04593cee34c80ff04793ce65518aa50b0a2a7a79bc6150a190bde17b869322cd3cc6097932524413c4617b92649e17009c0b9810a9ac34cf44c4474f8a761d3c09d4d5f80ce4ba2366c6cd0a29229e01b88a696d3180c43588d2914f14c445388a522a247049654a1d86760de24c5c6970479230e14e8642912b154c3bb472d8cba4a3230cc5bf0a39059693c92aa8007059430c800300de499c24f851e8c33099c00145978d9e1456054829e82cb000c0378fe104ce0594354933e82cb000c037826724ce145428f816509da3f92297d1410d4114567f081650006099c03792670a2a12dc7ef84e71fd23f74339864b0d4223bc45485308a2b3f843918fe888eb162c68643a3889e425a077c6870cb61cb435d40e18bb24daa047c6ab0a61000e7a18fd90006038404780ee82531cd48e6408f82ca13d47f18fe102ca07ac03084b723f22254461851511221ff48a8847f09da13d423a83a3011e04947898619014600dc05c87d9036e04a40aa4475a67e00fc354801700da3e749aa84750b2e064c0c6853f1fb63df40ac83731fd511d62958fef0e7a34321d1cfe102ca12dc8fc8893115213b429783a308ea3e740c98fda911f22448a887d780764c6a30ccf7d26563c4a28ac4f31fb90e8e0368a1c81df059400184ed1fbd000e0018f4281db115c20940038c3203b407081651fc23cf47ec84b724963f7c8fc91c111d61f5c001810d267e3f947ee8f2f0c963f9c35082c90e3a3c441964003896e492c23f91f9112222644499255238223ac1d18fe5096e47e48e088eb11264954448915100c2492c797888f024a145407780eb05a20b6400191b5210a421c1648731064d145609285151f39223e8fc889122a23f744c48f128747211403081eb00da1aa499f8f371e5e223c07780eb05a20b640518d611abe3ce479d87311e7e11e41f38325085e0f9415d83a2911f454403081eb039e05fc0c0922102520e1411880e70fb2223c798803b1e15223e4c480331f291f5e3eb8fe523f22264422924b1fb601844c5888f1f6d1f5e8fc889324aa226423f806103d601b4354933f0fae3cdc126926b16d13d8e23c873706553d8623c832c9317192c12686a711da23ac8a8898b131201b43548b689e7b13c47f146199e863f640b280ed0b0613dc070924b0c323cf47f24f3780da1aa479b80a301d6073c0bf922102523e6401987e49e7b059425b8fe11e7a4cfc7ef91f90a0e47047f388eb1e5d3cf67f08165096e3cf423a8fdf1ebb47e444988a90a5d11d61e0858326aa3fbc23c8f5d027a2a8c23a8cd522ee04940e5846b164621dc7afc81d21d53d767ce818d1ef93cf603686a9267e3f7c23f91f91122224c92a806103d63c4c05180eb039e05fc910812926523df279ac6490d41186630c8fe49e5f191c39286a08c3303b430c498b80c244348e0888f23f23ee2401d0ef0f5118660b284b700c23f7c7ed91f9049a470449a928111d63fa47f689071fd618647f740ed9fb203b47a1439d873a060a247c065111d03b6070848f02ca01c425b8fe11316248c99f8fe500c23c4c0518989006e220c44388030ffe22a407680bb0a620b44150871d064a3c4623c8fee943b495c04a498b82ca139c7ee46a9807e4c9a247cfe5091e09347ed448f82ca139c03884eb096e3f843548923091e424c84191431e69123e0388923091e3f747f280610cf2192c8d7822f11da23ac1c29151221a26241168f1105b23d6c79d8f3d256e3cfa247c071124601840f58fdd08fa262c79b8111014600dc50e8883114a123c2c8852e943b200c3ea80eb02524b624c5c6790c9646bc982822f11da0e148a891751eb91aa60b284eb1fc63f840b284b709ce018427580e10d52262c50e81251fca19e47da88ed11d6454488692f51ebe262478883891e5d3d7e7db838920dd28764c586a900e2018404a80411fca19e450e91e11f693d764c48f0a8d53262c354819320de41f483a8f5b8c964c4a4c5c0711315287633c8a1d111e3edc9828f7a81c30a04070451582d22a8a070cfe501c209f41218165096e14547ad8f5d00ca19e444783891086225c11784b70c92192c7b28f5f24c2139c7b192e91ec1145607081651fc214547ec4807894a1c8c93645159f663eec13e906f0c9637f46fd867900be024c0488243096e1a9c117931311da23ac1c2907d22a244348e08989045a47e479782d920e241e42758a1d0d2a14544034fbb80be090c25b888f0712210c44b91f903263eec27590992101) (ReplayFast.packedGroup 6 0x388aa44c25304ae34b2a2fcd4704a23822a2dc7390d1a517a965c1b503620bb408542cd8cce0b3410c4003a8b6000c6dd88e78d1a239a001c0031b82090c12292caa8b7000c1218dc11bb6094c965d45b1b6d000e121945b000606cc0d88d9100da05fc0be83ab074e36dca4587392595516e02193e2a5971b042df85c309da13d42bb46198e72196c9654003800600fc02291be8007057c12185b92912244c30c809b0d5214342df85c309e613c4a2d84e70af207cca4580028c3301c44898618a91736ec1248ddaa913090c9f1c2c327c54c7e335931ea90f220c168910d045952164b380b5136d520e88791bca90312fc252547f835e16e40da947d81b651ee025850aa8f31a2c35d546b85da01d4933946aa8ef091c0455475874e08e2a39c5e703ad51c66dd824f1bb551bea3485b90a2151b6323824f0d4951ae2df92650a3551a639d8df2a8cf174c213879ca8cb43e4233526580fa4992a31c4dd0c9a09549895461909e21ea96cc4c525b1517e32d86bca8bb121c28d51db8292476aa2dc1b3036a12140228026a8b31ff405d545781de146aa2ac68d0d75514e7298d851c820ef41b88e849b0b383472092f31b0909b6346826d0d750876026821ca8a3090c35d544f89c612d295dc0632575513602e84a682b70ddc0ad544b836606bc0aa54498fee23c4a23c6750d4d511638f86a2a887135c2484dff9bfe01440228d2c9bff34e40218dfea883172ca1fc5e1281150f6346823ca87715941dc54398876119aa1bc67723bd50d64669433906a23b4351543182d2074a83cc69900fa41e21b8c371042d50be2c78a9aa85b1b843728642a85712242438578a853172c9d654278b9a4e42a12c49909fd508e0ba8179004d50862d2857c843b0ddc10e541f890a142aa0ec4550bea05ec8cc541b8bba177c66b54198b9a500aa0bc45502ee0772a06d40d0a1550562e69403229a180aa09c5cd28064534302541190222372a07c1cd2222143aa06c66922221274a05c0d5039950260eb82b5904e180a158c2b507da0ac2a03d0f321ee11249f281d70dde037429154058be2148aa01c423016a06f25b2c5df0bc22d928edc5cf0eb61e7c8ed854aa803158428e454b8a6a16242a553ff88ae17dc3dd46c3882e4f2a1afc6c306bd0876335821ca7fb17c42598522a7f71f04385845b0f794fe687787a6a7ef173c67253f5819e071a9f9c85105b54fc634b823a86bb1d6c1ae413b8a7204ea9f7c44d064d4fb6259851ca7d701d411c53e9a5c6481c1db53c3a78624da9f3c6f527cb11242f387a8a7c7199c10c539f827a4e7a939c63124e54f862eb91b2a6cf0a249b353df8e9a14f29eec5d725a54f6e214847aa5a71f1496953d990ce212c15753d78cce085a42bc82f10ad4f562eb9246a7a7175496a53d18dea1e929e7c42d08f51c9e14489311272214442787ed05ba0abc1248726a79b033c8a553cb85120aca9e4c70d01fe14829e3c5cf0f354f162f48610a78722c42a553c18fc2231a870c76321c14efe21e87a6917b10843ad879a8ab722f42ad53b98baa183a064c0c927714ef61048378a7771bd43d453b9817e009a9dbc0f501594ed619d837ca767446c3cd53b18cca12729d7c76b02be0eea9d6c4652757446c3ce53a98f82184a9c7c421271e1e6a9d3c23b22ae1c5428f53a58d2608ea9d1c433274522de41288b6a747175c9c153a184120dea9cfc75106f94e7606681c4a737175c9cd4601927622d4300490d921a1ea29cdc7c7248d4e6636d912524620aba42cc3310442216442a82dca70f11649c3539788921e9c9cad0f503ad4e4e3b98d0ca723050c0dd538f8d860d729c6c5d726d54e2e1528848a7131dcc3d341bf829a06fa9c3c0fb25b922f645e8948a70b19ac10b5383819a072a40ac81d10294e060268214a293057c3b583b89f8b198410b4ed58bae4522753c5d703953a96407882c80b30164753806900ce3a92753c0591daa0194753405980b2016c02e8fc4a6ff19840218218a69f13b49a752a38cbe4a8a9bec03d0e02451c8ea510380e6440a9bdc68504594de6994841285ef01d417b53778c9a00bc3fa87f3106a443446682051e7a107414493758cf2016c79e92f5066210fc9b9c2e110aa21621dec54507794dc608691de9e2301d4788536f8cf21a9a973c679235d1dd6023877502b644d4973536790ce212c159402d805a1354842536388e2104a9aac88509214c6e336931aa68b13a436052f3809a4bca79fc6591e7d4d062fa91008eeb011c3ba50798cda014483c4769809a0dd410a84330ed14cfe026866b06ee086a99ec4e30939423604587f721194cae14f8412a6531b3c14f5327826614f2978c02b00ae4bc2992c56709c6481a98fc27106e2086a98dc05109394c4e0158673022a1c8c90dd21b01154c168a084908ac315842ae85c4900f19cc4035111809e444283dc03123bd098e131907aa5e709e433092ed86de086a380c35525d91bfe32e86b88c3b1bfc30e8700a5db195c10252e98cb2124296cc67d005604548ef52cb8d161af295bc33b07714a4e32f84ef0d7d496634584e524b14a3603e823ea3d719fc02d811305b2022c8f5822ca4df1a2c936c4e90d7d49ae15f823f0c4a086c10c8361056e0b9420983a104710afe15f83690429499634c823ca4af0adc20942cb86d20b2a925c06f0135)))) (q (q (ReplayFast.packedGroup 6 0x21dc87e879d0ba6173c8768b16a9930fcc16e4fdf8fa63f7c19494c904860b4413e826504fe09c46898fff20a63b147f7904d1cea1b6c36c910f040153267ef832ca98f02ac14f4fdf896e0a848ac832b04860824132827f1a263ffc8298fef209a1b647ef8200a98b17ec22e87be92371d7448d88c4a247173c89154c38efa190aa60c2990da152fe21b9130a97b0eac8cc54bb8bca075aa5cc0d90a2152de072816703a11c4638886d0a96b21d423154b390fe11a2a58c455082541960249064a95f05c42f281d4a95b174ca01466f892e19baa55d1250ba624fca0154a987aa11aaa53c6db20a5529620482ce8ea71d4c95054a3a73e2caaa50c7050e0e190aa4fc0af022d527621881c8a6ab14a49aa5399884e4e62a4dc4b9260d4c4e26e9312914f12e4453526b84be49aa744c4bd1d1136ce3428db29b2b130c6ca4d3d8cae34f2a4cc73b06e151b633c946ca853106ca14528d8d324a32966c0632599201e2618806a11f19648474d61899e35827cbc4bd1f2d48d60069234a777111c9dd4e538ce6394aa4bc649288d367632b8d9ca9030174a4051db8842476aa18c5e528614e5e2f39396a723107c9c852e7849a4b9a9d0c42f27413cee03e8f3aa5d300d4974507d807a41f21cec13507390ce60f783388fbf07bc3ef429383da0a4a280c4810a0121a62408868a917179ca45538988864e2292cc42724b152562ea8510a92700f4974545b84d2516a9bdc06926f522f62e788bca5471a2c951528f89aa4a3a1dec03b077952460369220a70710cc9c1533d809e4cf2165c04905950afe13882bea64b01ec99248e5808e2392a47c44f25b946de89891b6919706bc46541e58bf20792838c05120e14dfe13d937ea40f01f4903522b80a248aaa46c93d10fe45e2a45c4490f4d4e7e21385d3103a43f40dd939f222552262e78145084e06eaa3cc23324454e262f19388a8e3105c231546b8ba2500aa2bc5e721ee43cc0ea838d0f4d079622c810903c9514e28d85c528a31a542b584b4a89b177c3015353a6a61432a25c7d322b150ce2ee85cd0c054da60bd9368a69743cc3d487a50b5e0e4443353178bca05a40ea530b8b16181a89dd0f710ea20ac43283cb2276118a96dc5ef0f8e1842965c5f9257b03f488052a58c0646343d3529b8bf611743dd52778e1246a292cc5d3037947f6288915da2ba14828e1c04f276145be2ec81caa2bb484c8a3c0770a35421e22e934aa10b0fcc21b8f3f08c50fd621b828908c60fd479fc38705b53cf6021827327c5140e28185c49d1319dc325922f006223b447591512382124c2c4944c9d0b09048cc4e7580b63cf2737c8351e7d394e32393169c77197c2bf4e1789ca12726ffc06d22e936ce6af9277228536be41a82029b4f05a40b58b5c9b47141c6ef4d9d86b208126cac069100d3616a1982049b0309c41be4d73a61608b26a9c389045d353e3bd86429a87371c6eb84bb1b9934d632c8d349a6301a46984d35807a34d249ac069126934f61de8359210d34e600d91fc9a6b12448a391bc9a631a149524d2d8cb245ba692c149028a2982690d1c309491f8e32584908d8b45743ce42cd917e1e72016c0490599000e6ef800300590dc623c87ca80070dc42df86c50d16489400146c58e72196ca2843fd9b6e091c6dd43718e72196c121929a8007090c07783fd0006196ca2f82431c52523c73a8e89048e092c9f182c3111239046c28029042e394c1b8834909aa3a143f1945287fb090c32d873928a9000e39c865b0486515400183fd1a4a34c4a2f8d430e72196c12185bf080a102c2e1929b0af60efc6a983950aa632b21fec3fd28be1ce432d8243036616fc2e181b12536512c005817f28f215da1fec00328be350c12183fd0816348436288891a5a34d41c08d4f0a860d6463e4d35848616fc92c9456911301449f146c580061ce469c86c50cb6090c35d86310ebd1b1669a800328be350c690803b08fa34c40f587390cb6090c6a7865523aa220c444891b2536354c341874325b6237c1ac86c51c2e34b269ac00328be350c12184b70976186469e402d9bbe517c0018243036606c469a8d9503f2199c9f182c3009a0dc40058029042e0d2401694711bfe351c6a18d211a9e192c26990851112246c0c692db1a4a1d0c6a983ab02f900b66ef8d950cce090c1618217069234d41b8945f27c60144026800b000638ec94a8e6f1b02369c6ce8d731b4636cc6d7864b005a15043a192bca29f246c3ae4d81832206246c047e38e861f8a737cd431a4206346924d959b2a522a711c07525953656121945f1a6a000c7048e3b1b2a388c0c88e6e9c7706cc2df85c3036201e48b483a7229e15dc0c34e2384aa36da69ac00328d634d47118e3a9a6b34d4a448d46a8d7000c12193e31bf6090c005946a9bf737ec6a38d31049a34d26fbcdf71a5a34c41228d34a8bf000c12185bf2922517c32d948ca923090c2dc93e3009201442864f618e763d82a47ce29048e3832a46d26f28ad51ae93385bf28d61482704ce09291a351aa2fd45f1a511f8e3f192da9b2b369c12a8d94a917000c6944e1785861bb26fdd48b291d37de6fd8251049637da6fdce17048e37eaa2fcdb704aa376a71dce3b04aa37ea711c25728bd3826a488e23048e3822a48c24f04aa37daa47ce3b049e385aa46cd31049234b2a45c2570496) (q (ReplayFast.packedGroup 6 0x489c880555b8dde556aac6c7d12025562e1f68462ab1317c490355878dc21b42a52c42f294a0de2ac2d4cb21510a7614e86d08d8751843615583895613e2ac0c0e50e2155fe2f290faaafb31545c194bb1a1155ee0fc837aaaf331141108ca0925b11742fd93a5125a5312abbc2910de20b82a66d4cd106555d622b95418e125502ab9c21f01ba0b6aab8c5f70a4155be0889038aadb17dc384915caad72e5c0728b32aad301240e255678956147aab2d48b2ac743d40ea5149a91645240ea55618bf21c34aac555f83f20dfaaaec1d72ab70374290555982121482aabc1f72985555649f9258a2d31c648b45119a1fa207488e9113027a1d4488c550d8ea25432aa9c7970532104a388c1a921ee21443888866a9c7179ca715551a6960b72aa7c06b013155363e683c92025552e36d8289055d54fea9f8adaaa1f543c629554981b20712aa3d51f223955163a893a0aa872cfca568ab491c7238c5f65227820a489aaa0c5f70f7954fe55a94bb163d514e290810528a554f61978866aa7711140eb5539a1fa1e72975c10725d554de2e9842727fe06eaa9ac78507711d3e218833d029e0df43a7875ea8170544a0554bb81ca1114a5d55338c3a336a9d3d3eb274d54c67a393eb1fe1549e1108ff0a7ff24fc88951d1909e2082471d4ad15f10f265e383c91965187630e8d17191205749ff88e30e3a12dc8e887092a16403489d873b0e7a402c80486c70ce61bec48188ef1ca544eea6c92450ed631546598b8302ce44eca5b51d18c3a345c644815d27fe238ca6c841b0bf6117438494c50ed624b4a85846710ea4744a968ff1065e549ca97d4d90836119c43b842f273e2be456d822106262afa8e8c709298a11742fd81b10f26146c34a84ab0f1a18a431b91d0aa5b21848cc900d1b7e3fc40af886707320b5461746e7885e1b9c10882ceaa5711a443b939f165154a603c823ca7e710e48bc828927e621d2471c45708361c2447185f70f7e1e14a8d52c1836a146c29084af02153fa62c48cfe91c7115c19d8793036217eca6287830efa51744719527036210c489a843128ba06c42908fe90bb2142c08281010b8a125c24c80270ebe04cc1be48e38f0a1e0c22b833b0f2610bc89a8413053223fc358821106f253ec2cf831311c613fc96084f6aa4f31546088b290ba6208aa92c75f06f954760a78151004d18769ff815d1a2e1c2ca8e861caa471c2c455c1af0bee1764a7a851a8c3b0b4438e84b72a164034802861d121222ac29655218ebe0dfaa8ed51d1a2d547e8998468aa3b4ab43c2841b22b6546a960c4af2581546e5c18d0908764c5ca8cd0f908d154368898b28aa0343e40eb53ff82ba322468b95010fa64ffc2fb87bd08ae5432a8bc43908762d1a9ffc7d327fe5432a88d42323314ffe9ff87b30fa61e4c194833b1be6106c217841306560ae415d93a12a22545649e887f2a2745e462a55118ea21e6c2e38510aa1f03945c053ff8fa64ffca86d0132a170f2c659492da41e24b403a9086aa1324b403a908aaa0f087c8be55058a7a1712a81c5d90a21446688c837eaa03512c68b54ff9a263044a558b28a9fb07cc32154fb88120fec1bd54f7a33244bc0c14ca9995205a45ad54ed86f60df402682189033206443e54e787962fb28b4c45b298a0a5408481e505f645a417c54c3867a009a0aec15d19b54a5639f86b706451c4616d838f03a10d9621285d3295a24fc3ce415d9a2e32247ef815d07821e4c20d83650e221ce419183d904fa53642318877103a53dc0d784310bb2072c28384fb09fe15842cf51d18862176489a9047a25a47443214fe994922934a164f93883653ac233887510ee43dc87e879d0b4e174ca768af89ea71d441c048ff8f06530a452c14f004d1c4639d915886cb106c68b8c891fbe05741e0870906ca51fc19183d929b2118c43b881d0e221764a7b47118bee146c25684ab0f2614442e2915d08ba3e4c3df43658e1217dca2e871d07821e4c25b82d108b6456495683070a4251fc06e92950a3612b439e82e70e220d941b4843129ce53c429688a511fe18748238f5304923fa2a79c431035e0ceca794365a26a0d9420954f98d2a1e32a7bcc11295a2ca2a7ac7932316171434a874d0ad61e32a3fc5b928fe1442a79c45b0f261e0c3be88c2a9e340bc7f082491fe553be7a28f4304923d3a461d1351186104aa76d1a3156953ae21d843716b50d961b28361067e19bc32154e980924242a6cc43929b14a5603a9294a9cf2e3455f94ad29cb44cc235415d82ba336aa70c2211e890576374815ca9b310dc617546f867e104a356c485090e13da0aec70929b251bc20d83c10bee1cf43de843508c621d487b84570602491435686b102ba147c25594dd29c105762fb87bd08ae10d4201815d28ba10bc06e94e522ba0b3aa72c1f10c861deca70546f862651bc22b83e4a9c703940eb54e1970632cc684817103a1537e273850ea8df1c2439f94d90bee0c04a378520a9bb31540728b82a8df17dc189842f0f2651bc98684af0a35536e31486250f1951be160946f24ad53662fb831308ba1efc8cc83ab07c9535ea528380a9ab23e441b54d3882644d414c8642a9a3020c5e354cfa8ca468aa66c8ff0df5495e217836124ad443e88782049fbf3f7c66d54cb80de08e27efcfdf0fa6532c8ac8328a9971b4c20d83c108d6) (ReplayFast.packedGroup 6 0x56966178c4b18ae2d1c2f28449271205c4ab155a199622d6c65a861d888a18728c0d18104a2092c7ec51819d5e09147565001a00209341258ebaa0033fdc12b8eae9a432e5c5e28ba516662f2421f861c844754fca5c810d0362088c19d83b529460896217833b076e0c5c23d87c90f261e0c20982b706f62f1c8c09240844752e41508349021a56845cb8c2f01060f347588ff1013a3ed41128223096e528c036833d012a503c014820f008a3f6c80084ab0cb2081c6909002ab435674ad08cb2ab470d9c20955a184420f347f8559da9722f1aa51c42f00da528c04a5593a1523b74128906cab0b094c7ec54a3841e528aabac42f041e05441bc4e239c4635aaaa6c07500f23d02a9fc08719b5545637d9226a973021c1878cdaa9670214660540f80da060a3d5c76b0f5537ee6fd82110d7544ae228847aa22b01bc44550f5ab0a3b92781c0851a6920de09e83808c3b1bd4a7190f527c9021e230808684031bbc3d24087a22a0bec0439115040206bc1f295972241021e88a82fb010d0966a59893c810f021c12c87a10f9e54bc8094087a22a0bec41b83c104b211ac43c8817021a0d2430e809d222a08040d787d307ca44846768f03010e355a41bd11505f604341a4861d04b21f4ca978836a22b106c12c8201222a10f4234887510ee43cc87e8d130bb231549dd85a70f3a1b4ca5c51198bc64eea41bcced0b4a20dc85d5115840210bc1a4810d0c3a446488a833b07b24e8420d95150ea21e6c3cc85c70da60364a075115a23204341a4861d222a09f489582590fa63b12895c08519d9445612c9114a233043412c832a9e0710bc5d79549010a04f45db859303493bfe928906284b30c0412c4efb8b1244aa74bc17b077116360b3839884b30c4c2c687a1178e4464100810d0f9a096404e80830b4a3bfc523cced106f164c67f425998aa12dca97841b087a11a443a90f706761c740d7842f05420d24a71808320262e0c22a82591aae104c92b82b905763b4474b8f03006a194c1038837115214b477d4259896e507420d843d08d221d487b94e304b211545c142598106106c21e846910ea54bc43d884721e60cec217810d148e292c68485e30f4e1ea43b5867b0eda1bdc12c821f077e418c02095488b1b04341a4861d013a2f1c88c808319da163468b952b8be2115c3c294cc8b1b168c684858d1d7144661f2911886c74e941b153578bce468a12cc25b04b2193446f9356aa1b0364a815119a2321e84aa653d18b7615e288cc3e5021a0d2430e809d0792534475844a9810602145d74363a2ae4fac28f42d59da209247804201821a0b543d0953f0f9e37cc6fa820122420cac1ec833b087a10bc20d952a84030b543d0953f0f9e080417d83c907ca404a100c2d5087a1e84a9f84a910ea43cc43b87cf021a0cac1048fef048643f421e82a10692543482e8657040220cc41a910d11da0d8c13f827d04ca41347628fff1cea19e4042949727a21a921b1c41b202644641b1553f86020b543d0953f2aea1f341e0871d087a106c2318df310ea43dcac9843d0782106c231887721fa207443a90f31bea0cec21782a10692507422a92570572104c7f78f2b057600d48298653040e20dc47c959f15b6567458f559fa23a444c7a9c13d1ea5567621e85e30f521bdc36f5575aa2654fea9f9013062654baa9fc2d50f421f32a89c31307c9528e0208378a27755d489d492d85f60f9216acd1705aa24b4a255115aa161f4c809492d86020b5237dc33d025e0de2254c46b08d210641b1c3cb15f10b5608682a10692565c37d87d31be60cac12182091fde24b4a8b91150782099413f83d904fa11ac7ff904d1d8a21d4326867900b6345c4288861040217dc419910d238208b497a836305aa1ecc82f925f1f6206042a684a9205614647c9cf59022640e216ac46b10ea545c82c82d508363e4cac0871f17010d8e21787bd0f761bbc3b5836308260ae41438f2b021e0b821b1c3c1065e0d8c1cc81891f1d445621790132a16315419d93a10ea245e419d88772a7e4694a51492d8df61f4c086832b04123fbc12182a1069224b41e0826504fe0f6413e846b1ffe4134a6c8ec510ea193433c805b10a221841008833221a08b497a8d1708ba422e2fd91a92536466488086ef0ed6057c06e9114925b1f4c6f99597085e404ca858c550676115421c8413050e45e443a887710a2528c8d4908b0dde037417046fb86261bea480c41b0f351beea8982a12a5e24b437d83e51a2e115c43a90f710ee207487e83e512021d44a9f959b234a444c595559b8f9a1cdc2f995998f0a1efaa9fc87721fa21d487b91132a7d24061f2833b2b2e10bc4808df324ae0e0409e95412b322caa480c3e5067610bc3e687371202495c1c0813d0bee1efc3c2953f2b33106488e49018b7e1efc3c2957c8df71c74809873b0e7a1cdc8059009201a191c33986c70df6240447b86de925b24b41f28d172a5b11542fd91990756533638487be925b06c4a9795132b2e10bc15083492a5a404c496873b08aa104c15c82b7299954be1ea8bc6a99b1c748098fdb20163c5c39e87370ca600d4804900d040e19cc36394cc925b5534a85892d2a5e3fc2acbc78f1be954b643a832f08020ceca6c954d2a1624b42fd90130e6e531420d876b2a59565659f94e317a5564e62a94e317055646200833d2b1f))) (q (ReplayFast.packedGroup 6 0xa24212840108960dec5ad81f921ea212caa55551866e10c4adc880918aa021caa89578a5bf0cdc218912b25bd572e2e78b70a5bf0cdc21895b91706021c19b84312b722024abc875125be554623d95b91db2112caa880e5051206a408684252b52059c79f8f471f4201cc909916303894b7e62b8c53084a179c22486db0f3224c487b90f326ae0754a458c2f02be1dac96f55c78c8e3652abcd5c717a5202619b843122562022711c37b0cce53b2404c8091c460c7419b84312b72021c23d8b33168e100422594ed16b6189411083cd04763fc2711c337086211ec62a8337086256e476c95a705122024200844b06f655440fc8829084a213415680af22952026ae58337086256e45c1831d066e10c4adc875118aa202436995a701ca0a2476c86632af20cec22587311c4620b442a82db043e45541db4e2381ca538ca5d81d11a16057c7118fbcaaf303941448ed92aa220a4416842521fa21543cf82db0b9e55e2ae2c4250566212c42790f71272075c2d3879e9013202419b80af2a055546a7194b71969202619b843122560c7419b8c55086256e45c183370bb2021caa882891db2043407294d1022e202487b885103ae0b842ed86ef23f9557e0728ed92b9a2f1c4048083022d554676c8b3f18262e34072959501063a967528116a967474415953c1843e0eda87ac44710a2554219bcb290ba60cdc62a88232b4d32c621e8468866f069caf18087069232c461c8bf5084e02d414494ad2abe5794ae283f7066e0374072909716c10cde410880f021a0cdc08b9533296532c662a90f50852578cad380b5051232c419d95c4844f08a411393c082fb01cc0be555f8846206c42581b92abe0ab2ae2c42306f60df40fc813d2b8943d662a8429034e578c21395a7016a0a24a56881b1042213c15681f906f60cbc200833b10ce573c3e1831d21e9570e22895c2abd70a24156557b865e54f6abd82ac99630a2405a8423034e52b440d8821109e0ab449581f919620dec21f953cab8b57140dc50f5834e109c87a80b5051252b440d8821109e0ab40fc837b065e219caa095cea1eb021c5c68bed01060f3411090f4aabf04f4aaf55e980d60252af3c04b24515796197833b10ce10fc64b55e39652569c3a893feabc3484c0059228abbf11742fd95dda332576e2fd8709298a4b8c28d4a0f81ba0fd62fb87090a410cde22382891036208440e87ef10a2219c407884f10ee0b8416d81ef022e0acc15686f90dee016c1238653005e0814419910d25ea0cdc1fa8a0f11bd576688d91129d2f0cec74b55d7889e4402aead2650a3d574e2fc8520aba31a543c455cf887e111c65a55cda1ee5604a718cb4a5bf0cec96f55cb88a25502ae4c7ef1291571e6098b3f0c3a303a769ceff29c6087c76953ffa7fe52b2ae2d1d105593cfe414882d1092215479f55a7810e3042ac3c0b52b4d388e19d959d1c460ee276cc445088e2e12769c85705b53b1e7698ec704a63b62381c7032b0d54c606e8bc7200340048049531049e3ac2ae1c7c32a81238e4718cb516b6206c22390f729c556fe8008eb11fe2093c8044e9b8d0e3a6a40ac815034956de2e895beaaf355e45db43c9879256dc5d455c18ba21064adfc145037556f61248ff0aa5f54bc66d55bb828a152aadcc44f08f556de1e68cb2ab6b1a4c38d55658bee1ef43dd870f11fd3bfe2f3844906760edcace82258ed6057cab242239d8a3bfc7d84087810e088c112844d19b508960438223044a114466d55a1a44e4d1a690c427223908960438cdb044611bc111844f08960c5c18784711a4256848ab823b274a4fc49f594cb0d1a0892ad0c2230896113c18b95a9061e348423895a0ab4b08847ff54e181ca5382ad0cfff04423152ab1c71905f154fe22485e72ac64f92111c2232a7d567e7ff838b2025088e17e8222ab3b0cec1da556b884e567aa87c5f9297346640399100a94710bc0a880d303894a9e04a90e7008207128b2c1b103c20772873c03f01293dce3af837a9edb473435d8e9b8d121efa6fbc4ab1bed37ee01f809687671d7c1c0422384460ecc0438cdb04ca0f5c23c823927d601e40ee94dd1eb10b5616a8edc8767021c11183b307ae336a6fbc5f10a350ecea5c8bc70446021c66d84791be60eca396c2211d5d0ece23c83171ffe37d492b8fef0492091c8268ec50d8213cc2769039204240ac32c803d26aa314c1108cb0844752e4a9f82231bee37ec19d81f3062e10bc23d87c907660ee434b87ad047a006c0378e9b06f61cb49204e9b84220adc16186d111fd0ece03c83b324ce4a9a711c69700ea08f26fdc33b062e04345cb8bc51bf655ac599861d17921e4c5998445043e10bc7118413050e0b6c429939f21da2afa6fdc317178a0ceca0e8bbf1bf62f242fd919922020ecc78894c49bf710bc2f193bb21da250c9cf8abe9bef54fc2178df708f5089611294052b49089611295a12a1e03945c294050dea2de43b990e69bef52e4a9f831704464e949f892a70f91089674d8f7304ae3db2111d53f297210bc08682232b3a11ec19d83b7062e1f243c183b5294608946fd8df68447088ca5c959d22ca32caad9c06b2b5a02528b2c10d079a2e0c04181671d623e84036916529451ee635d91cd0d121ee2ad8c6890f1156be03580992b5b003408555ab8e423fcaad4d5a1185d569e92c846d022d) (q (ReplayFast.packedGroup 6 0x45967568f511d79353e19b810d010e3c8c191827f0152550420192450bee1c2429087a1066e0d24086815d0e06517439f851b0dca01dc34a810b096a007c6a74f5185563042757cebb1d5e09247564f4f9e2a3c8474a824f11c51aae0548793010e043479183290d5606bc21893290e6e3d3c2fd845d2972517489a88a49e9f0434ab646ab821a3c8c04383290e3a0c8c121833704e209f413f826501520d2450793290e761cdc3559229001e002c2fb956d08ba531428d91650aea4f1a355cf451e9e3a647a18f4b0d563d42994c10d1e46021c19480a924ee021c0868f23065255b4054513b821a05742544f238152021c19b810d07ba114423c9541064d238e78a8f211d2a3c4c78e8f230d5700bc326820509ba20d4476946c8153021c19b810d01520da4214836b06da0ca438e86ab04861f347f78f8f20ba00e432b8d9d04ca09fc41a8fff209a23b433c86a28d570cdc054842907c902a619b80a90d56238c3e68f2b04fa3b1469ec1152071238e19b86ab07c91b3605593288d5702a419b88e30d56045423c90388d5702a4366844f010e0cdc1ee8d3d0b664664471810d08f20c9c762871d013a418c25b8043008a3fbc81090390a5a1aac9744d3d91c6072c69e8c4b016a020c55f4d3d889e043423c8ec51f6a418c022850c91c711e479546cd810e44ec60880b522962ca2054c087066e0d2408680af11c602a436683290e3a51f469e547b89ba40e269ed47b0d9b16cc0438337021a0f7422786cd2972440411c84791d8a3ffc2ec8c4b021a48a42828029008e012481c8c5520423e3c7f784d1048e34f4abd8ba48153021c19b8349021a02a4194871d28f651f612187cd04ca09fc13e82711ffe41347628fef1b0b19e4326802f1b0951ee1f28336a767020c5d44ed9a1ce00fc00a80da9897020c5c646cd9f6a01b487340a9815e238c227833707ba06c4a688c4b226a02a4a4e81512abd02a605788e30362113c19b83dd29a2312c89a8087021a0c9c05485f9233252e436694f70b8a1cc42b6851a8d9b06c4896947b2a0d02a60d88c4b08261b340544c4b8b7a34aca5c892281530434054947c91c7021c19b83c1227654f4a8b846b276621d443b841718963b6440e828911c65604aa1553d98722fd464b8cdd16c2573c14484252a7944ee043833707ba31546088289084a44ea361c6c32961502e2ec84312815514ea6285fb0f26514aabdc22127fe2afaabcc5390b89539ea738bf4aad30e340cf555f829e54d62fc912d2b1d52c620b8468901343dc42881d105b6057c10f83b4866f2024a5883370fa554c609e819ea9bb20ac5dfc81703410cde19b81af08622efc3c98451226a53742fd90012972229621881af0bb2232c91a88a4a9bb569c2128c5505122efc22894b11a261b6ca6e89310f3a173c67f54dd970611140d494dd21ee560443381d12afa32cc197815f2a6952c64048bbf0f861e841a4810d2a66577c19b8431021a1764a5848a5914a52725dfc809177e1f22769c6db0dea39fa5dfcc551da62024ad38bbf0f994fa62f187732712162429a816b0ab540060d785d922592efe404873d0e6e0c7468b8337089e0a242128087021a2efca0e833b086217e48cc94b90b3e4a9c28d926527d20edc27f84ad0f0e41c43a5837a977f111c21895310f1632cc2189531089e17e4a5c9101047203745df877327123ff48088deb12960e1c4384bbf847210c45df92a7200154c622785f52972440411c92a72a613b4e4048ed30f9154f60d480e529c64e5c414882d109221541c882da9da7202476987cc98af10c45b885cf0bb21e6c0e58751015e54f2625d517082e11a443a90f321ee2d1c62b931728e64f94625914981ba1bbc7de4ed9aa2e105c234887521e643dc0868ed9051257345c28b5b0bb24e2487a81cb16f21bbc2f8915c9db32d1c62b9357185d3b4e8a4844b18aa3b64ad382891706345c0728ed2a257179c224912aa2930cdc0438c5518220c742128289229602bc62a913baabe2e0a895d0f721e64522404c087101244ac0868328a25744ac93b913aaaa30de4335837ca27744ac89d9550a96355b40e552df88aa0eda895d12b25be554419b85f9296210c40d78df52026542c526833b08aa0df48809135029e489aaa8c80919b5541e2fc9590a96310c40a8956906fd4f1e03d8182a5bf345c62a808710124b7c3a8842519b632c443b8cff21fa4f1a96fc75117ea106c8bc887721fa1e6c2e78c00a52b0ceca58512b810e202419b8c551db24ecc144912b25be10c45b08b85084a32c46f888772a0e4a5296fd12b010e202462a8ed927660cdc218842525be541e057916ea5bf06a414492951052538c68b5295909a55ec424512b810e2024086832910121d4404392df1db24ecc94a8b61170a44ac5b8529590120cdc2ec80870ea24b7c0728ed927660a2421881cb252a02bc36995c4a52b10c408681cb015e021c3a892df1db203949d982890692541c416880f10aa045c17080850dde4a546765507821a538ca99940ca7672fd4609841b196243e4aca52df98722f4c62b8c452257105c65885cf2765202619b843122562022425c37b082607e414382ae9013021c19b84312b722024abc92df084a3154144955117022e1436d86f51096541c49895cb0f39541e76c90f310a243d43d282dd2b521daca83484b8dea) (ReplayFast.packedGroup 6 0x5f29bcc01d06824de2b10c3e12025587e25b92829d431d6c0a68ea08f7319843dc561d9896503ab0dc04301295866255851cac2f007400b810aac2b142c28785b90571584e077850e9a7334e4010810a837f107c2e881beac23069c0d48ab4a7b70f749ed55118bea5442aa4c4332a915836043960d1911583e1e78cdaac1b021c3b1905d2c171d6c67f5609889e3ed2a71c44729c5566e0a1959a878b0f14a935607828a3e3a9f7c1fb1fdd443e9f7847a8547107415183550696443ab02c17b03c91e9633f86830f49580e1648328ac03106c3ce55ff8a6e17128e9c69523a5163641588650b1951e6144841d1091163619883c70b191e7e210879e844b114c11984490bce51e411283b6abfb112c1ed847a8f3343f43cc95fb909a21241a782aeabf31b6c21290fd2bea57de2d5879caa6744fc3659532abeb0a24212884d10920d2caa553c1905220b44248855065e4f0416d55f39bea57c62fc81af226a1764465912f2a6957be1e894e5272157b677f8828abcb0394abf449b8936143aaf1c0691f2d576e00f8019021557363d694c111fd572e1e3839890bf107c0a1885f272145162fb864311fe1c543df435d883e3b648a2835cab7b1124ae6434386860edaadcc5b30a414e5621e9394ab53174cab743458f2a0d14209538f8eb6173c0a4938eab37052458b55999db224fc45e556f87a24bec9c855439dfe21da9b6c3f3065e4db2a99c6250e35482e0b5920aaa370d041dc42e385c621d2a85c437087a32d2a7fc785255953ce1778520a95f1794685547388ae5662a37c5350a91515e1199138a76710eca584bbf977e207a77fc4271dfd1b36179832885eb0bd4366536d876e087c16e520b88861dcc90593888fcb04fc0a587e4a2771f0c93b510f90e224f43cc50738cc2086a171d0f701510b7e17183f105bd4026390879c9fbf1b4c2874809888a202277fc81d21fa44741ab911286bb05341ae4ed9883e17440a681ba82a701040a94e23888252ba6c0c81d03753366028907290bf207c42f835a98af19743b04c4b801e005c04a4903ab7a4022455d02d1d72044c7a6484b882e0aba420cd8107011ebe20b82b28e2f002c0aa44a986fa01341bd436b8042004c06d42318bce11240ea42238892515a0aec03f26d902a62249472810f02a48ad82230f5e057404383d92a15021e0ae87af0152512c68b82230152114c3d7815d021a021c19682330462106c3e78df51be60cec77f8e2319622cfc5c0843110ee1b6c38b884d20a651bc425423196c23bfc66e415d8f5e02a411184530692043425483d904621e840ae913b013a3b14acd8cdb0836546a118c7af044612a43e68d17170637ccacb83d90e3a02a4229833b070a0b44086836b0862104c17282e905ce3ffc82c8f590cfe038c118883f1082454448186fd0d8e414c81c811102263cac762802d0a0e02747f79021096e524a1b5cdf32b2e021c1ec80a908a60cec08685e7089222ac66c90f721e651cc0ea948b02be1dac1df82e506d63e3c0c48ec51db255bc79548ab889204345fa8c4b083632c476288751db243dc795956f28e512a63d780a90692043445587a12a660c1c086809d2a5e12a2455c0a9060e1ebc054822308a60cec0438d171c4606bc21888ab167e2d84599842519620f5443b8dc3109a43f4209828718ad22ae054833b08a6345c04388ab084a10c40d780a908a60cec0868eff225608dc43a92a719624ecc69582e49c47388c59f8b612a8610945ad4e23915644ac66cc425103621d4a568cb1160922ae5fa8c13083610ec234912b10e91ebe054822308a60cec043842907ae11ec185830311561e4c66c81af0e2e0b94711959d076e1e143d7859f1822344c80086db29e6402c81e95512922066c75e48ab8852088c1eb80a908a656a2111c10d29fe088c1a488ab221e3f7c3e985a5148e4112a85c087021a0cb2887c0a905a2021c1a4810d0f9e0cb4132827f04fa09c41218fff209a3b147f78e750c9a00bc88754ff844622ac054830707c9539e899947096b744cc6584223996622ac23c88ab16b60f74a7f87c917062f1c08681670106088a5adc30b015122ae45594e716b61f4ca7fd1590151539e4558b5b0f4202a41a4810d2a660c1c08683c9013a12a62548eb091572d6c054830b010e53fc38c88aa99b302a4185808729fd2d6eadc8cd916b62d841e595c499b356e4ae587cf20263364a858c9699b3021ca738cd90796337266cc441084a515c43a8931196233248918cd8ab97572c18380a8ab9b119c87c9356ab9756e41e495c58f9a404aadcc0a908521134ad4c47b06161f22ad3c70d0a413b761268edc9c4751bc71155958bea12acac8c1090a39563e2fd81092b031c64290557d8536030c056557b886e118aaafc4ab27a317c49e8553d829e04eaa68c16b02ce2de2a3ec6370c5e1e32a37c6630dd94e5688487a8a6530a6c05651e3a4621e628b2c5f30f7d40c69f284490bce4e527a8c6670dd91c5e3cb91e28e271c4c38b86429e470cdc9144d4f8dde4f920bbc17702e6009a471c79528dd0cde023804906fd02a60438337021a02a41eb86ab87b20c8a054c087021a3c8c1948f2301521aac2fd845d2332043419b87a106920574aed46ab866e04340438f230646090c138827d04fe099438e86ab0692353c39d88e322ca04547f08f512061))))) (q (q (q (ReplayFast.packedGroup 6 0x148479d873b0e7a0484091850f09c658ac2cd4f4fac8e455a76bc5f7274e262c22b87be8b3740ec75c94bd049e3fd21d9c5610b350d0e22b877d0685084e38485f70426148215ec0710086026214ec5e1056a0752109c2bd0f861c242fb873b0e7a0ecc109851b0e120c4c183829d2bb6578406e8077021602ac3688ed72c8e455cad682430bfa0a141e085a5297a544ca9e846b0bc23bf621d95009daf17dca2e8df70a1e139c27184971dae0a148ab84571dc323fc3df4ed784860994a7c429d8bee0974139851b2bc20a7498d850e853b57841218df70a1e138ca7c42138e1217dc109851a81db1e4c19d80ec84271f0c15e83b30e7a1cec03b8ed72c8e084c77092ad0d2a4b8c25a8565013a0f9492094fd1f4e3ae40c79006842701dc2fb870928ba07c498d8f4f255a0c0414e8695096a1dec32182131df93d3e98d915d0a1d3bf6914850e9dc34c3421783229daf1c246fb80770f860af41d985fd0e7a1cec9318ed7258606041f28ee1085e0c04b0b930d041e05547bc4ee187ca1c246fb84b71d9a58ac7f1903b200e3e9c7fa864d04a601946a94ed780ee1c242fb879306920cec22b8ed7085e0c048d692c108253b5e38485fd24c637dc03b832305da3b3476b86a929bd3b5e38e942524523d3c76b962b26253b5e75794f12c863b2a766d0712c3613fa1d9c5f70e120ecc28d4ec79d9a3b8476b824904aa3b1a770cecd04ae09347634ed79d92093c8304ecd9d9a3b5c12282511d8d3b5e85282471dc13b3683a906904963b32765cefd1d96092412a8ed69d973b2c12790669dfb424c77e8247215953f62ca8bb28e9715a48cc4703885e012c02794d68767117439e873b057a17dc1d995dd06261c24a6286951bee1d2c273849709c612648aa831324521c246fb8243298a0414080810908ba17dca2e87032a1253e6b1594bd9e3e4c4e81d902d207e3fd481e8eb90c8e016c989470388ba1df4a5e94f929f60a1438194fca9f307c412e8f0b2b391d2e2fe850f245202442cf94248767042422e85f70f860c8caee81b10f26117421791350e12531439d85f728ba1f0c6fb9615092e1264ae69227076653e419e874b056e0f941bd5615836210bc89a850f2c2a035cb14564988720962b23c7090bee54ac22b84b50f061efab22c4b50c6214f2b21c1151e7159062c8859519c958fe03980752b3958f607289d2857b1c242fb82bd0a4153e63df88e329f158ee21881af298744d4a618412ac73446c235542fa85e2a7a79cc5fd1e713dce0f881f71ee50af615e96378dd25432b19c75104b3106c12c8900aa7b16445ba43a5a87e1d3c222844118510af61d287c30e1217dca9e8401057a03e407a945d2c6558d6067916eac6710c4090831f038a0f94a8e81f11ee718fc3168f72857b54f422d82bd2c2e502c2ec956d222d58be2f081d6aa7b0e9415e8431035e1c242fb8793226a1efca9e873b2a461764ab68510aa7b10c407f80f901ea5174a96951d293a07142da80c70766146c01392e326c9209e302882703ad54b621881af0c6e531c4715513999a163c66154098b2233328a3d46503ad29c6222943e876737dca7c851a874b1c242fb85210e1217dc22b87bf14e21df42188793035e44d419d841301560b9ca2e83a5029e451c01343a5867610c40d786ab07b20ecc1d281c487670a7c31383b2a23b1c242fb806b28ba009a1d9c219076529c61fa815108ae10c43c981af0676104c15e800b001a0b9c08580c703891d3e2f0843b28110af615e925c8df70f541e58a708d570df43a59378857b1aacb17952d2a2617dc22e8709298a10c43c981af226a1d3c15e945d244d0af621881af067a053c37d8413057a07123a7c74f28ba54f23a7d4db0e9e447491355138f86544aa96d62f0d5610c43c981af08ba1c24a6285f706761df41fa8413020a54b49bc814f28ba4802b18c8b50c0d58bea5186aaac57162ca92c59119f11aae8ad84310f2606bc22e91350e1253143e185f72c560cec20986ab07ea52f408094c70c72189c91381770e9d1aae19d8709298a1df442c86ab2a4958ae38494c508ba06bc2fb879328161764290962b1bee514ab15c431035e44d4a3e94c711c6104c3c6833d0c66489aa9ed227067a54f2b14c33d244d55462ca80850a4e1382a92c43102a24de6aa89524a32b162c66a511d8c7a18cc3c64cb3888a06a4b154b8588aa4b2a5a3c43d08762e1242cc0fd24b90e7e644962d279a58b418a8b4722b23154b148b470bee4654377839f2c5a4af4b088bc717061114608842110b10e7e5a391590bee4654387962d08a21eec3c98cb3035e10b423d8315073e4de42098597053e071400681589a2f111498b4cb3968e4564b1692bd234a2e0c659844518a932ceb178b28968f2d1c9e6962c90b30a2442c8cb2968f2d1c6444bd3a0e24f5c91d850e968f345c59496292c5a4af418a83091a262d1c2f3841f0286447440d882521e624f49dd912517a52d1e5998b3f168e4e660fd8289273148768e68687243958be2e99391103643dc98b8d08a57b17e422792bcac5b5834552562ba1ee218443381d105a60e5a89ed13d0f3958a6b06831b1549589e91d938103895346876832699535344654458d8882163287dc41b21f55896369950cac4719ac3b04d3d9d8a34f47954d39abb634e432155ad80d656b404b417dac2e) (ReplayFast.packedGroup 6 0x1e4c02c869b2ba2355234dcdb11b6a1a5434d4e7b896e4c6a6dac05b090e1e5c3ca879303e259f432186451cf636a46da87910aca59ea6dacd531b6959ee3ca85bd0f2617043c4857a9b53063c6d44e7b8f2a1e4cb3d8e7b1c9e1e4426a85651ce159ee3ca879309be135c72a8e4d0aca1e4202cc40d080e0ed413980590f2a1e4cb3d87891aa959ee0c787950f261e246da405984e601646998db1831e366202cc27300b21a3c6aa869b831e36d202cc27300b209d42068407076a090c3c9869b2cf60e246938da90f16367c26586250ce21e542a684a7112e23c497b875f1b6159ee338827504e6090c97a8843112e5a042a6967b1b3e063c69f567b84e6129c25b969109964c6cb3d5691896e09cc6a484bd2d1f4c6c69d54458c8e5112b46ce191b3638d446d8e46ad175a246a28e59097e3932b44d6891a76132472456898976135469f55b18f2a1e4cad856879bb213646e95685ad0a130c2678e48ad0b395c25e8e4aad07130c73256818f261e2ab3fc6950aea1e42b3ec7970f2a07c4242866d0c851236327853f091959ee72d8e4f097e3522b3cc64b097a48bab3bc42d0389129625c8651094a000424856758e421b1c15586dea60711e49814d738cf235cab39ceaf04aa093c7ec4cb3887610541988463196621d25dfc145177e56dab38c5d5248d59be21c846907da0b82b36c6f5232159ae29580e52ccd59a621d85e1233d1b1621286db0d89599e2f085cb104d59962f086c49dc3114c770566390ee21f4b30c81d21fa22d413b9112a0d70514690914d20d5597e2f7844f233136ce1228db2ab2701b496b4ed1ab26092c1228ed0acbb033c287565b80d6025a9fcc27527f151de0179476a9d30b0483853f9858253a28fac68523e946367ed8ff1048e3ac2853c03d040d41dea8f90eaa0d71614a194ee3887a178c9fc8ac49db71784302918d29153b3e8358ecf1dc6091476d506ba0ee0944125906aa0ef41dc12390a68e2f005c38b4a759762021453a5511889e54428dbc4150db646dab2cc16708820a72a6bc42f0412535a7efc0af1fbd4a46690929103a9595e9c89291262d482e198920aacab0b8c235565388361b6c9d594b0aca34f948c68606ac9f1c542fb851aa78722f43ad93c2ac9b01d4a1e41d988920762a84d5090a3d592e22390acac8f24843bb5235835e48d20aec12502b9367601c8d9c84db19741365427883e509a994c10326514dd61279374a6ef093c9bb483d80d220f29a5c4432695590e2f89400a80f179ca034f3180e63cc2785c0731e151b162e586c49853110c614459b8832166a1a2c1b306892e4e21e84471725463e2ef918f0c05483e2b38ecc815717f40558321241d58a621e8439086e30cab0ac58b18155776212879aab9b00740aa55c9884606f2ae3d5c921d554e620d9538ab3b1a543c8553b993e1dcc675459ba5f606f21d9c5df0bc217745bf40aba14a02ac39b92a52b72147c39d859b062e17f4285947f09c60eca538c0e514e129be2ef85e114dd54b621d9316aa2b01e491046d181ca54ea2cdc6d10b354a962de85208af317c42bc4ecd80f612d2455c6990c85166e39b859b01563ef4b15459ba54a02ac1a4851f0e7a42942cd851f06160c7493288ab1d9954267de84b49d9b40ec75c902d2b7e1374539459b8e761c74185831d24ca12ac2578ecd2c56166aa7cc5df233d53c68ab9369240d537e30394d3a33611aa055c737015552f627d8485092e190aa29c487284b16f428d540d8be2517294ac08503453b2e0d892948b373b2c2cd53c9a6360b04287470381ae1c0c28740ab8da202aa9d3c4890c7a18cc3c48576a62754740e4503fa73e234a658c41903792b1620d8cb08b3740b475c903b09ba2b1211ec05d1f2d02ae10985fd01560c743e640ab8e7a1cec95280ab04261c742fe87cd08520c2c238823d0b3656fca7e459b869240fc2cd423da49a08f22cdc5fd0b4a166c91480491d9629dc8168527158940fea3f85fd0b4a502c91a85d9281a54b483a941f212608f498d80771d9640fa11ec075047a4fac312833b0ebe53b2960c65d0cc20dea952c2130bfa11e43e6503d8416013c1bf4f238b222c725c8c43d04b102ae055831d21492b1681d8eb9207a3fd47f1864728da00bc851487390e621f2381c0510e051b4618b90a4815702ac2fe873d09fa37dc2cf45179a220cfe2c28d0681570cfc39e873b214a11e41858317085211c47b98ac52452143c25680770a2e41c45c8810b258202ac36888e3092e34e25c8c517090e54548cc4ac58b96499410994250b06138c2878f2300921d447638a77158a177c30188d321fa444c5614ac5958a4ffc5c8520f84261f32856c5df25490cfe21882130bfa1f3423c8f7300ee121c452433d867a0cfa852c2130bfa1f3219fc40d067e5412849c4312aae0df41bd81f12a3941d62ec850aa0d310041fb8840a07f40b481f8ff5207a40ecae390249d0b1a5c9078e84a0cf17843f881d2a0c31c240d894528197032c01342b58bc20ad40e94f4f887611a276bc0751dad240e4818fda9e770034005810a8f8717dca62845d25c646621d2c42f29a5084e109831f042617dc384852101f2146c79d964727923d3c07e80dd0f861cec39e83190242048c287907107ca3b1ca7e85cb074a2cda7bcc5cb04b13cee109831f0e12084c2fb851b0956)) (q (ReplayFast.packedGroup 6 0x396c72784b91ccd24d672c96831ce123ee092851091e701642db888929d2144246dc8fb0e86453a455c6c70e3e1b7a420d2c32876481a3c8c7970f2a121c455405984ba016234bc5690ce31e543c986970f0d129e3ca8793094d19ae3ca87932ba115d66a084d91a89129e34a85650f0d0166138805882c7058c3ec44118f2a1e4c3c387890a9a0e141c6405980b209d46ee438da66647d2106c5690f0d01666e1805904e6090c338820d1a6634ec33c864b082234fc1c6800100c2347c25386a31ea214646a644a791da454413991b51a810e3613984111a7e19e412187950f260e34475910d23fe4bd46aa83852cfd0e3613984111a7e01ec325867904864b9c6a28567071a35544a086a3096e3d4499b8d4c871b1e543c9838c8823090caf1420d8ce2090c106805d1f2e132c33b8411094e185a208c4cb00ba4c1a106c6711b86016412181f1041a386c02d841125324434475857509ba392a2bac679224e129e938871d1a4e3942208ce490f2a1e4c72a88db0aea1a5497186450f2212dc1c2822e841b090c32584d7041a4544476861726de1c746938e270e4a387a106c24300b2370c335893509ae083447984111c5a0ef46bd441189ae192c3ca879300b608bc1c28195108235fc2b4959c841b192c26b824300b2370c335893503e2013409784a700b6066c117838502b208346e78797082216f42db8487278e474c2b38e76894f1e543c98e1d094e38ba49ac4d70c96101c206876b0cea0edc35388ed11d6454488692991c3a38b403d928f077a38846bd856722e9244698286a68cd719ac4fd48f3832a362a46dc797082216f42db8e551c92121c8e94841833606546c1467191b623cc265805d0cda090c3ca88410ce21d7c7164671acfa19c490b92f6908323cc46d967d0cda370c02c879512221a3c3af967d0ce2090c1ff840d126a210491582c11aca06546b192d91ab135960ca8d869ac7132c6b28e6c926b132cb3e8671025e358c7358e6d126a19246b880731079358e2658d9711d64bdc743872325b251b46b485071d01244646d88f3099659f43388dc3048624446b18e8d1acb3e4497b4d638cda27ee3ca875e9223132c12192be91e7236c33682731b861e54699875f2cfa09cc1218d510c924c6c03484b7128235046aa8d950d1e35320adc05102b5236eb3e86710cda12141398dc304861e5c20885bd080e16dc3c9840d03e2236c6998d3f03d6474c34883b71aaa35341c58f511ac6351447989111a4e32e44fd8d4b0c8e1b1ca2288ed25421db42588caa922309cc189821d0332348a479cd5504861e4c6a886490e8632dc5008cbb0d460c1c4768c310dee4a8246dcdc30486236c47989111c3a397402d85071cae359426e811500564232488c8f31b86236c33684850f2e10442de84070b6e10340f891d3076e358c4888d27063e1cec7188e9100b60e2c89380851521244671390511ce6016c26f912691e7090c6e188db122223cc6b1c4e3263523ceb3e85bd0cda07c424285b70f2e10448e986470ce2358c4798dbc9ac7066c73b49118c8e090c6e188db2cfa19c402c8e1d00b623cc731891111d6443497a83851ac6066c72c4d638f2615a43c54911acfa19c432388f31cc61a3ca228e5e91e723cc94c48dbacfa1c7469389111c3a397402d86470e3e397c34788db1cc52446b3e866d090a1e5c20885bd0b6e07c48e9869112223a2c38f9050922359f434886ab1cfe38ac323805b11b739ec4a046ab8e3e1c8c734469b8056045404544a78aea0e3634a878680b309cc1218795080e1e4c20683b504ea016469b8e191c7a366c33c838d1c8e236c3558e330d36129c71a869503221e442b28e388d371e543c993390e3a349c488869b1c7d129e33c805b11d644348e0928b02d6129a355d67d0d1e390c2de81f1090a16dc3cb84110cda474c71a82751c7a090c3ca8d631c8a1aac10496229ac719246ca8e368d5748ac1ff840d043a1aaa46dc4d7099638cc71a86952cf90e3613980591a6e38646cd82751c7a090c92f910d11d60e3446d84b709ae4c6c71948dba92e391410e81891af90e3613a80591c7a38641218d9b24be4434475867904e634dc161838d1c7e1374796438d84ea016471e8e190486366c92f910d11d620fc8a8867904e634dc16182c11c7e358c1c68d99099638d446d94451c8536663238e191b36497c88688eb0ed619e4b4686a511b61a6e38f8e42871b00ac323944280b309d402c869b1b5201642068407076a367c6d08d271b563664713838d0e3e32da6d5cda10cea1a6c1219299221a23aca228d271bc1368634d82430e3a368430b84b709ba135c98d8e4a9b4323ac88692991b61367e02c869b081a101c1da82431b56367c71587371c61367e6cf805b224e13740c78da09b57367c6938dad0c8e063c6d54dad8cea1a8c475910d1b6a137494c8dad1c5536d66da805b128136d66cc838d196d367e6cf8db09b5b135c26588db1c39367e38e8d270cea016c8ff910d11d6063c6d68dab24e21c9426b84cb11b6367a693c7971b69236e348967d1c951a6e13a8273048635246998d270d363d6c7a88d4d0d2234fcb4888da9eb7090c92f910d11d6019433c8273224e1a8c25b864b2d1d3d463cb871d0e3e352c6dac2c31ea11a6e12182732cfa34ec7ad84cf1a81016613a840d080e0ed413982430f2a) (q (ReplayFast.packedGroup 6 0x50c4521497b8b9e14d40a493c2921f03ec9b4490d9cda509a1f4c48507d241d4865405981f60162394d13d27c90fa639883e88c6718e431586ec87d30fa48658793226117fe21c846889a703448a943e994a618cc31c871b090e0fa42f58d8a87d325ec31986390e3647642ff85830dde293452d852b0bbe134cb2884850bb2143405790750da647743948981121e213448683f107d20aca269c60711a243cc9f284d28e53121483a86d30e5125ee31986390e3617fc377895d23b2160c243848501fe45dc28e850d0bd6033c5268a5b133a25ec22485cd231d4786224918e84574dbc8f0822a89a7134c4b151dd890a176406c850ca3b3121c2fc959086d718e4315848506d61bb428751d38876106423451cb8836469a88ed52d21f250e22a2d11d090e121480b8545204546be20c8bbea337173420c9668a29f172c20d966892ab255430351418b9644ce20d9238803717dc243801b0042476428d4815ab6e051440a51318bee4002893d19b08cd43561099540a197134c4bd485f879a07ec198885e9d17121c2fb8e8aa18312142ec80cf0a1942362ec80cf03994096214837c9f2317649fa4f51897e3aea778c421226222f2775d13303750df619d83d706f939fe19d83d708960ed2736d14d0c0d3666223918e9a873b141238ffe9407410480383551fc5264e8c0918c92e3177c9df45ff8bfe18cc31589710d7109ee13d821a92e318ac243848509f217fc31982810d7518f687686ec8bff1224243848509ee28922a8c44f268112262448551090e12ec26690228aa3121c2428489202e130480a4489891212142ff863d05021542445c673288918f624390248bff121c81284b70c6618ac35f84850aa3154486284bd21a9154626184b9219512267368487090a12247758ef109723bd2244c487090a122426284d1218112262438485218a12fc866405988b24402012c5d509a617fc6a18f51091218cc31580250036004c31e84851cfe46cc4c98599081a0ffc02c875f0f0e1f2c6f7897b039205641bd83dd07ae222c8ba8a031b7a0e546c944898aa225c42eb8e7f0c7218cc24384890bd617146cc94249ea337d42ff848912f6175c51a4d4389a6350c2eb897a9a87491c7a884d30bfe350c4c98487090a13dc3998e7a9ea315445124e7b8bd651726a1c4870b7a37d439b851a946b17ac2e245ff835e25ea2a8c487090a1542269c487090a17fc2698551946a39ec2a88d431b9a12e47a84e7b890e373c25e84b9225a37722a8ce7b146a12242a8860b0c1a17122a8c487224e44b42a84e7b946a121c815908d09763d448224a359cf6121c2428dc9204240546e384c113264062269c4851f22405c2ff8f91225a134c2a2c4bd205d134e2ff84871f2244b481384d3149a181c4698545146944b681c84b70c6618ac39e86b8a24f133425c90249f2317fc88e908d0e7a3e4288ec487090a447480a84c32035447625c84cf204d3e467c885fea11b121c2429021097240aa80ec1451f093e4625b8ee78c6618ac35c4e6d9cda121c2428f911dce13047744f91899a12ec7774e6d89aa39b27c0c6d31d1b3a346904f5b867610bc9de4e7183da07bc424495f888a59aa2ffc95f149a17fc7388f519ba2374c4c990389ce33d442ff8e712059257e7a885ff12be181c738ce711469257e242895e9ea317fc73d4f2d827a348273dc485202d17fe2ff8a2493271834305912c8c83207c45885488bff190446989930bfe160c2e98487149a180c2ed85e10bbe267452d92ff0a3a1c2407e8a530a5625724aac9550c0517fe4c985fe947b10f423345ff8bfe29324c9c5d51cf5190624286408bff12142ff8f2d12bf234c320c81d21fa49647ef94668bff121424384f90bb617842ef89550bfe257c3208487004a004c010911d0a39257ea158487274e05ec4d045ff8bb6121c4aa85ff0bbe121427b84f90c6618ac4c9895f01261aea4afc489090e15dc31e895f0f0a37dc9049044932714ac52949558bbe17742f085db090e264c521851b0a3a1c2407e8a3d0a562552796c5d30c063a462c88a349d1b24fca334e8b8e12146a2a2c81d21fa34842a291129d031d4409e95369cff1e4c2f6912c9cf71214a0f850d0da602bc739d55528cd39c629f85412a6d39b6243848509b6132485f4b9da5fe34e224ac545092926264c484cf0a5d245e1d0930e8c4323b447b89170dbe18843ae4abb973a051455d4e5d80de4b5a728c057022613740454e4f8e4a2ec2725c64d0d49392621286db0b961e7271bc6511af5154671b903b205a130c812454f8a9e3e8c2a990288a9f15442a78fae9c8f391c7c0853f1f15391e2a18541203938f609591ca9c6f38dc81784c7204538de26c84c1204d38be25c8885910a524a474c4f30cbe23a270ccbc71a261a7c6764db5807a124a64dc5bd0b8215dc6998d551a7e35141c5854f193536c6213913128cd36b62fe87c891e723cc02c4dab8e424aca6d4c2ed25491236246915111da3cba6d0c24f00b635ca6cfd1d5228246ba6cdc0630222229a6ccc71b1b170bcc28e4d8780c64bba6c1d1b5228219dc39293389af700dc24844a591da23ac8a891c1094935c66de824d1b8535a602e92ee9acb312c0ac4d638f2e1e4c17795b49a7701349764d2784964a6202cc0590b6e1434016850a9a3f47746a084cb1cad148e2de852293f7) (ReplayFast.packedGroup 6 0x2ff60098d3311e634bc69b87970f2a0ffc203840d0ea20d541bd8c411aaa1a245fe8c7313da190c32f968a98831dac1c583b718bd08364798d2f1a6e0ffc2069351200209a41bd8d511a6608341aa95b11ebe3552158cddd1bea1cf400293510562400418d8de9219623cc20683ff20020dec6e1835518e602145464bfd880e103497183b52b612ed61e595bc91df0d546f4435791e623bc6fe8e1106ae35e2477cd8906aa0d646be4779962631d4acc8ce684df01bc13792d68edf444433483790ec11bc697487790d3519ae036809b012e0c7c18d87ca894f099c925439384ce4d6c6d44371a7ca1c84a33429180b651da146c68f1bc9001e1769474800b37d44798793000e001432686472932382a002c4a71bea352400280071a3623bc6de838511e60a3414888ed11d620d48e0847907260dc4709439391e61e4c335878b0a9a47d47018371805e45b410242918cf21e4c1b886a4851b001c6a48005094e346c6de8f3707260a440038d491b7a19e40f58835051a4a821c9c00514450a466a48005000e129c68d876f11dd0a366fa8d491c4a001400384a71a3623bc6de839107260f043c98d1f176a11e4662841b08ca21d443b90fd051a2ff417d8313188233c414886f11a3a219a146c28d0dae57dc4334d1f8cf223cc35388eb11e244343fb8e750dee0a447358e0f1a3a00bc10288cd1ca210749ba476f8f261dbc6794d1b91e6093c12a8df891df129c00380051bea352471288f30f2623bc7078e2b08f219e402d92f5221a1f2c475871d1c9523be2538007000a37d447987930ce6346c02d92f511de44347f088eb08f21c8ca3687cb0e76382a68dcd491b7923be33992f5221a23ac3c98e4b06e31c741b844a7894e001c0028df51a9238946a08d331a9a1c8c4798d2f049219e472588ef1152350423c878f0bfa14b2253c007000a37d46a48e250b7a129c29049fb85b201846b944a791e60ffc2de840700d6129c091847904fa364c8cc8dbd1ba637946dc8065261a1c8c326824905a235ca253c1232645001e8608ddc800b43046ee8d49218237d423c80051c3e387471084dd099e129c6998e1b0f46001a002cdf508f223cc3c98679000a3f8432682490f961c7439d86a31cd223b44758835221a080c6b3840f1a82016c01792f5040a0e148b6440f824a49fa002c4c31bea43046a484791c4a23cc20785bd080e16dc2e0878f13f600142538d1f1cbe380413e931504920be46b782d9173100166fa84790f1e27ec26784dd0986001472a8d551cc61e8c72d49fb8b7a16dc30740059bea1e4c23c87cb0e7613742db80050a161e8e3ca86690ebd00166fa90c11a921e4c23c87cb0e7638941e08575000e00146a84007880e103413e8e5b07ca41ec4fd40058e8619e40f588f30f2635346978d1b1a960924363944511da23ac41a92a1221a00140038a59142a2334102822d0f46106c232834f28f221da72dc8f307fe103413e807125ae47c2712c4790e6e0ac22bac8f30c9a192470844df8aea137426f8e649a9337d46a487371ac527eeb4289fa9a9309946d494249a3f347c7338d49098a396a6d4cda924c938767128e1d0986387a710ce1f09b23882397c72f2a65432e4798db8a18337d413f9350a0f74c241df50338c1e1f22106c795080e1e4c20683b7076a1a2410650018f2a19743af4f5f8716317a7a5c04123753cde476936e9dcf18943c34e91826644bc1fb81c89d17175c0678d431f21157e0d885d7265e157c8cc4e7b887610642e6951f0379362e1e8911c9a8714448e1850c973b45e487c94e294b714ac8cf4a5388a24592526c0a325990ac63c987ca819707ec15840c1802603040654a3d97420f445d6494fa32a253a50bc00f249d253e664858919a10fa62c88c06804b10f4a5840138026009452640139d22004a00dc52b29bd004e0098a17144a17f41f48a5b129e006a512c43d0bbe272e2e591ca933b14ac30349819ebe234a4b1c41507a2119a4aec5f500b1168e2f687b689134534adb44858f96491a1f4c485144a121401284890b460fa4a064487883228f2242c48507d2121c091851e929f0fa4745894f235112161f48df7090a121c27c83e91cf6167a4aac4570f79253e3e98013802643b4865462b889618aa356c3d722f919f62ef93ba8c73111cb364633884656da315c3d7256d185622493168a8b0b54123825521610dae6a18fee859b0394a2040218c023922009c9cb07d2121c30a84850a161b4c0108df7002600945268a530d5a160c2e58425059a2552009c025149a004c295836b218225721b5c71d0c6600841b580af07d2121c2428545129e13e22a2c025149a0fa424385830a3637dc97f851f0bee176c06e85cb0a8a57244c089628a8b2074469895480271c744ce85452002004c1b545458e3a18e431584850b661bb42854093973a147a009c10d0e3a18cc01084b707d218ac2438013090a405c81190330cfa15147f082190486024c83d8eb68a8b524c44191c1255604847a54021944a008477385448c671214319850e80430c84010494f823e147a010c94f07d2121c00984850042036c79b494f933a40042ed848520ea1b4c8608a250912160c0128a4d129e149c8968544929f253c21285cb14871fa43ce49a18bbe50524c0c603287e234422490f7130126761f494528d5b1ce435649819342)))) (q (q (ReplayFast.packedGroup 6 0x149c3034e6982d2162c14e4e6581fa4d1a731c6ef0a3d380622c8e009cc34f4428f815f1cbf1bbca9f4e5b9a9224c272cc2552099395ea08811a9cab162c3014e4d81e2004a722c42d0bae3a9c71681c89c7317746b34e358f021dec3214e338b1650ca716d65f1b06523a3cfd5fb0f3d38962f086d09c4302d4a5994189c3f106c9d584688fd3177c2e487e9117915e625585789c3b17b43e284510f75386e20c8eeb090d384e09e881d1a4120660d2881908cd384687b86089c0f10f4701c4152b5138062f792dd002646626fed4dd03a937e638a870f0c85374e26886f09b930e9ca654db5805e091c02d948325e9247e38087431066247c3bb4957ac1a255a6d4c2810c5a47326d2c6ed059214326c4c6770c9612f43504493806e124a6c1c0a7008e004a6bfd1011afb0fdc0e54d7b80d6047c9624d79a9ca500a0dcc14307a253940dc4d738d0e4d0a2a0c6590a8236d2365c6cb0d22190a6b7d0371eae044c761446d822e11b40de4d6988363d3a6b3c5c90c0535262f38d489ab3206c4988d4c9a97174c2cd8d4b1b6135563c9845d225d354624c80d50a19353692c94671a9702bc36994949a93112487b90f301521ea406e86ef2509351629a85dd0ab135062ea86109a7f1a4c1778917047534de3c680ed0f0d004e00991029a67004c7704d2f80265442691c0132625347e0099092874b004c1d24d1d8026555a68dc013298533c6009963a998b004ca8e4177802605da5ecc01322892e6e00995a08e27004c38948a580262292544c0132941290e009950693f7004cab2498b80264baa4a0c013244d230e00988c291ff004c47f492f8026508a488c01328591dd600987748193004c06448ef80263cc2420c0131e151f6e00992008dff004c8f646438026190a013c013004d1a5e26894928aeb19e402d864d04a200bc2ba92f5078e428c9b745758cf2193412893008a471ce497c44c780b64ddc14844118226477a1c9c56709c61682131c04d04c50a3603c81db075e458a13dc25d20f10836021827a80d31a1403493552936392a002c28d098e0e4c106800511e60ffc203840d1b7a36e46e189111ba613742678d2b1b92498495a837b0dfe0edc7af8dee851b131c1c9820d0d3a001447985750a460a146b888f31ba636f46dc8dc31ada193403089411bde4ad46e78d95051a10422bac005041a131c6b8869d11e615d41428bb28b83172c2ef8a428aeb01ac03f80dd000a08342638d7111e60ffc2db8793081a048c96283790aea36f46dc8dc3039235dc33c91b106a620d463a8ae518c623b42e992f7172115d6479840d07fe0de42db8db91b8607246bb835317362b94544830f2b0e2f62291c005041a23bc263c8411bea00141c984c7080e10342ba806f04ce4d6c2e087db0a4515d600289fb131637d41068393098e3314479869d125e1a5c9208574925f364c69581891aed15d647985751c6a380c7308e631afe24bca4b45758aea23cc91788ed11d620d48e08d691a5e34dc8d88d22998b23cc20683ff06f2131c34e87950ec21e8c66249fb931637d4002820d0726131c34e88f30f2a0ffc2068c9b13f60dec888875f198b198c92088f31b9e36e46958dc91ba637840178d82993701bc13392d693f737d4002820d072627ec3b184c70d3a23cc9208dcf1b72372437f908e93f745ec0978d931b86063c695498b9bea0014106898b072521066fa800510820e4a4c5c4c71223373c2618dd29083131c17782ed0a451dbe29a866b8b9e4f0a263c40d240e15942038699241e0ee48ab88410f260c0c18387ca87270e4c00288f30f2a0ffc206876f000a131a2e0c98b077208e2263c4c711e610341ff837b18e6137e37f8db88727131c335820d000a137c71c8e4d1222170447689fb25c636940c783931a8927ee4798e071c72094c32694471ced17064798e07007a1702488c8f31c0e00f471c82530c9a396491788ed0b8345448da8e6489bf131c335820d000a137c8658dc91b8619343ca85bd0f261704129937d1222326c74489fb007a45448da8e56993734fc6a8908f06921d8a488c9111b9d27ee4769447226e398a488c2532112193433b922f11da23ac8a891c11abe27ec0ae891093f71e446c949119af635623c8c12f008239ba355c7231311137e865866b03e61e44263820d000a37d41c984df13f61c746b18dc904a600f49be86450d56198c743867312211aae3558de493f733bc2db89358e76142a26fc6451c6634dc01e825509be27ec39b893493f700f426f86451ac624d67218673230d137e38e8d631c8619cc38f8d9f1c7e198c72244c7841a19ac26384df0d3a24d2263c4c709b2395c26fc39309bd24be8b891b08cd7083433584df041a1a7400288f30cd60a14477cd71176519ae2db8df511de1cec64d8313063e27ec002820d2d0e19ac28883ff0b6e00fc0e492288cd71e4c335892e93f737d4002820d11de5a1c39b871d1ae223cc6dc8dbd1bca35b432689fa993737d4477873b193524be6c98dbd1b8624bc6f04c9b8b6e1444620c12501392ff61e1957a8cd7010433548ef9bea16f42db8793206508366fa8ddd0e7a083414086c08dff23bc6e142b191e6391470882451c5908366ee8df50e7a001415886c1041a351469b873d11e61e541ff8407081a09a45fe8d5118ae1bfc1bc86890d1644441db96891935) (q (ReplayFast.packedGroup 6 0x166c6d88877103a348409e85431c36426c15589c69c27174c20c84691c2609626f1c1f503ee378c6f2841283cf25dc0f38f1d226e25cc89685d3149e3d4c4e3842f2bde27b27a9c5d31af23d4a89bc9730ba60f444f6842f138e44b452794ab1ea7594c4ac8439270e277a78ec019004605fc7a983c107963c744ff4f53883228fc88e89989d0336e42b795369c3707dc0f892ce84670f641194e138ea221dc709837e86f30dec7408378876f10f41db494d886e539ca5643b7883207dc0f885d320aa3d4c70d41e792ee106431a81e70c7e1e1c89b8a57087a253451f85e3076e412470384871b62415443a864f21e61ea49df86c70ee21db448d43b783e607dc1e083bb076e057c1fb84551ee626644f695ed03a944de52b8a3f13fe1dcc77151318baa480a896c7c124ed440e2f693faa183567c82f4f1f9e3e26e2851c65707de4e3a849c331271d41ee2e58900a0ab57642334973836225ca824c41925f6570251bd5c1146d40d60b38bbea06710ec21b8984a03b50e47fdca0310ed3fae2ef87a89fcf0a2437a90f493cf16446b349738f26117489a456f8ade25cc4f34fb98b9657727ccc7a90e4218127b0c2431eab18d431686ba9e3f1b6c4fc4f1b899e461a757c7c72ce13a5636d89c29c8f164480e4973828625ca6f3c1f30032008c0fb817f25be060a2b9d6731d5e3fdc1238fe486a73fbc80983530ae5353636d897e9407207487e8d4c92d710ec21e899e921710f432bc8bd2236258a2b9c3552a6d15be0a2814912d5148e299854889bf164c40a422b883e55ba049c10d03e6004400c81f703e2007c1c290a30a46090c4858de70ea2024c26f856f06f6347c21480db1e263c5404b8657096e15cc14083291e420b4433c822a8ae712dc32b82430e3a1adc7908617045e23b40008fb88adf27b426fcde70ea2242c851810d0022008c0f8801f06923a5406d8f1b1e3e280c26f83f702b23c6226fc1f10ea2137c0d781f303ee0edc1da91350ade15cc0d7875107fe07049578e4714613c7e0f98011004607dc0ac8f1907ee0edc2b483b49e3704340f890a31216379c74a87511e353c7631a81f30c7e07dc1da83bb08ae1e1a78dc0110692008c0ac801f0022036c2ec81af03e60064011863f03ee0d5c78c83f7076a05fc2fc95049d2b3c4c1aa8f168127242c0f981f701260ed4911844b08ae11544ef8a1314ae2e744cc409383e2148c0f9890b050a379c12190a300320e140498f131e2a3c5c74a865706aa00bc1028833221a4a2c6938f1b1e5246140cd8f1e81270434291890b1bce07c40f982850ea2004400c801f01b6347c04986b713da293c4e3863b0c5a07c437686db20160d547f3409383e207cc142810d0c6a18b400c81f70d720c1c39a8093076e1154aed95088127043431d86350c5a18fc97180929e33004400f8f9901b5379e6f3862d0c7e1d7a6f3c01f0022242c08690a31e4e036c6f48f191ec2379c22b84532bb63d5478e963d130d3c7652b8999173a277a6f3c01f0022006468f8de903e23fac8078de703ea07dc78e4fd990ea169c99d4f61803e004400c8d1f1bd207c47f5900f1bce07d40fb84551e3b104c0e08f8b06a627b2485c5230486043431681f30c7e0e141ec83db1e3a1d847fd890b04fe09f48248ec10cf2016c97a910d11d6090c8ad81f31ff619e40f88feb0c9a0ca438e86a509ba40d2485c5230c5a18fc1ec87611e3a3f647b082d103e63fec31d862d04fe09f418382f320923b0437690550cf239d4485904e9fb30434aed8f619eaa09f4760811320693c7629183d91b7327b43ad8a30918706bc09e81c1034a205c89a8879086a118a291d0a3021a07cc008801903e2007c46189a30a46036c7898db91e29148e08690a31186148c4d1801103ea006400f90c10646114c04a8083206634ac6784523934607cc008801903e2007c6ee80db0bb23c746e18903231a3c647d985230a153c764d181f3003207c487391809e3306bc84948c39366230c851810d03e600440fb81f1003e377406d81af1e32112c21683b5226a418c8c08dc29e330cb40f9801903e23c6435491809e3307cc0f889030e7a404a6eec1f303e23c4c78a82451e2d230e851810d03e6004400c81f111863c4c78a89b31b7309241238f211d2a3edc7d98f1b1e3238bc78e48c393660434008801f01b6430400c81f1065a230c6dc89231d5936e60f881f31fb2093c7f2873d1fdd230e0868011003e036c461843103f627b2461c10d0022007c06d90c1035e18d431681f3003218fc0fb81f11bba0c8c22988c31b7236f412389231a55377608690c1035e41ec85186350c5a07cc0fa863f03ee07c44d489a508a6230c3c98db91b7a0cb44da871d158a37d4002887b1ec21cdc39e84b7101e378417c8ddd0ca603746d08116a18306bc0f9801103ea00640fb81f1220541ee851810d03e600440fa801903ee07c400f82d120f6036c0d790c12207112c2168413012a36e46de8d2b048e26ca860c10d05a20c8a83dcd5d1ab641ec19150a3815e428c7af4efd9dfa11aa851c0110046176488b5093889610b489a508fa8d251fa83dc44b20f311cc89a503384860f9a800c9a3016a25927afc977016a271a79bc3312b953cc638587be846708cc8be4f0b80e601ec8bb4ee18be25862744d46503a93a1e2e7886a9cef10eca8c86d09cd7) (ReplayFast.packedGroup 6 0x191c4554e5d878e482a726c04120c538d622d8f308d5b112c356426f89ea09ba70ac26b1cb9361e2618d869c1f196485341d98bce0762705c8f321290836330820c9b531b8ca604d5391e6382a691c8f31c1d2f664798e1494ab1074afd42a385560a8a113c1eb044d290e21f8f3e8e2310fc3884a31a97253da1f7c3ef26d928a60d8953487d70fac84249fb849a354a361c4390d8527e62188d22867b102c19e49eb85864f224ecc2ed29e526fe22b8bd8932b23cc92b4957884a552a4a8c8f324d51ede0fb8a428f6b115c4fd47b38be638d43dd47b18a4e14ac5d8478d8be2569a35ed27b1c9a497217cc3a705f11306893860288e707d40fb879308a2104a1d5d53910ed0b8e0f98fff03e23fbc16c8f5906320c7c09181211d8a3cac81c824700b6518c4d1904d05561ce482942d383e63ffc0f88fef05a61af416c8f59024604847628f2b2072091c02d94631ba64b648269021252e40aa169d2cb06a6265417185f70f7a07d46fa8df303ee104c0f98fff03e23fbc6f884390836118416886350c5a18fc8bc887510ee43dc87e84731eb20b4c43387b11a822404522834f0c1227ac1c783a5098227e41ec832485c70d4c0f98fff05a218ec31a871b14aa416416c82e322f10d4e8bc887721fa1c740f88fef1be637d421c846105a218d4316863f03ee0d4c1d586bd0f1a0ca487683a503ce25dc4f6835912ad1e363d8878d20711ec62e385cb0b9e491c514478d8e3a18d431696532c021c9482686bb0622271a239c1cf03e63ffc00c801f01ba146408581d7207240ac08681230bc23d742628ec4875745e443b90fd10ea43dc0f98fff08720b640eb85a72c021c8481c43538e3a0b4431d863506a61c6c518905886a71c740f88fef1be637d421c862d03ea18fc0fb85f7021e0d4c22b841308e60eac80984c10ec241741aa89ec898307c42188e1312ed11ce22b927b1331043e3dd810f0f6d0d4e8bc887510c2214438e81f31ffe10e423082d10c6a18fc3c6899908ba497493d91a910b214642b4832b090e40e481590450486422c2609282830f07d46fa8df303ee104c0f8842d0852259c4e7847306a505c64e889830032008c0c389d902e23ec235ec10f20b211c43e5845b072a0fdc876963506510e564df87d2821f0bc408787b10f950bc631d863508a24812087c63b0c6a18b40f98efd209a0bc438d845108ae1ecc08786ed064a414c13f90c11e3d043e0f98fff0c7618d4178871b0f66417c34187b508ae11742288efd209a07c47f7843507ee07d4150810f20a60b3c3298395065636a413f8ec5218236d21cac1f11fde07cc7ff8df1024a0c440908ec51eb2091c7ef410f83e23fbc0f98fff0c6a18b40878243048e0cac35e8ec509da048c28e410f85923cac82f81f31ffe37c47fc8ec5021e0c446a089a9134e25f47ef838b0729043e0f9832b2bb609fc7ac90c1021e254277ec1f11fde07cc7ff8249086a18ec31a82f10e36114422e84570f66417c7fc8ec51dfa0434aed8f929ff307cc7fc832b2bb609f47ac90c112a2274407289849ff3417c0f98fff1be218ec31681231eb23f7c188827d0dda430478f90529fbf26a44d289a705a60e4420d91c922f13bf60f88fef0c9a016c017947b2892022a4fbc63b0c6a07cc7ff88cf1ff10e56235887521ee3bf40e885e1072a27da792c6f5044242ca790d10b27cd3c4e20c843b0bc2466c23481112a013c1e0f981f11e263c547838f211e4a0b6412489a49e5b106483b4da59b4a11aa4b6c96d016a26e278ec43d29f13a062cc91b29b4b27fc1e189ec94af10f421c89e2946f11bc7a34a318dea295a4f9c52b2cd9166e1fb81f503e2166c06882ce937f079c509459b8592166c31d8635119e18b428f95b9024e15fc6d2498d8dea54fa4b5d3470032008c093851f0306004400c84ab0135166e1888471086a0fdc09181210b351e260f387ce8b3707d40f882cf21da037407e89770da6519c2e9893121ee166c31a81f303e2387c50689a922a6483494985728b37387cb17898686b3109c2e5907706b209622b7c1f303ea07dc6dd8fff1b7a4d8a1dbc4791ffd0db63ac87550c45079e008802302aa079c2b78db90c5a18fc3af8f8a83cf25dc0f3836d076e0f0431680110b3212743c485d312d636c47ef859a92d710ec21b8999283a27ca3c4c1e7076e0f044bb9049087610f421b8a571e5a1e144ff436d86da0edc89b4487879627fa1dbc62d0022008c31f81f102aa54821b6c9771d020db43b583b703ce17a44bb862d0022008c31f81f703e205543af838107ee1eec3e08a36876f0edc4b583c1076e25dc20c9049203a26321dbc97703ce0f041db941d10b22574b14904914610ede4bb836d0ed60edc52b89731e3a28da1dbc3c1087a121c8248877103a25641e083b7295a10bc4df436d92ee3a044bb8789087a10ec1b68f2d92ee18b400880230c7e07dc0f881550ebe26641c08a3714ae3c763e0929a8f130f046a5436d8f12079c4bb8e81078210640fb81f106da1e1451b89732066119c82a88770ea220747968380946f0f042178a4f138e28aeb1c912486db174c1e084610f96295c21e83b7085e0db478e8a2b2ca626fa3c4c6350c7e4ea43c483c103ce28dc4bb51379d0225da51bc46b10ea21dc879881d146e522ca0e89989ea717a49dc4f1d8ba210640f8905508ce))) (q (ReplayFast.packedGroup 6 0x4d6c6be400782aa412c00380398cee1a8481440078a0a3e346f681db1ffa099441c8ec3000e3fb4028895100f238f2003c50503b63ff413288391d860554825864d04aa393c93390570072001c2719029206e0174403403982aa412c282826510723cd2003c1db1ffa099428288391d86393c933905702aa412c12a80071e52141c82886c70e3e19347c6803903d226ac72588ed106a4a846ce82050e82416c1a486690ec9393e0aa904b04aa3e3401c807500fa3d5c8148411206d20e602284f12495001e0ed8ffd04ca14147c6883920b649847618fc1237606249788faf1eae5534003483983b63ff4132815520963e3441c8f951d8601147274f95899640a497e8e3d83123eba41ccf8d1b3a20d447681551f2a412a0edc15520963e340f581db1fda09247fc8e3d1d86016c8b8804b1e52470c41c905aa38745c40258f2903d6076c7f68155209609247fc8e3d1d86016c8cf91bb82aa412c3268f8d00721fd43fb883511e2233410186a50542414438e92689073367441c87f7233f1a6c81b517183d6076c7f68155209609247fc8e3d1d8619347c6917120b624746ce517182aa412c1248f8d00721414334849d09c640dc81482a508223d5a71ecf8d0072141402284f124c209f498a93090136103c4d5905b1eae3ebc02a8f291b3a028c71e4ff982aa412c7e08ec3008a09f47274fc182aa365c82541db82aa412c028827103b6393c79acd971d85393e25b809b045f01c481b84c32051076e336850502aa412c0ed824f23ae3b0a0edc0510cda09c410c8ded043626549f1905120ca3ca498f905b0a0a05548258f8d03b63b0c278927f0632393c81b41db8c92016c01986a7045e23ac4788385221a1fdc116808b25e20b440c4810d1eae3ebc0ed817c8d4319e43398ffd20ae01f4310c26524cd14167c690430a0a410c3108fed1f8240a40aa904b0cee3cd43268f8d1ff245c444b88f10d4e1a841248ffd26b6463682b91818e4640da8b8c155209619dc0228d5f1f5e418c091916da06e361c7ab4ff9848609f47fc4fc1a08618847f68f3502aa412c7c6913d0486099c13e8ffd1f82404289ec04509ce449e038809a9ff33efc8084f3582aa13648254621a0860554825862109b3136481b4621a086188481484e72635188679e90510cda09cc022821b0692086415081552096191c7c68677206e1c940cc9011013e416c2a186211e6936ce8fc8ffc9b4312dc30b4d9789ba40da26dc8f9123105560aa865f1b2e13bc26d8ec31c764d2226dc1551b2e136c6d0934d2525368632f926e882313142084d9782aa365c76184f39c76197c27993489b2f410c6cac1971f1905567c6815500e601ac6becfaf03123b0a30cd35120bd05560aa8fed0c32410c277931a8c333e342638505832e3b0a0aacf8d02aa460c7fe4155898e3b0c1238d7d2052139428c9057206e05540908f291ff2414430c827f0a0a40426bec039206e32fe34284c71d86091c0aa84c526e123960c58fae82ab0a9482584c71d86055426dc27f09b6404242dcd97205114162638ec309b7066c0ca904325123e320aac2a52096131c761824700b637bc26d850509ca13bc814904303223ebc42d8f8d009e04bc65f854d071a47d41c2889922c61fe40ed869b1e522394af88154997f0a9482584c71d86091c28284ef208606447d784db10b63e34097805b1bda37bc65f87f30d363ca46be88e52442060c22a9134997f0a9482584c71d861414272902909b6365a42dc2a52096131c761819720851416152904b098e3b0c12384db0cbe29cc08a8f290096127226dc65f098a136c814926f2085131e035812305023eca152c4c71e52012c090850720a21c941528ec300d6141425b809904fa46ec6bd91652021141603581210096092433c864d0d4a23ac6cb912720510a962638f290242141c8288725049219e432680dd1bd637b46f7805b005e13742ba946d1b42404447688eb05a220d488688cd040a4bd415482a5066210fc42d884926ea141443288771b2a3cdc231902902be06440b5807703c2410c23784e30ac232fa263c0dd1bd636cc761805b09ba0454a3184c69b67092433c864d00d6048c022913d2052130c8b684f12086244c8088db31f7e3ebc7c6812f107945b60228096a2cb3ebc8a2c18b1f1944f6022812300d6449e2738096a21714647ab50c18a0e4142859c4d1206d429e25c90369ca7130c81b48f78ce61c8c12184cf267223b48a8864b1e36524c0188fed04e63b0a455c2571d8512969ad90570ce640441298fed1e7a414438f88ab09e213ac80f9029206e12946c448ab84a63fb479e9051096e4d6c82b8267091a41c472982a111da23dc455448da0861a7480f848d09ed4256037804312a1123625b9037212a3ff433c8249049a3fb48088f3d013e4144246905aa12b01c4325824326b6415c391867313121aa4794508b84a63fb23c8cf8d0f2223b2842c6f1032a3ca482acd831f1935f60cb81911f1a360c7d745b383be07742d98d7ca03b003c00581829ff3194c10194d52ce93f7e21296390f393f6621d94b11fb2594a7c9c58b231d3cfe4698e329e63509c8a68e329e3f05dc0f24efd883221d443b90f7103a18240c681ba93f701944fd4d458b0a35126aac5fb1aa935462ec8d509b1710546c5427b91e609ea131c8f304c5125601d84949157) (q (ReplayFast.packedGroup 6 0x524c390808e806b1a34003901f202200d47618063230640dc6b784d101e60284539830d28b60bbc5d890510e42415a031c0352022018c81484e92086066c7614155a2a21a5a031c0351d864044346806301e754a40ed4063a306404401a8ec3014212dc03140a19bda37bc1288fed009a424483982eb06ce447a031cec300ba001c80f80311ade4b24045403583e601bc020943d05a200d4ac9812f1c9a12dc2768027021a03cc81480a11eae018c95c84a2806b01bca1e868d222a114c6f68e0b1fda3ebc85083b9006a12dc276902900ce05520add1831ead0556003901f094622448a8949280e7239c8284035808207cc037868d222a0d040138409287a114c6f68def26c21dd49db4007800e412c0398ec3098e13ca003c15b205201cc7618007006a12dc0aa8fed02c6086c4499255043a3d5c031825d00da3934354810d1e52028c07581cf2922458c2a6838504823ff4124838c8483056c8148677006a12dc10e8f5700e63b0c0b1800704ba3934086903700da05547f686a91e52028c95d82d100c619349ad8dc9048109760398ec302b6087412e906f1ff909760ad80731d8600d427890430a9e3ebc10d889711e22264422816302aa3fb425b9029000e0924247838d120e40441c2905b06e60f8a120d057094a201a10ec0731d86058c003804f00d64c6210dc16300e63b0c01a903709e2410c25b815b205219dc0038d5f1b0e3ebc7ab81231c99058e0aa8fed00e63b0c81b815b2052058c47591c11b0e3d5c15282671ff9058e12181551fda193401a84b702b648bc8144155800e055482d821d06ee43b40ab4155806a12dc0ad90290cee01cc76184f1208605547d78d5f112e23c481b89071e5e090c444905082ab19b40398ec3006a12dc0ad90290cee001c0278ded1bde04bc0369173014205547fe8261012a086410d8769021a1f6c1b38413075e0a34a658f5705a24aea0aac0731d8600d4003812f1076416c324806d096e056c814883d048609340aa901082b701cc7618e3b09ce00d48254073800e056c8259289208601cc7f692f30c2d01ce003815b2096197c02780731c2e40a2039c00702b6412c944904300e6091c1288ffd202246240b14073800e056c8259289208601cc0b1c1911f5d01ce0398ffd000e056c82592892086462430b4073a06e00bc003815b20964a2482181910d0a3ebc2088f5700e632fa0adc15b1ffa00d40038497206e058c7f6824104ba01e40ed901082c7056c7fe825f205219dc12a802f08223d5c03a824082b700d424b815b000e09c40b18fec84e340dc13887f3221a39d416887f711e21fd441a815b049e19e401a84b700fe00bc4668e4b054a0a8438e872520be414423c8507024e0ca2138c035096e01fc1388fed052240dc1528d6e84e3056c282800682c709c469d415b849e19e401a84b7000e40442ba8fed02b609ec79482c1043a416c97b88eb238212dc8fc81632051056e33c8035096e001c3f987f7221a23c424792f71f5e416c097821d21da056a13dc05b096e467a12fc07d04f5097612f8d3a8483001c0278ded0482095c12a901112a23fb2120c27b205219dc0f98035096e001c6f6839320ae1a4c177926704ba3fb4017903708223d5c310810d022a3ca46c181e10482484a310c02f286d0e4e13d902900ba40dc40392d90c8e4304794427b806a12dc6f684e3208640dc1c990570ce61c8c13d8fed04aa00bc72588f10fee39447ab82ed24ca099430bc19b20211366121926687270e4c3109010872700d40b1c4e300a3066c8214035800e013c888905b00a2058c01a8ec326363fb40178701106a23b49d890511b2e185c101c725206d00d63518007006a014402793b120a20e4c101815d1e510e4e003804f2762414401a8051106a23b4445822fa6b6415a01ac0072222416c0b186491ffa4c6c7f6803513f615d47d7822f1d8500d600384d926363fb47fe816300a2444482d80351d86132c01790290e020e4c4198faf221a123a01acffd000e4c6c7f6804f276241440b18051045e3ebc247883f106a080c01a8c411e5108be027849d0c5a04bc0368669004d00d6003804f02c60144888905b006a08bc04b44d9a08613640b1869d000e44447fe867920b60144324804f25ee27ec5d988ed1f5e20d43b28ec300da025c01ac273024a3fb479480350e011d961e08bb300fe4c6c1424163800e40440b18fed0a0b09c40aa4163a022058c28282651ff919a6027923523551416808816304fa19a4003804f27621414828466982c609f479a416382c63b0c6cb805117651416761805b0cf200bc02880072222416c3249037054a1c946b7921a82c707a40288007009e385492d92d71ffa3ebc02a806b00e202747ab902908fe049481b8f290986361c05180351122058c9414051800e090c028901102aa3fb412a82491d8638547fe41558cda34ea028c2530d45001e0288faf000e45148084051800e40440aa904b0eca422c00390110a0a3e34028905b24c206547614051800e40440aa904b1f1a1d947f691b1106a23b4334902900a2394c97b4765800e40442828f8d032a3b0c13993088cd3141427186690d474c6c7f646698a0a138c0288007202205548258f8d0c9a46c4129883511da1a8c472920f0d2246320edc18f1f5d0146282815520963e3433b86790ce640a47fe9057264a) (ReplayFast.packedGroup 6 0x415c79480739eae40dc3918d9a806f01547fe92072b1201bc0f98007203e00d4825826702ba49949948037208601cc7c68881111a1f9c25380431fda46c48089321031a3eba039c0412b26009c099857a806f099c93282d10d324c747ab92071936159c7c68faf0256017c01b818b202100de0ae8f290146001c80f803708fa37b484a927f1fda04340f4933480ab01547f6804300e6090c050912720510286003901f00aa3fb401a904b00e63cf482880a11e5238dc44191c1049a404498a916c814300d48258073049a103c808407380e6414402a808b9e7a3fb2039c0551fda00d48258679000e407c32580730d4a23b48a88e371e52022c8148273024a0af2045c007203e00d482586790c96420c039c0350406412a02ac0352096092405088ed00a9018e8a887e280ab001c7b2901e809b001c80f8035209609247bd4035800e407c01a8ffd009a3b0c039805501923fb40318f8d01164b5c04e8071024a40a479491f924f24ba2045c0351ffa03247f6804d1d860154003901f09da22148144063806a3ff40648fed00aa01cc0268ec3000e407c0319011048a34b484488332086470427a808b011d018e01a8ffd01923fb402a804d1d86001c80f80632086150444191c101e613b404740f380e61862031c073009a3b0c00384f500c5032602a8073009a3b0c003901f0cc2010c84f90290192410c27a80f31f1a044c04f809b0d7e416c0358687077a3d5c094c16520ad044e0268ec30192410c8b38faf09ea015401a8ffd20220eec1c48c9e81e7013476180c92086459c7d784f526fe015403980351ffa4bcc80883bb013a0e245d183d5062a324a064c04d1d8601cc84f902926fe07c402a80351ffa001c80f858302523e34979933f01e6416c2a6857d0caa14fc8fa806d025e393444880c922a2044a094c04d1d8601cc84f902900aa00d47fe8007203e223c8fc411389263ca2079d011006a0134761937f041a10bc6f781931f5e37fca48932d1d9501560398007203e015482184cd206d01ce02682811d8501560399011096e001c80f805501170134761807124a64b5c8b24073896e013476180070506018e360840f0e72143a02ad0a720510136003901f216601546ca806300aa013480880351ffa4bcc7f6827f011601cc0779050811709fc32e812880e7091c003901f0cb200c482d853f251e41f4446819105561f9c7d78f29040a04bc023931080c7415c03190510d8e001c80f8651006a3ff433f8055009a404402d803103d611f46f5807325e63fb4123808b20b614fc947907d110622340c8910d11be1f9c11692f50e8a081416b947910c63cda045c0351ffa0134808807325e63fb482b806320a21b1c003901f0ca219fc0f5847d01161d0446f88830d2e40da045c37318ad01ce6ca805480c701540269011006a3ff4031824700e5018e02a804d2022018c039cfed25e63652031d057206e00d47fe805b000e407c39c804d202209fc33f80310de247ac7948f57059204840399487064d01560269011006a3ff4003901f208601547f6827f206e018c82b808b24de38bc814408b806a3ff433f8247000e407c32c803103d611f432d865d20a2416c34b86c71106223446f87e70eaa0812031d043009a404401a8ffd00aa3fb481b827f000e407c39a86c10d2e13a442d888280ab013480890430cc209e49379029009a40449798f8d04f2198401a8ffd00b6001c80f93f91e5240dc08a812920ae47e445388910e3a1c848a886bb20a20ef4318916b20b5013601a8ffd00aa013442188970336410c0c78faf24a6023a026c0351ffa0134441819b2086063c7d7925310b5013601a8ffd0496001c80f8031009a3ebc30d8490809b001c80f804d2052018c7f6925320864a3c82d808b0fae3e32045c275267d01360318fed03e200d47fe824b00b6001c80f803111b24dec9458faf05a20e1407988990ff206540458f8d021a01340978113128205f2089c07f1add03ce01a8db280c7015403187f501434544039408fa3f240a2039c0072926407a031c0351ffa016c003901f00aa06547c6824b078200c403f819b031e022c8218faf025e494c81490371ade42140088de71cde153444891f480ab001c859901e806b09a402a8ec3006a3e340ca8189202246247d74055800e407c01a8f8d007637b4705806f1fda50f416880551e52460c7ab80a3206e04449ad905700c602ec155905128b612dc2768a4d2051018e32c88010ffe23f4443967525d2414425b945a80ab01bc35440358d1a07cc6f68def006a153402a8ec304de01bc88a8041269e410ca1e84530a9e04bc72683ad004e23bc14d8413015a07048d5405580aa3ebc0318fed25e6063c808406380aa3ebc003901f206e134403f868d1bda37bc0c7901123063d5c6b7807304760e841cd88e720a2018c82b905f26064b447b14055a312404402a902924a6014202acded00f2098c7f6918920221a34a9480a1025e001c80f903709a200c403f81f300ba374c8428f291ade011c0458e6f0fe900d6003901f006a4bcc7f69037011e50f4932805500de40a476184bf09460554448408f800e407c01a92f31fda00f48c48faf011e3b0c1378e15208612dc276902900ce128c448915123aa416c136837306160f9a047c03525e63fb40ad903700e7044c003901f09a20bbc82b807300c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43b4028c05100e618b431d86ed20a501464e3805100920ca4316863b0dda00440fa80190c7e007c36d87cb220a1e4c67887611b72413a028c0490652256402881e700a901460288055937652ac4b7405192ee52ac4e1852b2336027a024c959009211dc026d6712c1a14ac81c40498c7618d4316805700b601f40458473226a1c6c00280490dda0c9c0268983133e3b4c4bf404d8b7a16dc8cc81f3002200640f8801f0a22036c78c8df70a3641d427384e5050a0f6c8ba404980ae022c31d863500fa11cc38d830f009226d44d286f51bc5012603e8057011644d42de805b08e60c3c02680050b6e18ec31a871b03e601446b8804900aa023c39085bd0b6e146c28592a31ccd01560f981f10592143428d92a309ce3b1a028c47900a101364c1899f12fa013423c80548117016c0d8899880fb016c31d862d05fa1bb403e81b11a9a377a03ec62d0c760bf4376805b00ae07cc89a807d0116023c36d809fa2b625fa047cd531c4e091471f408b8606456c4be407d8c5a18ec17e86ed060611e402a8e830db6268a02dc62d0c76016c17e86ed00ae01f489a80731bbd01f6316863b05fa1bb46f080738db6271a02dc1cf00ae256431d86350c5a18fc69c805b01ca018e6b58d6d2269016e0f981f503e2061c23c805b13b6172c29585e10c0a1b1446988d7136e43f4407830f134a264c03f811d015e0b3c369946721da259a02dc1870c7618d43e2871b2509015e31f862d0c76113c31a844d1a721144178847112b2015c18786ed00b6267c4c1897f0dea1b6c872405b80b6529c4db405b81ca3ddc7ba86f50db6273202bc63f0c5a18ec2278635089a34e4228844b05e211c44ac805700b607cc4c2897d1e4a260a02dc9df01ca1bd47bb405783e628144cf89e3136a03941108f6880ab18d431681f31c622f6412486bb1cf901460f98011036244d42de8e3117b2466412390631aad013631d863503e607c43d0871b0dea012489a8e411c52091470640499a46390c1228e2a8073142c2fc81b1004618fc3c990610e124abc6fb853c806f1b4c28840358b96387a018d0f721e608c49d7948a8053083c68e40158256017c3ea400d80be028c99a4007806a412c003901f001a133c81b400d800e407c01a904b002a3b0c01880550072404401a8007002a00dc27d9037203e3b0c018800d209639440c78f571f5e012402d8ffd0d320bb4a94802911ee415a024c035006e001c00a84fb09fe3b0c01c9011203e412c0c78faf0ace00c400690371ca23d5c34d81951e52379c82a4039806a001c00a901f1d8600c48258063006a001c01c901f001a3814825402980ae442a00ac00d000e407c01a904b0c96005482890370e4a01243528f1b1ac223ac014803b007a3ca48868f8d1fda049416082731fba39341b78faf2022123c7dd8ffc809300d482586790ce608bc7fe40159e7a3fb400a905726b63ff40268035209619e4003901f007a003401b804920b6367c82184eb011d01263988007203e0034331913f054234d200ac007203e3cf47f6803d001a00d4825864b0ce6461c01a91812095003601b803520960054828804920ae0034761918100e500360288ffd048600d48258ded1bde095c12a9011001a3fb2039c01520a201447fe8037048600d48258007203e01bc0398fed04a6404424684eb205240dc4918f2925d2366c4418f5723820bb49778dc900ce3eba039c0151e7a4142028c03500a2412a024c035209601247fe8051849e09240458ec28093090c01a904b1bda37bc028800d26b63fb412a8ec2802b090c01b8007203e00d4825864b002a3ff41278249049a3b0c7f69011091a010c04f84eb1226416c81490371eae1c946c38d9b11223ca48a882c1247612541b78f8c802b00dc003901f006a412c3258051002a00e47f682551d8601bc9ad892320ae3ca481b871f1311005601b80510486001c80f80352096192c6f6801524ce415c339871f12a20124794852f1c6d014601a904b202212944554015848600d48258007203e37b46f78015001601d4037807d1eae3b0c814825720220afc02882c1056e3ca469f81291c6d014615f821504320d84312862705ca08ec14f8916806f00dc761805100e640da006c66705864f8c10b800d00160da41b0823f05ca18bc14f8917047101ce01a904b04aa3fb41278ffd048601cc391872520ae414426c800b27c501ce0399029006a412c003901f006236244769151236901ce01a904b04ae404401c82551fda093c7fe8243000e407c3258ded1bde01f494684d90596415c3558f2880a3001c80f80352096192c02880732052028435086a68143001c80f80371d8600c401a904b00c7018c4764073800e407c01b8ec3006a08f48254051806e3b0c01a904b000e407c0398051047a40a2039c007203e00dc7618031006a412c02ac0630fe9014681b9011000e407c01b8ec3006200d4825864b1ca2063c7ab8faf0a32415c339872313123ca402880371d86483c31a8d83032a3e3201cc0350072412a01bc03700e62eca01bc073006a412c01b90290cee01547fe8007203e09841358fed20220284b3c8fbf0f2102867d78067006a412c0038f97203d01ce01b902900aa3ff401a904b000e407c0508fed04a640449ad815d20ae3ca498a8072814300dc81480551ffa010c01a904b000e407c9ad815d124a) (ReplayFast.packedGroup 6 0x1b4c079804d0f9503ce4d489650ba6387a03ec0d103ea07c409482cf085e44da02dc0390092022c008863b0c5a1bb4094805b060a03fc03e87891351016e01c808b00b603cc508405b80720044316863b01161bb4094805a81e700e4008862d0c76022c376812912ee26ec36d80f328cd04a6067950281e724f443f803901e626ec8bc89b681e718b431d808b0dda00e421280f3292a1f4a079c93d10fe24e442780af05664f2c1f8846913a500e6024808b002218ec316830906360c5423b8471279a26c44d189a50dda00e44b286db084a0a242889467015e48ca024c08b002218ec31680f302aa0494024831508ee11c437680390a21012604580f302aa1f2c008812304860e543c9807d025201241924129802211c40944155811607cc0f88f610ae504a62cd832482273b44854907f048e3b92079c243011607cc0f88f5501933fbc050d04d04923ffa04fce951489024e12290b0811f42f4854824920fd022e045809f011e004431680cf0bb214442868731012615fc28f408b8116023c008832106320c341fa80a1136e274c4c1896713c610940f38ac50bce276cb3189d48143028404f801103e607c47ff8fef05c6092482c87352099028604780110e6e1cecadc88fb0e7a027c0f981f10ae5022e0088b852596027c047831f03e2022c092896b0dde1cdc39a89f71fde0924826409f80220c7c4d9408f80220c7c04789b2812707cc0f8873b0e72151416a906d049e4272047c0110246022e0f981f106d61cf42b9407d83e607d422d956280e7177c00f40638836172c29586db21fd015622389f280a3111c2e589f2809b1e4c024c1af086644d201cc5b70b7244d2011c5e11ced007e29586c4802318b40f9863f0092008c18e803908f211dc2388011035e44d47b987671b720ac44d940118092008c18b8011003e036c01c847108ee11e418e89590ade01340d891352196370c6ae8245200101364ac804900460c5c008801f01b600e439b873d063a0c2c31d86350c5a18fc69c8f5f1e0d00e60248023062e0c2c4ac863b0c6a18b40f980110c7e007c0288d3900aa024c03180db007201344b694e1290901366ad804d08de377201cc09303e625fc4c1896100722612031c9590092008c18b809300a218fc316863b061618d469c8055063a07cc216806300e60394ad2898480e718fc316863b0c6a34e40f98011003207c40b8836b1dc20262031c1f303e23d147a18063048a28da02ac317063a0c2c4d2897d0352268c144842501ca024c6b58d6d134e1c4440d94ad12ca10b402a9135136a11bca718a431e8d01460248023063a26cc4ac804900460c5c22781b1063a004400f805101b63d7c0264051889e06c40f98011085a44d42de90cb1b7a466412390631a5500e605a82211e29008e50980230b9601cc02481f108363fbc01c8313060243b44bb8051134a10e412c835920ee1d444f6813d1c3501460248039062601cc0f88fef03e63ffc008801906d6092481c904d1f6e3ecc8158e2f204100e6011841b0b9601cc0248959012600e403e843708d2387c43a887721ee43cc028407d83e207cc008801900fa269a028c6d303e63ffc20d801103e2022c0288391071e25c47d8860920c60dac4da927712f9022e0f98011003207c44d1807d812a0daa01cc959012601cc0f880231fde07cc7ff80490e3a004400f803912ee036c795896d086e0d644f6807d0782384a01cc049060e2564049807303e2008c7f781f31ffe37d46f88df30836172c38e8039138e01f41e0808b139e279421c828922f20e1c8e4408b802207d400c81f703e2007c2188d1b06f610d4b19407d8486404c13e827f1d8a3614826403980920c1c1218959012601cc0f880231fde07cc7ff85cb0e3a01f4809803904fa09fc4db89b91d8a4134114802f0c9a50d203ec3c306aa59244e8403980e607c40118fef00920c1c4ac80930836172c235887721fa41ecb008751069e1b4c155923f00a23cac0e18a57007240ca011c023149101ce0118a490092008c4ac87cd142601cc04982131b4a21dc87e8db920f501ce024873d03e6004400c81f1062601cc4d94057885e03b2011ca1303ce175c8d980570bde284c0f385d7009218b400880230b32127449a86108047284c20d858300ae28fc4ac85ef03ce175c024854d248e456c3e08a5708d221e440b802323320fdc22a81c9090e04f40d0816b13fd008e00c8023030643b4049405792b2284c0f380490c5a004400c863f003e015c04a831304fa024c3af84871a3e36e4807405792b2160c50981e70bae106c024862d00220064011863f003e015c69591170ebe3b046dc949d1a3e0f044614057810602144cc81e70bae106c0f981f11366288435b82851d020f0488e8a3e80ab06bc21684728093012452740519be23fbc9c59052809b357483c8ddc8093012402687cb00a2012431a862d03e6004400c81f100ae0bec02a89a90d7601ce04a857280ab0154026804900b5015e02a804d0092015c02dc1e70fa5015e3c9805500a201244ac86350c5a18fc0fb896f13a6015c506895f130e06c422e83a513da56645044057809225644e980510c7618d4316863f00b6015c4c38d3901ca018c16382c52929015e3c981f70362015c4b9405b809a18ec31a862d0c7e233c22e8d392509015e15c82c729290136026895880ab)) (q (ReplayFast.packedGroup 6 0x172c30188d7113a0e94101899a874b04f41d2847d08fe37146ea8dcb09c6254caa88a1a891b289450a4435916a26721d7c75120490e9623e84830749080e2fa847d08fe15442279677014e4664101804b2032159c80a436985aa0da44bc439b845246621b4ca4114b20acc1d78369133621644ad4369886a17cc50a899b08a252e4519839b06d110d6159899b086a121e4f7839b146510d622e843507820f2c500847388ba1e1474b44358036435452844118f761efc38487d2881f120c24081a90bc22da2204c53902ea053c9b243eb8dde0ef607f8fbc875f17841d740f78b6603c607b80f1004d0ebe0d484810906172c5b4439b8b9e0e6a1d2c5c90a9222bc8e3439981ee505a16ac2b30bba153424184810b960b545b4439588aa3ed21c8c3eb07310dde2e5860285cb087c9f942d5823a11f423f8dd51b963714271859c8567292c08ed67105aa2904159897905ca178c08e87c71466069c2e88395051a24c44a18a51277644944f082fd13910b961bb811c856704743e281b70bae08549b5813d14b20e9408e82e51466173c159847d09061204511899b0b0e06a41c843a585aa29021cac4830902178c43743778f8a2962172c2d50bc6179c4ba821513210b561bb85e91a820e540d3811d090612043e285d305aa28e417283a5131d0b9695e811c85ab0e54906811d0ba61f142c181a70906120417288ad10de4af416a439592f204749e6837792b60ddc519438f9a9235621bbd20d0b060d4c4bc811d0baa4dac09e90ed241a160c23e84830b9e152445988b1113a24dc1c7839506ed0e3e2e7811d0bd20acc30887c7071e10943ce86db14a10e3e4e2852913790b5616a899a823b047450a43679d361ae2158d25d0a321f0a08ec11d090648342c182b11f2258d409e843113de19ac51942b1a41a160c1c7411d823a483415985a0823b04740e7920d0b0628cca0e8a01086e173c1b3411d823a1754906858305660ac41c7895b133606bc1d78247000a15821d7c7090e1a29645ce89e0856348342c18a410562266a1d6c55329150e962f3886f1ab1047690682b31446256c2c18a510bd60acc2948085072a047444f80af1022046c06e91530a3a0e2475b439b88fa120c45e875b0a8d0e5623e847f010a138216cc7a1070a0b621c9c78b000d0d9e23e848313360d9c4bc86570bae27bca4e941d027a28042a4887321d10e464508548823b021423e847f023a138444d880c871f0d9c4bc4389808a01c404b42b18bca0ac48c9952c870f052440c43778566288a1b9c3cb20910d9e519847d09060d662e881450c82570216cc78b0ee6001a159c3590b0616641b382b314660b6421e85990b0611f4241847f0902173c52089790bc6195c2eb89ef293a04f42a488ad10de372c2718dc485670acc519899b148229644bc85ef08ba52e44bd8369838227ba1b3c58306a628ca1b0c6d30e7d0d66159913113350d4e2e9847d09060bc60a2864129110b6616c82eb14290bb645b95b685d7175496942e58ba611f424181450a910b6650a82e505d617bc51993b90b3229642e981b7034e29042f182d885d70acc4cd42e58566266c10a897885c717bc2eb861085b3120c240886f103652244bc42d781ba075c41789491a9e37da16ac5e714b10b4e6fb87ad24910ace159920c859721fc56242c58956398215fcd4910e90af646088310c290ace2cc82b31482179451981a90906120474342b38b320acc2f28a40856722ec2c18a410563120c23f81690ab10aae04183d303490a9621491f2853717dca664291a17a3c0412590b0851b1204241886a8507127c8f3427b8b2222f4335893b0b5a22d44f34279883652fc4804275878e0f2c6364271ac163222137c24523fd09b62f78177233109ae2ef85e116ed099e30285df0bc22e22131c5f90bb20594130840707fe466400981c884c306bc74885c484bf52242c88e6c84bb105c78e42558866072a128c87d116a21d4879843d0bbe172c7cc8034848f17ac28d42418a56504a11fc245213508f611e814302922c3211ecae5028a31c211dc7431129047e08f90e6802300443d9422f80223c7a116c0110d7908a60088d82843b0044365421b802237e210cc0111c01085e0088e2c842b004472240c180220302009c011002508360088d328407004469741f7802227e20fac011297907ce008904683e300446624177802205da0f3c011137d076e0088b9a8387004438941c1802222920c6c0111511061e0088a2882fb00443da41718022262a0b2c0111281058e00888fe82bb0044497415b802224420aac0111081043e0088642804f004401340f381da0f9204fc5d725a9022e20a8f1c80b7111c883404d842649da024c4312c6900e68d190f921d1006620285bf0f79004601c96710022016c024808b021a18ec31681f303e2013418883050dda3ffc7f7903920a6027c0aa87250a4a413413f828120263b1400c829102421fd46d78f2a803318b431d86ed20a640e40f98fff0c6a00647ac80f320b21c6c2fb810f0a3a46140cd904482ab284416989dc81e71c8416c89dc809b00e402d8049011601344d4407d819e17642fc80fd1afd01364d880110c7618b41a989a505fe013202dc0390092022c008863b0c5a0c6c18a89b1009b268c37694a68073012404580110072016c2cd82ff062226a44d2843900fa) (q (ReplayFast.packedGroup 6 0xd043c9844f075e10b4af843afab862c8c55183af04be33e21d7c52b1a190d864718d368683008c551844f06c21f241a0842d2be50d0668885cb0bbe0ebc29584751642180c1a088d2875f172c6868639189d0d861b0962b085a113c2cf8dd92be10d8668883171646177c605962b28290d4e1d785df164a52ac687434f823a43cc223828910ce1ea43d382ad03de1d1c37c834f12350d0640e948919ed0b2e46888d321e643f43d4879d0dde0d8211dd50f038101b62e586050c0e177c16540239a1201b4011823b16fa0d041a9944a8a8b0f2ca6743b3a1aa320a1a9c70b083610ec2f0846910ea43dc0eb80dd2ae108ee2e5806d1546008c16883b316fa0d0421d841b14b608ec3e78d0f147637cc6fa8bb50a8a32ac604912106a632022a2c11d0b9610ec5628e1f04b221d432786d721e625c49f287430cf6238211dcaa300da008c5be834107660c0411d44dba566136c3ae423b8b96106c21d823b234e0b2e2c88cfa8477172c21d841b14b60b445da82cb06ee279c5ff8ac51c3e096443a86d721ee43cc118897127ca19ec37e890504750b2e16588dc868301b466a42cd823a109422485cb0c0a464446888d321e643f4a4595dd0f3a1d0c33d864f0dae2382011cb7d15460b3420d8023189d0b362e58c3701ca11148ca943e84b7106c011406f9e2639ea036cd09059a2df403695c305fa2a8c2f08d0d003e302a036c2cd05fa2a8c1668b7d0616151421685e10b9616c42248303068214ac00f96671db618148c8825b171603743b588d10dde11e404190f71d8a4d5c953806d17d601bc89c4341885a06bc226914b0a8e43dc879823126ae02a49f2948b02be32ac06e86ef0ed64a9428f8341251a44e21a0d0f329161dac87b823102be0eec11b912b0682124a2a2c2fd0bc22a8c60583af803e2c842a79414859b2a8c166854516fa0ebc2a98c4d21da166a2a9d0ed154638944168855088a03944af8c0905120b848a586ef0bee45721d7c5e10b96154c6268ad90a56109c30288d111a643dc40e90fd234606ec9c89113185a04f41d78c1e8aa7172c4af80e5088a16722a2c5530ade163487685448adf2d145bd805116fd154e1d985750b1a172c2a98c4d15b214ac76d86050ed6234446990f7103a08c42bd939102be15ba2a9c5cb089218742a9457595662dfc2e98586859b570c5518b7d0aea0c741668c51178616cc71242cd862e0c745be857508920b3462794e301ca0a24416885505b616e45e08221195916e6212842d089614fc23c83d72c4e320c9f78bc08b670394041882d101e527c8a54575862e16cc18e857518a22c945e18c0d01ca020cac3457588920b342ba8829103a506459145b387662acc59e94150b222dba2d8c5e11a1e007c17e8c0c8b3b11d4a1f459b8bc2257c00f8bd08b1b31444af8d0e8a8310942a04587968a01545bd457ba9c64d5c6164575a9c6313a2b7c62b183d151e2ef88d113ce33da12dc4490b96177c6048b8b0a56020c76d860523221dac46888d721ee211c118935702be2fac85083bb17ba087c21083d304b61c7cb3245458bbe172c2a284490a8e007c626855381ca50fc2a7c59119ed151e5e8861d1811151659e801f16f515061448a428a7f11240d494e301ca0a249cb876b27810b365e89615059a2cf2297c62b2a2a1ab2282d125223651c227fc5d71d4e072402380a788aa09b405392dc89e716348d14379885e082419d837889db167c82240ed885603b41eb8163042253ea272d6311275123621e90f1277502ee01980ba890f175496d425184a245e2241c4271e39120602f80e7086b207421a447f8f8a456221ac11d084e174c69081bd025600cc8fb436d86760f641124353823a179c224841508d221d487987a90f4e19ec7bc803504a21d543ac92e08567047420f846910ee20742e982591c3e496469086c701461f941b6428d84a22b1208ec48d08fe294408e8353142a1064276828d0566563c4f0843910b211a44ad843510f911fe14684ed08ba0acc86a848688fb115c3c2841086a712341a9828d851a266a1a9c4e5257a256c89d82b3023a17342418481034e2da42ee842708fa11fc1a98a27145a563c29594ab13ae243430389c113d2234c46b881d21fa227492c8d2122261e74aa880af027a1d443698a1b29ae409477084ab135a4fac4fa82212155139608e84e506a628e2270c7850c550a3627982b30bc204742e681a70906120421385b110da0a34412893b11a6444c302827709fe282c27082b3023a449429589c1062a254a27fc11d034e120424182b30b9a17842d8887f1e9d13ce15985e109ca04742e681a70906120421385b110da0a34412893b11a6444c13b8a38891b123415944ed89ca2962274d3e5229202a2272c2b30bbe04742e684830902069c2468b6880231c3c00844e1ab8628b226cc5f901fa1482266c4570efa1efa101c7851c69047608e82031495131e3e9960c882317dc20840f58bb206bc2f88ee11aa2171407a80f90a72009a253c5f5035e3b842e28d510a7205921cdc44f0bea0e6c2a843ab8756258a252c875296112562598493818603540134203891a080a247c6db1fbd08b622e822c891b1644519440f8f520da63778df685ab0a2402d42638202098a101c2d512f20da410182b2874b10cc9ce42039482172c2ef84830902103c2468b69279a) (ReplayFast.packedGroup 6 0x43dc42a886510ea0e4208ec023026a04740f981ab042a05f412e94b1069e21d20becc0d158a05f443a42158836085443b90fd22060a546864215842a11a223ac3d1190507ce5518023026a04740f9847504ba43b420d846910ea21dc5018b251a922aca23ac56f0dde43b40f282fb02be161c501887708d62b1423a458788362c9455e843d01060f54235939510f2169c40b8259033a068c2a18b148adf0424942420d8f2a45fa0f9c1f30e3217b48c58da90f06083437585d5048e4a148d98107289e142a0f9c71908c224b40f98dc10bda1754a7a824684bb10f421d8b7e842b10ec5be41aba2b6047609a8023023a161c2b7825d168a06ac2ea841b08d221d443b8d491406314456c81af042909768968c51158a21dc501825d15b115be2f593d30b3617548bc887502fa0a24551917910ea214421c859d0872106c28886d30ade387a2ced15d0dde0b840728b7c8b37154c591825d85c609746a882630b1b1cdc9424587823a04d423083288af71b7c2bac8f90a45047608e8c4e8adf169c2e78e7716dd047609a8023023a154e7fd9178823b43b45914015823a0052006c11d0019153e08e8752844f04741134547823a1f72004c11d0011148e08e88a289ff04744634483823a4a8223fc11d0c450fc608e88c48703047446f4365823a1f821a9c11d0fb107ce1e58cac835710ec21c8b44826b06ac66a81350616008c09a848715462c8c21385d3034e0c5cae18b7d1816313ca5680b5088a0394144881b10ce43dc197836507e2112c1ed8808826b008c591813522b611fc1c0417d967a3524606413580462c8c09a838100462a8c59181350906184c2ea84270f26465c70e87150e1e148c5be81f302fa4d4c24b80af0a16496436986eb1042213c62793cb181507ce2f585d529b607cc27f80af24b2206c87b8c4f06a632b2291c023164604d424185a10c2513fea4a913f28be0c3c5e044838f8a0e066ac834f96fa35246884135acbe523c22785ef0baa040424180af042e496473988250da624f4285911300961d440b29229026a44bc21588f31aee0e041a74483a41a17bc2ea85d3292a454c369946712761fbc9c894891a4204f42418a3102ee12642d04483881a0ffc47987a3070231da236d4952762454a1f8c0e529c62f0c041846c86cb15ec6578c5106a71104a5b434f8286051463b43418a1617142458522867b051494841ab804606ac66a939b00462df468690ed27ba34446a48931052b302c67c8425224509762d0920c842b17ac3c987c1248a0fd42e2874d2c2e14f20dcc4570f8255020d6c43109fd06ae011821519a9045e2e993908047008c684406da1fa580403691c48167106c21c846310ee594c36d8289236e01b62d58a54804701b4011829501665584551833d0bf206e41a9887510ee21ec43e884d115e43f440788b5022e31442ef89e71885045e08e85d90b965804369850b0916144405786dd0dae41ec3a890f3083610e414482ad03f207a412e85df0f521e9c4f386ef0df21d0c1a78521118a06ac0d680dd11924fcc08b83410eed09762ec85cb19f6164445e89e704ba32121a9d179158a31421a0c081044d0cf60dc9637181a28942c88bfe8373117486a8c4f190610e41e88ef119f102ce14a841b154601b401180b30a56149c67485f91aa206e4604833d189a04240f2958f2afa14840bb8d0f0dde32dc2ef83cb27290cf62ec841b0b9610e48bc828904b200d443b887d0ea21b4c42688af21fa22d4288850b015e122c67b82ad0b2222f44f381f9190209762d68431067a20dc2a441b98836172ca8695490da604f467b96010b2209ec49e85c1190221fc68781b922f23132059c2950682008c1a98aa30b9609740318d0f2b1e0d92031c5cb2ca6123c0318e490db60fc41ea83d1127224ec42787ed116a1ebc425872b133a02cc32682050ce6165448e436585420ca21a9c29500da0d0401183652b1e106c2e58353051a344223ac3d517850eceb12803486cb0d948768bd086cb10e401a86d32a1a0ca21a9cf1d1a1d0a561a08cd4837311643c98295086606c420985fb0bb20cf208dd58b05c101b6011915b189e008c5518341037201b492e80dd06a60d941d984270b9610e48bc822b1ef200d483b887710f621f43a886d3027a207440788b5196202bc23a8c810a56046c0cb899c88eb535c19543b39546172c60594ab104631321b2caa319a614ac12f8cc686a72c0c5908ad922f221f445a8475133901b68ad83530b96151c1b2806d18a23134295848280db45e42a7887d1a1e22d4295806c86cb335c61b805519a506e61a08aa3004606e41b28b2322d2172c66a83b3045610e462743b388ba0eca1b2c54722b6109c15083650a9e314421c9077028a33ea2a7c5cb2bde109c2ef843d1722289478e8ac520ee00d42c888750332193c87993951b56236c4b84365a8360d94a448cc686cb172c40e88d3232a180a0dcc3651646456c213845d0b96153c05a8cd5104606e486a8c1e8a9f172c5f98bd1087208ac86a8bdc86cb151c8ad85cb0a9e0d94628882319ad0d96a56881d11a621dc410884f06ca1b5c9ff864f103602d421381a70bbe2b144f3834f186d153e2138bf317a230348bc85df2cc62ffa2a3c5cb16062c9420d85df087a469c23ac59116290d061a08d08875f1d8c82043418682456c01143418046)))) (q (q (ReplayFast.packedGroup 6 0x99c1d8c5fd28950a6e21e843716bd022e5b9828d0115099e09d810500de106424d81050b9a21dc40e8cb110fa22d409d803b0bfa0a6c057862304ce044408a842f0f9a37cc7628f590be20c4c8f28f3b2a9e1ba428786e71bee12ac28884f1031a16d447185770af20ec422f46238be61ba418986218e12084c28d850f253e1cfa14dc10500de04ec20c829b093717fc5a4429b8276041443e88b500de2e1ca9e899c82770a6c180849b020a04eca0e84192c5211a209dd41d020a21dc40e90eb027a173465880af053600ec37483130a1e04ec98d83e5294904ee7708499020205943db815d0275126e14d804d00750a6e8ad829b020a1064a0e9629233a5074b148105083211a408284190b9a126c26bc8770c4214ac26b4621883234642ef966289af207487590fd0c0e150c83d449b9a0614ac78e8d06853717f4111d25d0202088c06b815d24f9088e92e927d0202057422e87d3082246a43c0877b0436190424d4105a1da135c08288dd10fe234401d86230bfa565c87b862128961f446f991210c960a6c111846a8c9737dc1798ee08c47234487b83010c432b7c7128ab684472bec1118ab689af43b408288dd10fe456c8bc8ade85372c4c55c8527229d04162e5810521da0a6c26b852b165a37dc35186ef0e1a188a14dc105007643b414d852b0c4237dc77081090dde188e5978adf0bbe10f440191788c43117486a8b2c8537181c2c8829a89af18142f08ab6853743b458d4105a1da04142e48b0d0a4e0a1c3034105a1da0a1c30386030a4e17840828ab0850f2c442c78b1a820b43b40828527162104160d88005007610bc87685fd0c0a177c14d916924ba117456f80dd020a040486a8411087245e43e987810ef63de443a91a90c821d4442886ef0e060b841438d1a85372c4c58e85270c45080e2f9820281172c740378b76807700ec045829b1bee1c243868ee101ba17f42e587630f9a417432c84d70e9e1a0433b944c89af1d8c2fe87cd20ba1a9c32c429b811600ec876829b0bfa172c3e690390c42192ca17944d05690a6e37485f10e1254ac1fa851b096646b4180956d1e76143c34683f70536159434d408b807617f40458df70e121f34352408ba1da135c01d8763060243b42fe86ab0f9a022c32c86bd0d31022e04586a90d7e1fa4acc8b2e8d7f289468346bd8a4e436a354ca251921022e2e5808b18e61aa4acc8ce48d57577c01d46a9882a2b7c21c846910ee43f445e8b1a8d4f160c255953d0c32178421d82d71cc11a96a0e83e104ea404a045c52701151a8e3848df68d37590433f46218a4e1de431086988d2f055c34b8f8e8c43106c21e85df0d361884350d66308d11886572862115611a6e586806f16cd1a6665e8aff2b32318a15ac2b515411a065bb827b16ad19ce811902f097a132c80b80451d6d19a687b90f30c2f02a4aad93e489af299c54f959915190ad65349599151d08f611e82b5097a3d4215ad02709ae3ad211ed0152036132c759408baa26163c63e808b1a0d06260d9957880cf146c9a9821a807743b42fe81570cd200ec34b87d11f1d00ee11e84ab096e19a487681570bfa185c2c187d10d323e3c815941d00ce22448a8803b1d8a062477080dd2072172c15a852b170d00ee25b84f109ea4084826803b0fc512863b1905c80cf153425084a30d02019c3394617847a12ac33485fd0d3650746fb86ef0fa2411430c953d0c2e54fa11ec5fd0b4a43b433481570bfa1f3c8228f8f0b2a08f234dc6690bfa1a661f082752b1919a62fe86688d2f3494531814315151a3698d93b1059d036606c95488c97234c87e864a8c8b2a7c13d8a8c840f0d24150864504223fbc1038e0f005e40842788ec4894f1764253467f87c209d480346698fa619a2336c5e1104d03662ec80d91a8519a68d2866d04eb19a413a8c988cf3164462345bd8b7a2dd233bc8dd10fe45e45a4466984ea19a2339c0070ad23ec2336d1a52c4119aea9583e08cd30f4462f46679e22190a331c27b19991966636875b1999195e2c88aa08cab50bc2fe87cd0c8d185e0af86168ca30ee455585df0c06237443f8a9721d22a42325ca8d117a2a7a324ca9f0eb62a32323c5a520890efe537860311a243dc536874f01522a621dcc591153d09961df82650771190e19d83be8c831bac371810e8c7f10f44b14215842a0a4231dce570c0d014e04e80528c7323ccad14635888e30a2318c5950b22339a316c3cb07a2318213dc14904f5188e2c786068c4322f449e887f1ad1186e20a8bfc8c33164468346178afa1dac9cb80dd27a1034e21985b50a7209540e480d302b117b61e88591098110060ed840102750e5e11083968b7f4e949f88a528b7b1d6c5aa4017878e424a005c017001605622dcc0411ac9007600e8131265516ceb158d0880d3579c285403d807a196403444eda1ee10541e894b4852b005c25a41ffac5613b20fec1fd03fe0a522d8c08307a6068a2bac64f0ae916b620f81bc8b5718a499845a38f9659c22cecffb08d115d62ba92b28b374494918892a8b0f1bd402d456f8926452a1c8cc830eb633e21a7c793255a17dc9ef85c4852b0d9427f425d88b6435210ac2571db906ae4c981ab2b7d07ce2f087f11c4906ae3308f6c82fb13bc39f411b82fa07443b5882d21ee168c42a88750dde046a0bec43b0796059c0e8882d1056) (q (ReplayFast.packedGroup 6 0x2d5c00b8b5e8d530c5427346a785ea146a272c52b09ca3922352c949081d0b06160881a8d3737dc5b646978b223012349c0dd02be557a346c4ab0b751a06ae18c5a8cab4af45a446518b2a2db231cc6932a51188e2288785047219041eb92b70e2a54a2310c5950c4116fe2c88d048b7717c4a0345818e9641120c5c18b1301018e29580628abf173477e455187a2428a01dd27300750dd61ba86388a9f161471c42a588960a92136c45504d90b662a682d889f316244bd44e7802204721c4c4e70711047e035811e8467114c11944f787ba1d8a274c64f0a9d0f0e1e18cb2893710ec74444038bd2157a1f1c4272cc50ede2118e20874f037402d4383887210ec5a443478b22340a160d0f3081d0ade2e5841b0981092e1e88415098108fe4a1882909d1081e22484ab0be243dc87981d703aa03740af95670b761bbc3d5858083bf0f2c5f741ab8b222c6a069c439296103260a28c64815b05748cc40a1882e24ca02ec5f50812017406380bd01e205740ef405d8bea102405080f702ba03c402e40a1886205440e2408f80220ca202ed101080602b201dd21f0439004601d82fd0021010eb2c8a92802300ec18b80430d02017401d842b002215dc225847b01920f5c06986968023010c340805d0a9a17f41dc8a771ffe41142d29263096e40ac8fa8891106a0044021903900ba2a9c02186811bee487482680a10e4a3fbc16190528023010c6f985f10d0200ec22891a50f7a023c008820707c503262bb85f124ca0ea41d38580811f01742f880430d0200ec2158793234a1eec3de80c90022312c11f808f035508fe15b8211068d06ae1dc8645215e42ec108823e80871a042fe80430f92017401d85f30b7e51cc3c286932a5218ac32240438bfa1f2401d868100ba0ee453b84510be211e40d5809d0956010c27a824d2c3601ac32a4043813a12ac8038ff50caa0914af480431fc5044e37a8d9880bb00ec17e805c819346942df82150f72044a02ec681070637dc7708f1101ba12ac01d831700ba092c03f95e901ae1264021850f01de13dc2c1863b0a5603245e5424b8d020e0c6fb8ee11e2212ac01d831700ba02542c182c1207214ac5e58ec52026092c7ff42c1862e0a8423783b71d8a34f481c902b0b960b0416480d70a561a147f7836b20a6126c59a86532cb236d21c1c03b062e1a0402e85fd0706172c2d290450c4613e21c1c03b089e0174215855108f617f42d2803b062e1a04360805d0ca250749f542cf8b2a30fa127cec5049e3ffa008c45100210836225820c81c7038c06f8364805302b401482ce811f044c1c1808e80bb00ec17e805c84cf17c413346738b965962320c7850d5915a62c88ca489f354f40f98678871b063c7e742398be651ca04ac4fd09f2197c8e6405d80760c5c346805d0d0208e401d8479012a0e32251c53700cd02560358569023e0254b0d8045049a584c6fb438d807611e4346805d00fe1a042b480dd047212ac2f884b70a9a146c25190231fe618ec802838d25020e1493a800680bb1a0434685690be200ec2fe847908e201740d587c88ad317c4320405d807611c423c868d04721a042fe805d094714ac5e5405da00a1f2425b854d1d6e12ac811805d0946226442286350ce63fcc69386852286001c2b48fa48d1b3b8411c4673895617c427e95831d364ac2320d2651e22146a31acf111dad08e63408635007611e418b8471047256bc06e86c10c8240148178eb704ae172c0c7808520ce2cc211cc5f10d8252e48cc849b283a027411c95bf0f6253f481685670ce62eca31ac5f10d0200ecaeb868d0c691a669ad95d48d1b17c401d83170d8214ac29387b116d630f428e80e513d64994a77463580761a042f895d7062e11e4360865524ca18d42e58b9903e62cda340c30f007519de14b80ac8cab17c428e449b8be246640ba81648523164458c42538936103a126c9030127024c126958481273f941228ff6811f023c049824d04a641b210ac291042a3b9412790a88127024c84e4651813a0edc82690451d8a093ca7e46418f6227ac9204635a05e40141268ff2830b061474e8eb103323ae2311c09d0a56149c3d880831d7218862c88ce28afb05742be4579836645822bbd15727d64e94a0244d78ace45da111d6171e760562045cdf7000900ee0458a970aee0c042bb8223011600ec87685cb0af240e4293862116ca188c30188d111a643cc40e8cc31bee1bbc26b93e5231e111c5a1462381165022310c6e90be20c4cab686208af3088c2e585770116507493b85790a4e330c6fb86ef2812338431a918e8af3088c81c457781162a5c111808b207214ac66f449b884e126a26bcccf29122c2a24dc9432cc2252222fc9e7229a52221dfc42f2251088e2fe82230f99099e0c48170844700ec2fe82130fa504162b2851a811700ec1338223214a160c04585cb0bfa04142d286511dc2507406e83be820b54ac18981048447099c2c1808b0b96088c22f941d077e0374770865488bf088c04585cb0ca1088e133808b0b9617f411185830bfa1694536829b9dc203743a7418d831a12c428d4267811617f413387cd053600ec045821304cd0a6e04591cf04cf0ee4822413ba9122a82082c3e50df6404a045c267060217f4876813b2b2e099c082806f083200ec22f87d11be6448414d808b08d221f445a84d688bf) (ReplayFast.packedGroup 6 0xc843e4839e83fb22f43ad814d06bd019600a806503fa4af45a841fd80ca00541908c870612308418a8bdf279a2bac8928939109e255c0fc893106362e7c36d8003034e0a2421284510f26111439388670dde0cbc1cf85f70c6a11dc23c85210826048c9548ece80cb005495e82a3002a0c6c18493cd062a07f406e82db166626bc5c68abf00ca2e5a16dc33318a907f600a93cd2c220a8c228832106360c5416d839f0bee11e429086ef0f5a0cd45998b8d157e108422282890db644940fe893110a6219c1f786ba866b005416d93cd05460c54199cc1127322ca216dc01506123152151c0150642344a08bc81d022d005600a8cda83fb10843cc4065888a0a2436d81a90842174c8928e7301620a8c49889391052214c433884f03a248b416d9577066a0ccc4ab80650de607f2151c42121fa1e7a00ac7b9002a0a8c1a583eb0f9e0bfc6108c8719161bd48768aeb0ba610e4068841b091a387c82c85db0da6487c07e851d21320fe62bf812687d72164151434b8546456c3dc801517be0a8c03e8c210872321c1578aea85470a8c1a583110ef50d3621d917910ea21dc87b81d7090207521a5c2a306960c143a9434b802a2d441a587b90e82321a1a5c2a306960c143bd434b802a30843dc8c8716a22f7c1598aeb0bb2033c21d965322f217dc094850d0b4e21d490c90f72ab90ace21d82af8ba6594a151c01505462f7c876801516a210ec20d846510ee43f4575827122250a8e00a8b510876106c3dc8c870db64eb42e78c7881970fe4b1a406da76e1d940934015802a0c44876877b08d621dc40e90fd117a045c58b401587a200543dc807d08d621dc87e88bd00da30045158b2880db2c9c2e995ee802b1ee400a8311060a01b205cc2890db60abc1a582a326cd01b6a8b841508d221dc87e88bd017230040368cfd2bf23112036c4152a2e11a443b90fd117a300403680b318a901b620a951708d221dc6078c53051204a4369806c81731054a8b846910ee584405c8eff159e2b6cafa8b268173545c065846b10ee43f445e8cfc802b1eec5a38015069a0bfc77887b919fa1d9c5b840158f721eec5a3841508d221dc87e88bd0172344c5c187b90f760c9415985d9019e06dc5a3841508d221dc87e88bd10ea43dc08681a91ce203fc094850d24323ef43c081d503ae2edc600885d109a1b6c00a806c85672d1c20a846910ea43cc87b88772c2239c41f58d1517022c9cb2a823129164f9402f867b05650fae5a383eb167e141455a43eb882a11a443b90fd117a0fac2828c0087d71054234887521e60faa3ddc7bd05fe545c3de87bb069b10541e7834d051717649c1401585160052065cc110a0a2ca205cc3cf176d00561ad80cb0066005405c47bd8f721dd419241c7827a071a3c8c5d90f2103d62ec80f4869b2afcaa18468855f4f641a682ae8f73322418f8bc70f72336a157d1e3055d1ee61e787b908721eee7788cfe8f730c3462a43f987f24d723dac12324b91ece398873b23511ec613f83e682ff01ec0bf4635a4ca18d428f44ed967e13b45a847af825e47ba3d5d2651d8d0d4e030835301d516ce7f485b28f4703f40ee46bb973e0cc45d2468987ae0cec96086bb28aa1a24356474f8dde1d3a3c8c0f521191e0e07e85f90f051e2607e85f90a221e0e290803b0a3913b60fd8b3287d72cac27685e707d61ea23c0c5e7295d1df642b922c8ef711843a947758bee03fcac047538ea6322205cc7fb017103d606780f51a851da62c48bbe8ecf34047908c4489db10ec57584ed163d1d066108bdf1916105c3a043c382ce0f0a276c4ed262d1d9607c80268ec30fbc4334753ac1e2f1a31cc45722fa4adc31c87be852f0a5c9db41ef83da07bc43340c79cca03f478595b9266e45da05ec2e30bae17bc9658e6501fa2e141fb8d7f0392031c05e812f02ba4f1c39b851e8e9f037491647298dea1ca2056c5f501591d362e9880a8e97499406e8e628e8f44249df47418bce123214fc3e52a4d0826104829e82ef0cec076842f02ed16a62c585df08861dcc2ad85a921591cfe2ef881b103a209487988d3127a4f9480486048ab74e240b5855a89ff25143f58efa833f162c29a872b11a622bc2a488d5102e234445c964b0ed61dc495b84ff02be225c6a29481033d1cf621e85df234d1ce6223964b10e21db43b883f08e57177472a472387a211aa333c0dd05bd10ae21580ed07ae28721cbc75100f1082617a820883ff17f40ff420f887e0e5a104d47d298905de87e881d2ad503b61048793085e3b2c14b8457067606c4aa98211041e058c0bb94c50cce421a03cc4570f2610bc19d81af08260a5caa983d72aea03b468f862b00f245f2219c70315090fce20b841517c90e662a88cfa84ab033421994a304aa07141cc85b7029e1f6c76543f18fbe0fc21adc41503f6212c1f9835a8e3f4854a8d8158872f0f341cb46f182d61bc22adc7730ab50d4e1a988048e2711247344711a7122d72385d2bd19c11c0e2228e688e031d0c27496468df7469410187d28abf10ec2a2418b883217342f0843b0abe180c260818b05391bc604183cd03451bb645f8e488dd70f7c85d46e795a62fc4603843706e51b7e93185ba8abf106436f855f2872206c0c98e108dbf43ac20c855f033250e2365c43b20911b161f390130d7f28f41e992368d7b164463e46ab96ee))) (q (ReplayFast.packedGroup 6 0x7fa165c77315210ab612a82a3062e17f4156802314ce06ac22382cb059f111c29385cb231e1bbc6fb8b10859717d42fe860711a243cc7f586ef0a36498c86c42ad888e16a41a585df11a243cc3d38feb15a22bec3b586ef0b96109416586ad2306574a12ac2a30bfa1f2412a85df055a279c58d42ad91a243cc15642c194ca392452f42ad8cfa2cb2151c44f04762cba14cc5d926d60e6c0e54255889e43b4129d3db064d04ee014813b0e16111c2e692bd09b21bbca04918e845b177ca0a85df0b9a180c46990fd231e069c21385c10f3639c42ba413b805208b402a82532c560474a1988d3103a04eca1988d3103a06dca4482ad066a0c3c6674253888e177c2e6811d0b16463c30186f511a62074a448d0280ab004402a8253182e301c540852b04bd094e02a825315522a84724893f0c65094ea558d1880ab00442e685df04a6117c601805514f9094e22385df0b9a094c3019415231e234c37a881d0c662a72129c4470bbe0954a1782530512177ca178a9d1dc21bd41d34255888e177c2e6805528320b04310422d8052095414c811d045a58ac1518313055b109c2e6943311a643f43cd8751103a348409e88d5102e41ac6678aa1177a40943788ca6854741ac603422d888e1c742e681a7023a109cb159433231e592c2e088d30dee1be43b6822c853304742ee8299067e50548358aa085330474b1584470512108c2e681a72866463cb2585c111a2234c46e86f70ee61b74433881d1ce21ce409681ba84ab00a40d885f9002209546708aab1a0e306422784290546506405a93ff04be108c14486d310421d44293884f19e60ab47708df7095607e435387050e0e238c08786b10cdd095600885df088e095422f8c0484ab177c12a941508be2a7a12ac5df077259041609418845b43f4738879b0c9e15ea10ac5272825044637784d8805300a40888c24809f3e44116804f0f665972104c58518f904461048859022108261048029022210e410a807d01fa17e42908af115d21bbc2e58f92842b10e42fa807d01fa3b842908af115ca1bbc2e58595231d08260148111041210e407e85f90a421bbc10a8c7f20d6321210ac419033108262fa8419036e10e40148111021a11840e785fd01fa1474770941d0a4253c4377820904aa034418c87cf0f06487c287857f06223cb41ef8abb2546085212acbdb17ca09462ef845e80530444024802915be00a41288254852324fc7244255989e38cc469881d2b82311a128c0290222094422e84610bfa083e107841084a350742fa80fd0a423b8437796290b9a0b3c8c78c3306e63122107c5fb08ba03f428e87a31dc24b8a014c11110b200a20bdd4c9041d03de22e9369047211cc3c2817b0c860f6478840f1882e57aa02dc6ef00b500a619480f1005243b45974029865210e408880d1085e118407e85f90a42147434883190f061e2490f92730e360c4428785b705323cb476583bf027a1274257802907ca4de2078c32902220d4c128825500ba0e9406694a3029e03dc078940f024d094612885cb087203f42fc85210dde463c18c829086a7044421c841901fa0d4a194c111009204441cf80fd2ba62b44377843901a621d48798feb165d08262e684390512034c796887510ee2144104881d245a32c4051803306510e7e20d8439021a03f41cf8c1906a70d4c0ccc5cd0bbe463c9ca8feb0332571a1cfc5cd0872073c14480d31e5a21d443b8851103a32c401980b104120ca41a9c6ef2ba50ca616e82e103d60d4a104c1a7025a219a088c111184a0444542811108c206c42fe85cb0836082422e804d08221f4c62c91a90a561bbc38a90ff0db62f54008842f09ce0d842ee91a10c0a10dc46988dd186243f443f80ed20f611ac3a883c129f50826088841b0b96316c2ef843d14b631641048adf2c6e118451281e92c55082621e841b0b96177c52d880b04122f52088c329151a0ca421c811109ce0ecc2ee8aef22f20f8c63e4111865204441cf43b79dc21d3c6fb411188c2490c2ff887d116a21dc87e8be31c92172c08881ed0e563244639811d0f26129a1cfc32908c2490c2ff8877066720745f194ad15dd0ca6199832900223ce427385dd0872272a194c46106660ca438e804d1556044453f4335980e52b458e433386660cd421c839f09cd0cd621c83350bfa008c1cfc5dd0b96106c2c591a686bf0134194433588c207a6a05840902ca0ca47de873103d10cce23085fd06660cd41af8011165e01341cec7d303fd0d7e2308329009a2cba19ac4390bfa106c234887d116a0cd4011834b8b961caa19ac5df083611a443a90f30f521bbc6fb828713950cce199833509ce00442ee84190b9a10e4b1591a6866b10642e685fd087211a4411887d116a0cd4011961528650cd6230941d0dce11742fa85fd009a10443e986970b010cce20c85cd0872177c02a832f234e1a5c104c20909cd0cbe2e682db887a202a151c289076d082621e85cb144a161420d85dd08d2096401a887521e6193c77187a90eda136a088c43901a621d443b887d1ef200d4879884d116a04420f6c5951cd507a62ec85f502ca144424a851c8223193c20d85cb0bbe1ea44b8944d0c0a279c37c86f70e8616543ae891512320e0447c88a903da07ac0f48dab0a624fcc08882ac81731e4c0d8839d0412104a032c41d088a02e200ac01500ca) (q (ReplayFast.packedGroup 6 0x206c2928623166e21445b6869b16ba088477086ef0ccd0a1e9e68ab680572e1c2e5802b04ef54f4109c113171100ae9e68ab72a7a3924498893b10a21fbc45a94890c0e14945b38ee11bee0374377922d05be10fc10f864116b1008e0088b41170e29b4a9e84e480330064011802b0b9658ac899402b99aa0066011802b01ee0a3c2fe80190f9a17842e58277050e084a13bc5fd0536191a109d6410d2e18647708df70512037402d40198be211142f0879304260fd4384924501ba006428d856b050e075c97285d90836178441490f7103a43f443a88d101a641ec568827718090a3e07b80230056111414785f10bc2172c15186032a263b846fb80dd0dde075c417894927ca3382151c8d121ee43cc30b8ce0851f0fd435180dd0b96544ca1f4023805603dc009802283e717c42ec81f323f9008e0118b7c850f0c6427340238b962d8c21c85fd2a7a008c3e68b890c8e0da48c741f388621e42047c6db084a1ca202fc52b03e500ae04780490056017c66a818b1645017e07b802b011e012402f8287165a106422285e10d42340a143c4450bc204348a08583050e10648cd84690a4a21d487b81d70c1203740af955f07c62864159834c850f178414384451dc237dc06e86ef03ae039e41690f710aa21d4b37405f99be50242fe87d301ee11142f08b090b9a0a74a1f860300be037407388d3021a3b84147852520710a3e87e8a07224a10d2015c01316fa004c07b808f00922d8c5c3802b156e173421c8f2d04b2150c5ba402b8bfa1f4c21c810d0bfa45e4822887510fa214445a86070a4a17c493185a51bee147481586ef01ba048409182df245a0b847958ec523ea0a3c015945911210a462f893ec84ab17cc77084ab0b8a5784251408f811e0472128c58f0b963924292860081ef03dc61241e98dae1c020b9c6d3025103de009817301ed06168f08177a29250fa0b9c67902e64f3456f85cd1692178421496590c0630c40f488d282e705cc5a485e102ee30c419d83d7030a23440264185889644ac34041778b9619e4b2c4173885205cc5a48a8518b22b7c2f0852b003e172c3028bd511a2234c27390f7103a43f47118d21222630c409e875106f905ce5a48a8518b21784295801f0b9618145ea88d111a6139caa490f7115e1c4c623813d1c46316c2a58397186105560d78793054a08e42cb914a820b0374152862b1cfe1dfc2b89405243e1b3c37f40f7802630ec33c9141169101364f38c468053172491c40238bee084c384924503fe041482240138052004c01192bd1875008e0098c2501ee0134009802280e72b8456e8073158d008e0118155030a05cc8768a8509ce0614214817711a6316c56f85a9186207a619d83d7273d05ce0b98a84830b162c627417382aa05cc0bb88d3103a0a4456f41778c0e14ac56e8e33189905ce12881e8804710a42fe82a30046162c05581730b961cac46988d5103a43f440b8adf20d605dc92c8d2128ce444c057813d0da61d44a6b825482e72a142fe80230b1617740c2906b02e50a8e00882990cf22a14151852b18b10a8e30388d3103a0614148d41917a9061656e84e5158d01360c295c3009909565418c2b0de22e52026c185002600a40268c1a830b061495e80f683d307a46274185802603dc0c28c270bbe02ac56a845f1839094616781c0830b17f40aa802304a20c5c2c585dd15be0614542425183820b3c0f4c78b000e316c3b98c3082ab10a414c80110cf22b7c0aa8c5b0bbe061622f8173a82a2f3a0aaca8304a22a1a07bc013005230ea076c6f505a9004e00992bd01ed004e076801321da139c2ee813b95de117c63e40ed80262a3400980ed17c61af42728c8c81db03b401480132b8631b2076c01301da2a3409d8155192104ee87684e719221c742c5813b15dd05560288c8c81ef004c0148c6c81db004c0768a8d19221af42ef85cb0c060ccc46940ed8052004c63680ab8bf210b446582632bad004e0558859002502e624489e6802702ac0f480b9002610a407b845d0559004e273858b24ba040422e830f0bf652e493e80110542013421485fd0382004c1eb80ed085605cc31c86890b3e39348f78e852b7e3ae47f18f032031004e93e925d0bfa4074b0e80130b3e061423c81fe81ef139c54f906b14cd02e605581e901720ca4026829114fd02e60d880ab0bf607a4026925d24fa04040aa845d065252e421485fd0b9603dc011901d0172162c39587b7207e09520aac4290f260cec1eb82a502aa12a417a94c7099a189c3af40f7809a03dc19a82a30a5652ac12f8c0485470d1c1514335809a06ac12a432988ba10a4156c7932be10a461488a6685470a8c40d881d10a2234c0f686070a56305465b8cef087e0eda148c423153e2a9c14895b685475064a448c0484ab2b442728b2c847713945c7422d94ca117c54e41e981560d7c008804d0bfa0e7209dc4470b9a42b48c7876d0ee21bdc11640ab805204ec05592bd00922c22055c13b005202ac0f48b08833f111c2c585cb231e1bdcb25876d0ea21d5c9da813d033d07a62fe87cd03fe00440f440ab889e0a8c12a82ad047602aa167c44f07ae58fca0b40ab8652299c0d58447059e02ac2e5807f231e1bbcae980dd0c750ca608e83170b16111c2d48ad115f60a242e5872b231e592c46886ef0ed62144ae995730d590ab621482ad0532) (ReplayFast.packedGroup 6 0xa3e1438037851e176406784210b96162c2ee860311a643f401b879c851f0c842e5858b0bba180c46e887f1e622c244b18439051d0df6088939486e7362c5ba4369956e362c5844035806a04a21b0c73709b10d7e20a848c806343dc879803101521d2c9f2435b81ee56646244353817e1d9201ac6d3006907f620f81fc869b178c2ad43478ba256ea19fd62b0b650cd6b208a46853310b414c429181f20a42199c0f71841010e1a4804280330d2400c4297818a19da05fc0bf052d0b362f382cc80cf17dc033401d83660072196d34f0a3d0b0620f82c086532dd417ac5e1003d0b5e00f8c7a85ab14ac68142d38bc22c6ca0c941510362074683829b047e0472167c15515190b062e4814d04590ab65568a6b13422d5a116c5e1045a180a0ddc5df03750a9e1e7835a854b00ac45e428d8d921bf4434890884632f841468be4837710f4260412ba1ee21d48e940b791a243dc11888d3103a173421181bb2b9202dc09590f70352003622481ef00190a8e1828bca853b0554646420798c6319c1038c6e853743dc87983ad04610a3e1868ade850f558400942779db22a3ca358be484bb4e24877861a84a3094459740218a56008212accd70b0a1dba128c77315f503c6069946101e108de37782dc83ff08ec0ea41f38bc2180c46e887f27650036118800d015107a68aa94ec82ab0d2402181e904ba0d2402181e90bfa512c0aa834905fa010a0f4c1550692010c1808250814b06a430188d121ee234c224918f215a02a41188e710d8e19ec3b685550a462da4052850082ab07cc11b81e903fe0d24021953d2c561a5c2f0843b082e15142b4820302a908de12a940903d30a1c8a0825503fe0d2402181e904ba33820f4c2870bc2172c30188d321fa234487b9659035209541a4804308921c4c8c790ad046202a43b5867b02be058406e82771f3a55f40f8823717ce27c464a84251f7207a42e04277a1fa20741a48b0917f209dc92c82a728cd08de22982370c850a1e0ff8349008609740f98b8904aa07cc5128b62834b55a40d242778cf643f4889874321fa109ca3391131ce2219c32786c707e1097e3868df684ab07fc1a4830b008508ee87c93b283ff07fcb20825503fe17f432341ff84aa08ec1a4804304a607fa12ac23b0692010c3ba8dac84a703fc770423b8692010c12891590692010c11d82532c5508ee2fe8349008608ec18187d284770d240218251255a1c642fb85fd08b60cb421484790476192c2cf85210a36375c173869506c108ee2fe85a5013a1b048038eb92076095c53a823b14ed094e325964084a317f4128859f2c5636b482242518692010c2fe864b0b4a59043e49044833310f40cc422d9b02234a109d0e321a6155c7eb41bb884617340dd41f58d5e1ad408741f38692456c021410583e20712021c019020a03dc0098042833f1e4c2fb85c480f32dcc7248b3a8087010c21480790b961cac46990fd03ea07cc225833b07ae4e7c55b899716ea2e240cf95dd2c6e2d020fad5c300f301e42c58b750b92084c5c341f383e62ddc2d48b5883e7153c46890f30e222e2203cc4290b961cac46988af21fa07cc0fa833b07ae4e7c5a08ab72a9201e409e87510a962dd20fac54d0bfa167c2c5818103ea08b45ac816b1f4d08b68358ab683eb172c39588d321fa07cc8768b4083e739245c34105803203dc00985cb0e56237443f917916c6010e2e58702804719a446840198086008c00c83210239010e00c86a9002600640118b7d0bc2010c082845f17fd0416a9285e1020a117c67b41058b9a178437686028087178408e93cd16422b34724893b116a279c58a402ba1fa08fa011c019004600ac19080f7088a010c0aa85cb008617c49e6810501ba3ef4770851d0dde487c258803b1b321c6c36785cb0bfa596400285a50f921ae486f90d91cf243741528725197105562f0861903e65902082c4450bc2075ca1f882f0b9a17244a48b1d27ce2c62021c4450bc2010cb208ee11bee037437781d7105a215491683150d2d010e9e685cb0bc250fc301829d01ba234c0af8ee121fa138418a85e12cb2010c22f946717d21b6c651404395ea2b2c65b825115e500ae00c80f70026010c015405b8be2146c8ae84b100ab056c2884043802203dc22285e12b8617c484780550b9607d414e943f0c06057c06e88d111a63b8428e8669103a00145508043291218ac53485d90ae10156ae1805b0b9629c2015c5cb005601542f88011088a17840aa81f5287e180c14e80dd11a2234c0af8ee121fa001416081af0bb2452c08281890926010c259940682ab055453841f58bc2195ca1781f385ae3b820aac4450bc21b4402f882f0c421a942df405b802217841dc96410c321a5c0728df70512016a015c011088a172c0158155064d00ae00885cb08a2094c22285e100565904538829d0c06057c46984e121fa07cc724822c82ab114400882530be61e4c2fe81af0bb248d40aa85c503ee14dc25981f52c820a74a1f815f01ba508493a93fc80570044770802b01ba0b4c2c1943e83eb12cc6fb808d0e2a1c3c10d86b503e907ceb2c8a7a80571e4c2da85c304a9008e00c80f70026008c0158321004500ae00880f70026570c2e5953d14da2d045c484250bbe36642e094150dde1b4c55b808b03e5008e0118b870056172c13b828716822dd4a44825f0622))))) (q (q (q (ReplayFast.packedGroup 6 0xae00c801304f609da00cc01900a1008e0b985c080330064011802b0b96112473480f704f61084621823f103a43f49c8879d02e62b5a015c05f0047010c0eb80230bc2117c63e85cb0e26509c0a1881d2a6e08fc1c8402383ae006402180df0b961c4c2f0802b074e2b9c0118ae88057172c22293cd025258dc369802b248617043ce8591291a3192015c5cb0e26108413d83ab0f3a00ac66340df83ae0064021828d0b96037c576811315cd037e2e58713279a037c20d8c6b02263192146c27b0842172c3898b1b01bf172c9e681290da61e7487e948d047e037a0ebc1d70bc2117c13bc0351a0d075e2228019008600d40eb8af1040709ec58e41d7a79a04a436981d70b9600d470f8c6e83af172c01a827b0756333a0e5c035165d062e20a85ec8227164408940df8bfa334c663894f0b92044a039c27b16ed006600c805180862dd413d8b54809f00d46704019806a013c06f801900e601441698bce80a30144273407384f603da02dc03506b62b8200cc0df009e172c2f084451c4a29c4414882f103a252400c805b03ae072a02dc035163a506460380110a2d006640e84450bc2161400c811d014a1614273803504ee3c8a027c04f01be062c02d8c4701ee1c7403982a50239008e4f385f10045016e02780df031611242ec81af0bc2389441789490f521bbc0eb811d0be2022caff805a83af15342e5962b14e1072e052811c831700d40c580f704f631220c5c0351c4a43dc4688d070bc200d430c8d6681bf037c224839d154611242e583b90309037e01a8aa1008609ec54740a5881e5902028c0f715be0b04623404f809e2e1c06f80a5009e01445a440df809e00d45c440a594da013e0eb804f18b101ce22485e1035217242c28535215a50fc8c78b690ee2037c146404f8406075c0c580a509ce047429585e1006a172c30288d3103a0a6c03985e101ee11242e5804f058a10b42ec852b0c0a23448c886ef0cda03742f8868d27fa00140c481ca858b03dc13d8c348537509c07b40a5831614ac10181d701ee17842e584212cca181436c88d105360292101c05f03af172c0c5820303ad096e0da810a840729c4712882f1292187487b88d1088a1784310858b13ce103c67b41d7831600d40eb82030b923412101ca71006a16fa0ebc95f03172a140c582030b962a9c2f084452776252441781d70226160c06e8aa3058a50ba101c18b0b961c4a0c5c0351555017e01a8c5a809f105452d403582aa013c01a958f002500d60278b550bc2062c01a805f006e013c20d855f190654ac62f405f809e2d540c5825b006a013c02f85e108760e9408e84e70406490c13a8a0f228d0e9621d839d8b9639a212dc04f04b500d601a805f0761062e02f804f18d900d6027804300262d5402780f7073a0e94021818b0872013c01a8aee874b013c009815504b72d540aa839d009e03dc12d8a8c873b013c02f815518d90b062c282c08697172c1e8839c859f09ec53e429d81ea3e42107c0d504c504ee13d8a94809f04ec13d829d0bf60b3c1e8820f21da01640278c47180a02cc681420f82760a74107958f04f60b3c3c98c47153e45e443e88b503da129c672420f853a09ec2e5813b041e047439588dd10fe1c8c167429d84f604ec02f85fd06960b3c14e83a5087610dc1c186fb16b90e962e5817307550a7609d827b06960b3c1e8834900be17f414e86fb07c2404ca9187d2853b0a74623953d04b60ee21a5c27b0842172c09d82cf07a20d2c3ba83d1023a0e76a69872a8697172c1c1942908ce1b4c43e88b50e5604a408e429d80be17f423e829c841f017c2fe804f073904ee02f85fd02760e9410783a50eea0d2c13d85cb070608ac58d43a582760d2c1e8827b0b9600441b4cc05163635e454f413b86960da409d8b23031621645be413b87a2172c2ee80370b163cc4395813b165a237456f848f10fe2b44a5482fb15850da61a583d10b96017c08e85dd0b163cc41b4872b0276299c93e88d515be006c0af8817165a16c41838ac2869709ec167c05f1999083e22e820e853b0f8433f85a520261a8c3e9405f80be1dd41d283b302aa0d2c167829d17c60bd45aa429d8696570c14e434b86960ece8ad805e86970e941a583b304f62dd417a8c048697017cae18aa7069604745c385e1255a53fc3b584f3196d0d2e1a595c3170e05a42c5805f11aa205c18185b117950e9617e805f8086017c9e683a500262bbc1d6cb5518fa178422f43a5874a017c9e683a784f62c6a1d2c05f257a509c40e88d3103643dcacc84210b9617f41d3833f0cf20e945ba43a7828608b45ba405fab86017c00983a7015609ec1d684e7163609eca138825127a340c29591250d2e24321d6c05f002609ec0558f3116350e9e02f83298766004a02fc32901ee010cae185cb151a2d5402f8c8c86530ca4008811d2b8613e41d383ad16ea257c62343a78022047479883a721da29721d3c5cb08650ca6ae183ad076609ec19483a6876709ec54f43ad84f6340a1d3cb4112be2f521d2c5e1088a180c0eb81d50b061a4cb2041cb8926072a1cfc2511645073691d938103990e6e40e85ac85970b2c55542ab903e205c155439781fe1e32064c0c9051f050c0a48b0082770f4421c82b6806f00dc147813b279a162c2ee85cb0c06234487b815518da0554a968b54827700dc2ee81550275) (q (ReplayFast.packedGroup 6 0x38cc0f68c851bee31d200fc011001a007c2ef8021005619140148035001a004c5eb941528320854ab0858b1036081c5a5402b80a20042014c06f065e008e1438b38803f006c01a800d00262a3c5788c6f00de456c5ab4011803e177c0068021002216445458c7b04822f6c10484e680230084006801b0046015401a81570bfa0ab45a78b391c8e00442cf40238036055c01085cd003e177c30188d1001a1c4c2738023282a2f6c5ee8e470bfa1b7a011c00d00260b4405b8a788043006c0068aee803f00d4648800d804200341868012801b007ca13881d001a008400980230052094c11f895d0ca100a6009803504a618c2011d4270b16566420f85cd006a17f428b8cf71c0e1cfc4a792bd16dd007e00f800c8043003400f80210046139c08e80130bfa0ee419a8697283217c42558ee11036501c084953c80471534b154021806a186200fc01b0355003600685cd0046177c00f400d804200a4011800d006a004c00d802b0b522c8c4ae8ab680572abc4ae802b15ed008e00680210026008c2e69427103a234c30185db00b201ca015c25107250036010810d008600ac2f081a900260b442e6841f045a180c0a5813f11a2234c006839a8057010c014801b009a2c8c2e5802a809b397457d40438052006c02185cd083e050c1164043806a19cc57e400da1ee0032014c02100520c2400940298052177c2e580df0c0500ae22481848053008c20f85cd0042004c01a8f31028608b40398309121e0e6402640238036072a010c0230bbe008400d80230fd22c6a011c0290036004c01a82b500463cc408e8021284e178440e88d30c0e149c35595950ef100a62e580290bbe180c469881d284e006c58d87e90053008c0098f31023a00842f0960500e5008e00d8035040500862e6801f8c06234c40e94268037007c00d8155002600842c585910b2a31dc1298c708043007c9e68155003643b492185cb00421cf48768021003e006c0aa807d006a2d5c1f9802918fd008600f93cd0036055401a8c6f18ca164414592430045007e02a801b02aa2d54009801f0042172c389813a803f006c0aa8035003e43b4015823100c6323c51285df0b220b5a00fc01b02aa010c03c805b02aa006c02180790bbe2d4c00f90ed1671016e2ef85cb0036055438984e7023a03dc0b98c7b00b6279a0b9c5df0b9614ac302805b80b6234207bcc6b05ea2f5a03cc03516ae323c17a90ed17c9010e2e5801b02aa00d45478a6b151611243898591231e05dc08e402b82aa006c8768a6b151629e42e4859103e5008600d81550055006e00980430036004c186801b002604ec0108079087a177c1e8858b056d01e601a80f7171101ce01a80728087558400dc021082a0f44009801b0086177c9ca86ef077a008402185df07a210549ca86ef003611840aa8035002617f43e7807908b203ec0ee96351f22404c09783fb00160be40c140798086177c010863f10fa22d44f380f706962dba021c02107a200d413d8d0521da172c2478c06803703dc010841507a2004c00d85df0c7e4e5443b887d0dde43f445a89e70086004403c85f52ab1010e00d85df004218fc43e88b513ce10f4230811d26160b54021401b804200d400d801102e609ec5504173806a05cc2df806307d105ce1e8827b02e5006e01083d1006a145c01a8d1900362aaa0b9c0351a0a006c55040f7802603dc1868021002603dc6c5813b8032047207bc5e100420f4420a943910ea43cc21d914701ba126c0af846102aa00d400985fd0fa203dc9ca93bf0dde1dac362901328ae0f8207bc0210bc20f4420a943910fa22d44f382768043198c009830b004100660d78018809f059c72f40218042004c33182fd04f6013c2ef8c05003e340a052c0831d91022e1e98fda80b717c42ec868d0b76001425981890add013e331804f279a0ee2027c663279a0084009827b08422a742e086db05fa0b3a010c021009e0c2c0094021809e4f3413d805b004204d42738299006a3414603826b003d008613d85dd0b1643b42e580351a0a0084603405ba79a00d455040198e1a006202ad15b002501461808012809b00d4667825518dd00ae01a8c90803317c47de810700a9004e0288019002600ac02d85df0116509c40e88d30099022e045802b803202ac02880130b960b1420a83d1005619e40dd408b95be01460458019015600ac028810d088e177c00980f70b1604740d59427103643cc05240f78116006405585cb0056177c009860311a62074a1383a681170144086808b0056177c00c80130b9603dc4f386030e56139ca0483d106d103de46988dd103a21fca13863f04f62c02045c02b0bbe03dc028810d088e0064009808b0b96180c395811d02261bbc7f5894b10fe18fca0441138bf206c497f84b300a9022e01a8051021a00ac00c80130116160c2c5811d0226129c6fb8ee11aa212ac3cb871b0d1e04042be41138bbe544c1af8620811700ac2ef80f706ed015628d85d90116062425885c5092614dc02a40f78056006400980df91ba21fc31f866280bf211497a40518032014495e832880a300ac22385df0032004c028805f09b21bbc7f589431292252c40e88b510fe509c4f3863f1601017e028802b088e177c00c80130b9604ec02f822b0355017e09d85cb0495014601584470bbe0064009807d00872a7c2e4818b152d) (ReplayFast.packedGroup 6 0xcb20cbc8e91ae6143a082c205035600341d64095812a0c6418881050c2609ba082c319062a48343e94095812a483400a4095885e02fc18c831105fe0c5490687d305ae02540688127075e03e40828ec5208a404c0e581971f1d072e09e836f06d608140d581cb17260eb204ac315241a0c6418880d10bee0b5c3e9812720260f944aa851901290ebe932964d09f90eb620d954685a70b4c0c1844504bd0526646814916310eae21e874681f714e40ac40c790b2016495e871d0f9603ec06343a78db6109421b83cb27590e963e580fb81f6184a155c8590e3a168a12bc535069907f622496568333050c1558d20829b178c27f93be811704e400f81fd074a06640a682fd010e008c12b808a874b04e40214257806e07ec011422d835602ac1034203806a02ac05b41fd874e007a0ccc30903290536184814d032b11e4031414d86160bf41d2923b1f8a4e047ee83a7065211dcb138195033207f41168177191a02d41d5814d02e507f69c281991fba4e047e281f90db6080c129821b03fa1d6c750814d04ae3e6a1d5cf0f1e1a095c749419983321b6c1044195874e0ca417e83a527ae4e047ee8194874f0c2400943a5861200a209cc3030272007a1abc5eb23ce00ec29040698baa01a4a4a413986060c3c5ea81392ce108362b78077048d04e618d830302722a120fac6370a2a083209cc7c508e20e9418d830f06060e9c09c947f0e5e091c942807704b504e618d85d5241a17ac23b87c508f211c4187831d060604e420687950f2e23cc0fa83ab048e138c285915324d245741bd821706ae30921d5c8f32a66487c6b1850b23ae0a1209cc5d51d0217ac2e283ab2a6649cc288853d0b2e04e420943aba41a1754123928500ee138c28591530b5647a40f043a7a41a17ac2ea84250db6001461f8c470a52173c87f86ef048e4a1403b825b0b8a1584b22912f2c2d096e0d8825a874b0c741818c58873b1114072877d29750e6e6e08d29031e36420cac47903290e66160801706650ab639682ad0b260a621cbc4ab09f61cd46fb4195a0163af40ca8f888727167c19f837784e20eba037c7cd00dd0b5e00883d10046021c00982d7063e00441e8802305ae021c0098311006e05541e88023072604f41bb8305003d0dde21c96530ba60ddc05b439382aa0c4401b86db1d1a012405b438b8f9e3b1472c8fee86ef10c4846417b853206ec145822102f50da605b948900350d2e11890e9047d09be360834b209900061c58743123e1ddc0008929108a09ba19ec5e502d20cf2006c00d2a2d0d7e006959a86b7003435d4271801a09c21a5c00d1c310cbe0068ca886530034b0642f9801a542a17ac00d0791021e006808685af0034a9742d5801a573a169c00d29d50b3e00694d8859b00347ae42c5801a33d2160c00d185d0ade0068af8856b003462e42ad801a3272154c00d192d0a960068cb4853700345b84299801a3282146c00d19910a2e0068c44850f0034680427b801a2de213bc00d163d09ae0068cd084c700346854261801a2ad212fc00d16c109560068cc084a700345ef4251801a31e2125c00d18d109060068c8a847f00345f64231801a2fd2116c00d181d086e0068c00842b00345cb4209801a2e32103c00d166508160068ba88407003456741f3801a2c120f6c00d165507960068b0e83bb003457541d7801a2c5a0e5c00d179106ee0068bb68357003455f4199801a2f120c5c00d175d06160068ada8307003461c4177801a2c9a0b9c00d19f905560068d128297003466e413f801a304a08dc3cb02ce10ec072811a82771f048d240fb8bd2399407e84d70c21031e2f780c701f504d610d87ca821f16647a940fb8c2221643e540f7a65e16842eb8d5104c64d640f18f3300f6308c0e440df84c2590c1fb88cb02c902e63ca8797021d02de0068b28805f3f6c7589005001a0374342802f1b7e13148fc91df1a624a0c4488893022a10fc41a88a91e2e141c8058653237a081414482a906624dcc390852c806300c443a40658352019203ccc91184a12346464015801a0052039c0d1292901be00682710941018e006962c80b700342764059801a33b202ac5cf2ca501462e78b90809b1d8c7474043801a2f1a01bc00d182100d60068b828057179407290fa805300340438aa4804700346444021801a131a00fc00d18a9006e0068cfe80270034552401199b600360aa80130022006c1cb800d0022006c01b8c828037004400f92bd0042006c2ef84270172007c008800d09b21bbc0cc8c648037007c0108011001a004c01a8c8f0046257400d8f3f1909008e006803500220084009801f0bfa1f3c01a8c6f01f607942fc851d0046321448782530ace0c1431686310dd5008e01a906b18fd007e010800d0759006e0068013006a43f472482fd17c9004600980112ac2191400d80290bbe00ac10a801f08c2008c09a8011001a004c021825f1699010e3228029003600aca0c881d003e1184011823f026900ae00d80290bbe117c015800d17b5008e00d80290bbe19142e6802b00220034389858b282a008a00dc02900560044009871d001a006c1688969159201341668042809b003400d804d15d2298400880130a4e1c346fb8ae4809b003400d80110b96004c014871300875584556402980560044006801b002600d45478af117ca506440e88d30e1a))) (q (ReplayFast.packedGroup 6 0x175451a40c981920a3c57140b1991a050c0a4404d848e0132000c6830001017654b83cb1521014e2c99294809b014c055805d0162129c3c78271009902c602980ab00ba176405885a5066a03348308020819b1f3413890e080a7507402940c5862e00da029c0f3018a02c402e805322b603f419480cd03ae0a640b994ab04360c3c23c8577078a06ea07ed599002e0ada066c3990515014e0799561019a014c0c282c105160cc41e3835c819b0c5c0624053818a113c2fa919900a60314ae180f3016201742fa81cf02ea040407e851b0a3a0bdc0b2804b007e142c2e3839705aa0c7406687350b0608f40f28199031503f608081790162043406280f300ba03f4ae182d52ac2073c0d884ab22ae15b42b38dfb2422171c066c1570199040602980c52b860b54ab080f3016201740e785110a1e171c08084ab0221040602e80530a1e48ac28885c702ea03140ab80f3016217d428e8165008a0c74082875b0ec60402088c157021a455c1c48567019b0c740828111041208b41ad80cc82230d7c04182ad1d3d04160eb821b0532217c0dd41019e4e47ec91e40538162043406280fd0bea06c408285372422140c284811100a61cc47de405389560174062844f016217d4080919902ae04340ae831d27ae014a088c7310a3503f62fa879501fa0416372818d02b503f62db844f0bea1444285804b24524402062c05d22b6507406281dd06660ad412584390796412412840c5a83a456c05b8011059e380a056c0d7018a02b40ae8157080103e60a2825081e7017401140b180ba0054009405d80522164014800d00524af416b80b1005203f49b492bd00220be402e801f01e65584082818481e705dc8248172816300a402e92bd002203f49b482f9069203e409a814b024e106c95e801f01e621d443b90f310ce207487e87a501620adc088934a816307ac690925928ce444c09681410c9e1d14058823f06721b5c23f40b183d64d2c37b8381044e23d405892b282970a2401b413585f207b415283cb20920a1a093c029257a004407e936905f24af400880fd26d203cc43a8851046e136207cc41b034e16bc0f682b707960df2079c0d3069503ae2e880d1883202fa066c41f034e0a2405a8867103606fa05fceeb0bfd007e95e801f002a02fc02481f2817f007c95e800d046210948ad8183224a24c442c8b8502963f9c154401f803e10e405f82af001a00da05fc0b70137012400a401fa2b6007a04ac3d91eb501ce3f795c080af1bd49f3953f206212044a1403b87aa337a017cfc91dbe064485b400f89de1b02006c095001a03442ea9352801b0c4404a800d0632003c36084ef09a5003e04a84d3062a0bfc1888319001a00ec007809500ae026c1f3967100e600bc3e586e324ca0d0c0f3402f848e479c7888cd907ce3b1c51e8ff1005e400a04dc3e702461a648f384eb256a01c41dd809b0ace285a02bc09500ae01ca05dc4b3095e168202bc00d012a02ec30685eb001e0e1418c8311062a0a8416482bb0586134c9a986e30f9603ac0bd805702c6079c0938d291b6e376c003924d0cea19346da8dba817759c404ac0bf001e005419d803b06320c4417f83150fa60b5c04a95971be6404c07980bb07420ea44ca82b90822049cb26838a81770c5418c83110fa602fc00a800d021a09bc1b58fff049e12dc108904d207249bc05d40bf801a0c6418882ff062a043409186990fa609bc81c8fff096e13ac05dc2cd20550256a51842f019a07140a78353012901b605f8bac80cf0f541e68c98801f43b401d80bb01e60c4401d831501a2003418c85eb2ce2454ca4a85d505760b1c37180eb001e126424284e300da593c033851b119e0d12007c12701f252548a986652ce20f942ea85eb000a11b40079251073617140cb851b0b4214dc09a41978ac25912075c12309e201148dc809a81770c4417f836301a2003418a80bb01d505ee277935081d703ac1e6831105fe0d8c876803b001a160c18c831502f60a7c0c2417b85a60f340bd825f051a109c81a417b879a1064231887510ee2144430881d2b820a6c145817302ce08846d895ab02f503ae18882ff06c643b4068803b001a0c5405d82f505a60aa415b9049053102eeb389153292a0f941618993049a13c49a8403b801a03ac01d80ba81d703f42fc80d10a3a1484093807109d64cda05fc3d507962e9a05dc31506222e141f2885906320bd4ac64095817e049a01dc85906320c541d2400da41a0254091812500fe0c6418882ff062a0a84086800d039e2e143da8e6505ea532c3e7815f00763cac7ff8f5908d60184051887901d6205c402819d0ffa02ea01dd4cb03060814ad282a8801b0c5404a81250246005405f82ff01e600ec0c1818507aa0034082d049051503ce18a831105fe06ac0828145037500ee18a80950076097c2228315024a048c00a80bf03e603cc135833d051903ce18a81250246005405f81f3084e01fc1888fbd1dc24d6c146819713d6095404984de80770c5404a81250246005405f842f06320c4417f83d5001a52a443a90f3039607c4038926504c212ac7de819713d6026c12680450a1e46fc15d80f30075098613b9049058907c628e851f0bee17c4377827b27ca098a05fc42f017e4e0c0e281f100e245da0e5c2ff001a0f5487694a910ea43dc68b826120920a6a0cbc1971f7a) (q (ReplayFast.packedGroup 6 0x9626a802482f31a7c01241778a5200920bac4d1004905ce267802482df132c012416d899200920b2c4c50049058e261802482c312fc012415d897a00920a5c4bb0049052625c8024828f13740124001848a000201ec4c30079007e155801e807b092401e414384b60782071c06502a900be071802e82830c94006832a8237164c012405399be106c1e58167088243a42af911d10ea21dc43c85a71a1a43dc87e881703a2580408d8b2d0da603740b38d0302523b8455380530049046e8248d02810b02140124117836e080a089c5610969038e071819b071904260678cd48203340c0a28b2c81fb00ec5e540f9828a3332071cef503263aa206fc66523ad036613880fc8047021c01140d59a0e1d6c64840cf8b123332036c2cb1545019e033806c8113022401240c789f608f401240bf8bd2112c21688cb271a17640d780cd0312590c07d856f07ae58fa054c5eb0e324ab41238521020e514202cc0050151015e1ec8378804b038c6798057198610f402c802501aa2c42012c00500b200945b680a9a65e17ac2eb81af019e037c07b4025804a33bc0718cf300ae330c02c8d492c6e21d49d98bfa804b01640718cf300ae330c0548b6d1a9221d406c802517f502a602b8cc301c633cc002843d00b2456c61f86f521da2fec20b94b1051221d487a80cf08aa327a02bc059017e33bc02b939b1621015e05f8cef00ae0c5c5fd405780ae02d421385d3017e33bc0718cf300b217ac2438b6d037a206c87b80a929c60374ad38c3e817f038c679800500ae043402c80c716da06c42f7965f0baa4ee405f893121e6456c61f91190ac6047205fc0c716da015c0558b1129562fec17e8059018e2db40718cf301562c442f793b928ce1b4c07c91130ea21754b2f81b1000a30fc2b18ceb017e44648128943022e31ca07cc5d52cbe02ac10b87af0a25031e0718cf300ae187461f82fd17f6109436d80c727ee1e72063c05901c6396c67940579536015c1848c3e80af2a6c07c80c716da038c6798a1f00ae4f3458840f9864233ba071c0e300b21754969805927a633bc661841b00b22db421d846910ee280c58890ed17f64fdcb2940e380b21754002845d2b1e30fc0678b1125a6154c66140d588321672067c40301ed028e0b583cb0ed100ce1af80f903b9002615985d30bca10ec0d4841b2afe11a41d68e1f04b221d443b86d521ee07bc40e81d524b205bc0b680a30066002421a83650a8e57941498501109221ac3a483510fbd02fe3c580072a7633ca02bc5d3011e015a05ec5d7258e07246fd806b03c502b60568659087601e420a827107a2033c51780bd0eaa1d641c880bf188e440c68385e70abe258c9ca83ab093621d443b867b02c243dc426885d0eee02a449089270906038c18083070d8e051c60282a70209033e3ad8078817f2e7468383c30f82469465240bd80f202f468380bf1636033c7038658819f02fc58d85d3017a341c03c8271090e07f42de40bf817a09c405f939b0cb102fe03c8d0704e2175421e83d11b1609744b185bd194a21e42f7920308aa205c91a8583233209b40af80d5038e068205ed3d304e102b6757827080f301e413880ad27362bbc1388079015a1f1c0b18c7c815b02b41388079017e4e1c0a180bd15dd02fe03c82710b7a052457780ad013e0c347c880cf2746175c2f593d527c204a48a993530e5e4cf428d40ad951a01e413880ad0b7a121c13885eb00f231f42e786590836052c0808aef028a02fc4058c2506022f8a080c0ad0b7a09c4080941d01ed040605685bd04e201e4997858305c644b46488c7d18be095c1c88737022502b613885eb00f202b432c810119221f048ac81b9184a046c62f4101958a19a443a40ada736570c577838f192101e663e85cf04e202b403c85bd02022bbc2138157028a56dc40f88b11d1a1b4c2ea85eb071e32443c987c51b1a184c2c1834082033234056827127ba324403c85bd18fa173c0848be302021b6c72d879c821302b413893dd192201e42de8109151a323430e82fd1849042605693cd04e202b403c85bd191a31f4577842702ae05147c195b710362094879893d0baa4b4c1b88c90815b196405685bd0876323463e85cf0212594c5f196251c3d02b632c8c8d18fa173c138810921da2f8c1d386db18be115405692dc8213050457740ad8b9e387c21c8109184901e613880790f8a059203ccc8d04e24af454680ab15de31f40a28079072252ac7468be30da602b4a4a407982ba324463e85890a6a0d3462f85e304e2173c0b28659192210f420d8c8d1c3e01e4b2986d317c60424a4a829701ae08ba0b2cc7d01562bbc0b1c1572c0d05766488c7d0b12173c13887cb02ba16f40d885ef01562bbc0ab81451f0a34846bb8e8d0c1a207c36988b10681057663e85890a6a178c13881690bd60af42ac849f23ce03740ec882f129248949f24143836e055c0a1414b887a10e464893fb1849052663e85cf0cb2106c138843b08d2387c43b86d3103a06f405794948287050c7c88aee8287196463e8c25087205141d6414198fa1964ae08825127a207443b8c8d295245e48928105184a0bec5f1413588361094118412d9a324e4c65b41278c523b9a079c0f304a5044601183d3008500de36d8036820b2eec3ad8ba0820310842128be281fb055c3b1835f1f1503ce36d8c8c819b) (ReplayFast.packedGroup 6 0x52c77a40118cbe1acc018801102a900c600686b502ee004c00ac65f0023196c09b400d8336003407a8033006201cc0be8011019e2df2008c03301ea0054039803102fa2dec590843b1a960042006c03100e60034605403380e6065c018c0110bd200c49dc401587aa0052018c0610066066c018803b002900c60cd8061002216640be8033001a01940248031006e017c20d8b2d0306340a032c0110b32001414e819b00c200442cc803302ae02c40338f7f0f6209f4032406780660f9c7bf40659f063e1c0a38e9c80c300cc38e8061028200c6121803080c31c740088599060a1b040188179209a183438e80110b320c14360803102f2022400285e900c204840928d472801018600880ff0a3a454c9a983f880bf2ee456086cb166900de5fb8bab19962c1c07e8423006d014e802827f205d00c60198031175a0c7c019807319aa004402981910b323a2a029c03319be00345fc86db161203e47464031802a05f4008803100ce02cc1c1806100a60c7c04f806480a700c403380b300c21e840be8383002a01cc019800d1a1a30540298c59196e0a240508785047221d43778851245a0b74074805e816705f459b831f170d019e18682a280c300c4030801500220afc23540659776412456140619a320c7c5e64031806200540be800d00c22d045c78bef08760c145ea83c317c601245689049180901860308031002a05f400884171456123c2e385a700ca2adc2af8afa80cb3a047454061806201cc0be800d16fa302c65681671fb100c600a807302fa00340188bc116fa302c1828c4f056602cc5918049190500c6032838500621e1411c86ef002a11ac43b800d00220184501810f1d162b42030c03102fa0e0c03086db1c3e173c6234061802a11ac43a88510f4205f41c1807305120b74170806100bf001c30f868300be24a2032c01502fa00340088305166e2e3c21d947110ea01946a48bcc80cb00341828b8f02fa2cdc3c2823905de0acc7ec8ac302be032a00ac07302fa00cc00683c100ca005418280670d7e2cdc5c78bc108a60cec9d9887522562f343c2823905de45f200ac06507a200541e0807302fa00cc0068383018211d4646827517c62d5461282890352105c9d9887521e621449f38c9108ae1e1411c86ef0ec10306032801500e605f400680c116fa343460582b300922c8a067c2b3164503061e0803301820502032c015078201cc0198bad19aa0c1403280c1802217a400685d5052206642cc8005031203048a9851108da49a481e40658066337c0198c3b18da05f45b1800d00ca2fe200ac033063e2eb4019831f00ce0c3400883c100e605f40068b37171e2e645e0813b002a2f3204dc4f918d901ce0cd817d01362e1c0068b410db62dd4019817d16c600345a0841723b6173c5aa879d009224ec0398ab6813700cc008812901362c240678ccd0a6a52240c6881a8137026c006803302522fe436d804918da476c6664129aa5a43dc43a81290876258c00693b315a201245f14129825654b204dc033001a337c60a823b2a5900c601980110e3a066404d860b006103d60068011035e58d47c883ff033603d409480cd0b564c9a0cdc0110bd659c439d8737292a04842904199a41a0042062c0c521a23be40b090c8832f00cc66a4191a7c200420bac5eb22ee147c39b8610818b031486181651dd903160ba80c4830b0f641bf418387aa00da0bec85903060c7c0be8010830700442f78d410066456c1b0814082fb00cc2f7803082df05bc75b4171a1ae433c9078fd082a703e4584414982a605c480d8149204d05c60b9816320290576008802882a7408c80b815d205d048e05a8122826b17ac2ea851d06ae138c28541238512166a08dc1592ced02b62de80ad0c9104560b880cd048e14ec0e1411180e2479a05bcebb016e3ad2062cef302923be205bc1631d6d02965d387731799023e20a838680670c6c0068033171e00cc9e6801105d6031495e80a506362cdc5e68ac30ba6023a019c011006659c202dc12703d100ce00885d50f8a11e4190831b0612003405b805b0242049494291e7006648743d540b7816e0042069d00d1d7e063c7d540c5a57a004419082eb018a2e1c1c78d18818b4f341908b2c816f0c8418d920d048e4d14008831b061200349428123048e49940198ec6814b004404d87c50612316c32a93cd071e2b7a04dd6710021016ea998510803b0c8400e8eaf002500ce8388137005a454a00eceaf001700cc2ec936b0046002c1a4833504e21d8c2d2904080170c8401980ab00460d24185822300160c742dc8317085a17640e6808b0136016c23c846f2296232c2b79215006a039474c8d6d1e8200742bc81910dc2165c7a6817d0a15026e0118349063a044202dc05b01ca3d1a02dc20700b60292019c31d008600cc01181fb018900ce01184210692022c18b831d06422f4c7f0809b1d5a312c0a980331ef9026e08a808303560824af591d1295900de08d8089102900c63e58d40803721d47a740158062034a008c03702aa0c84008800d006e05541908135002a006c18f830d030610e42348877103a026cae080b6830708540c183d5032601240c24193a9ca570201bc00d006e026c00681930036173c3ce893b0fde0da20c9c427084a2b420c6c5e502d243dc45c94310ab20374141418b8b1a184a0bdc4b70921)))) (q (q (ReplayFast.packedGroup 6 0x560448015013d03a60748165028e409a07ac00d023903ce06c881a81d33aec0b18eb480430334021856100420314025849d0c52189414a853c81cb4c6c33080c680ef338430a8b6280031a1c000406fa68e12c403b8112806f01bc07280372421039602181b50b8901267468ab68017012400540e382ea002a06cc18d001503560c5800a81a7045400540a98152002a05fc0bf0015016602c800a819f043c00540cd826e002a065c2eb00150316066800a817b02f4005406980d2002a060c1ad001502de1ab800a816706e400540b1890a002a055c38f0015029e053800a814b11b400540a19406002a04fc2470015025e9dc800a81273a04005408b9ab2002a044d6710015021e969800a81074b54005407fa7a6002a03ed285001501ee8f3800a80eb4cbc0054073a2a6002a037c5e9001501b62cc800a80cf17ac00540658f8e002a031c61300150186308800a80bf183c005405b8c1a002a029c5d70015010e2ea800a804b48340054023801617ac28e82f3048d0086a4a800a802746cc00540018d82000435c400b80160034009400b8042002c086802500430084021808701b2008a021c01d006a043405580431daa4e34057803d00a6047402d816900be04e404e8ea3025e05fc030405b807a010c086938d1daa011c00e80350156018c02d8eb680c705dc5c34053807a010c00e8053021a00d476a85d7035e02743608ebb1a5617a4030860f1d6e15740b992af1d65018604e86c1016d014e021803d271a3b54023810d00a6016eb2d8111012d014e055804306060c3c2f4803d0bae4e3476a810d035e4f14029847108f201bc909961700ea01dc10686a7002a0dd41424053807a010c00285e90bae06242b784b323cd00f687680431daa02bc9ee938d006a0434029811d007a01840b4805f0272016c2dc8047242a3a8a02dc42d015614bc19d83d700b5018602185d7236606bc055842d021a00d40218ed5271a4f742eb8053007a018403183d708f21d8c2dc85bd1e09018e225801d221e182c036852f0676016a030c44b060657f41ed81f52366182c036852f0676049c3c3875f0c5e0dec28a837480bf039475294ba807b010c2eb91b300a602ac086811d1b4e02ac021805327ba1e2c02f8181021a04749c68ed5008e00d4030810d1d563eec13984f509e213ac7e38fc304263f2c7ea803d1f990186055804300a64f7402f83030302043476a801d006a11c4751808d028604d202fc05301560604086811d00864e3476a804727ba007401a81af064e113402f878b00c211e46d38063000e3a8c7d080a51f7613d42dc83750125018e17382e925090186021810d003a0c9c22685d700e64f3a02fd3e10085014e02185d71d01010e0328117011600740aa861d010e02ac187805305a20434031819500de01847a3813f01c6090201ac067021a01f408e80ab008605a401a4043815601f40218a1700fe0e1403380850106014c043805f01c24884114954d00f63d14b0f8f4880bf4854b3b404380fe112c1c280670156017c021407f8156019c086807d00fe0cbc0c0811d003a022c0ca811700a6363c03181550c3a3e842f281d300c204fc2a082a480ff0c3c021c0670106010a03ec067010e10b40d785d901c2232c07d82710ec637a4908406f8156088c07040678bae0214740806701064e3409e85d727ba0434055811d030201bc3c591b30b06001c0528da709ee3eb4086811d014a0f746d383c10b7a17946fe844901a901ce23c924680df4e3476a804700e60564099806e80e74e340a7806701560074086811d27ba01bc29e86290c6e18f43c58181010601fc003812d014a369c1818fa51f5249cc39080d280df019c0558181021a04740d78da71b260332033c08501063b549c680470bae4f74086842d015606bc22593e10b320474033847b0c1601b419d814f0a5e049c9ef915506f623cc2e2406d808e056438f9215026604c41da86710b89019e1ed83d70ec6041490a8b3702d23eb2029c0530115019604582d1003a0034a68406188ee00340098087035e03842ec88cb033e03ec1c9405f801a004c043808b022e0394222824305a200740aa8f4103a2585c79d882d0236203c0578143023201d403b81771f3e587c7d140498baa016474080f6807714d42c48358803f2a1400f8c58806f06cc0134033887607fa018c36700021b02017c78b00da001a014c44906790096014806f004a003419f859f00520dda012c15d2b8609c43b182d70cd6403a00ad28700024202008c011002a0124014401580fa43b4055801105ae0f9cae2958f0645004600690ed0bb202ac00888cb1d4e07240618219064500460f1820f0bde0fdc8cc843126be04bc8bd91528003000400a800d00c5000600a80370bee1ad413f80110cc2197c32e8625004a00ec0098fe1006611441408269027200c4158803501ca00bc9718ecd0f7e153428c800080670b5c019405381ca00d201dc6b306361f4a012c6b30fa60a04008869d00a6004432f86b50cba009477c80c524a6063c7e94025804a19840088fe10d660d54006830f0026021c0794025802209fc32f865b0d6a189485c90c705023bdc0b08025031e05c201bc65b0d661f2432f813680670a0485a90b7004a3b7a000cf6b1ece3dbc0008f70806300c48628ee902da42fa018c031004a058486640319dde) (q (ReplayFast.packedGroup 6 0x14463e4059886245bc06180670022001c1ec8f9d029e02240298061035e02340fb8235050a1cec39b88f30041013e006800701660104027839502be115484b80dd023a004402c800b1635016622a85cf121605343b5805915de0f6419d823322fa2b7c10f93f3172255145684059818201e45c8404f965e341c06085511921010600380b3008101360268067001a03dc03d851b0e1a56b2026c043000a00442ae85650ace4844205840504c9010600883130082341c0a285d101a2026462d4041803210f4020874d1809010621e8019002205142e880d110160c1c5ea40078032005c003807f15f602dc02085d119760b6c5f74041994e2fa42e982da800f019c00b81af00a6017c0418583197610f465285cf1216317c7ce813d000e01b400290ed17de52c470f88770da622bc1a040078082118400380b701f5001e033800d009a047400b8053010632ec3c580070ee2017c2d08089194a242c62f8f9d029e173c21e89fd0022090c38e82591c3e48d436b84e9011a23b46d08eba809b019c006811d002e014c0418cbb00321e2c003876d0ee2017c2d08ca51216317c7ce813d0b9e10f44fe8081016e2fbca5882591c3e21dc3ab86d7115e0e04038888302f501060068067002e014c0418cbb003232944858c5f1f3a053c0a8813d087a106c02f858308ce206443c8085102e01b40d0811d02be076c6d34019801a005c548800d00220c7454b800d003254ac01f841b00822a7c5338b5b29110066006801100fe047400c8041007e003421e8a6714da380c98b8a8d21ee015c2528a7e8097003454b4041801a004418e8a97001a004400c8053010600fc5368a9f0b9e154454683d906da10c419d8a8522de523405789010ea24e841bd804b14fd00fe0068aaa8033003403f8aab001a004418e8a9700ce0034a0e8455212e03748cc815f023a00fc006843d00222a7c533814d0ed6006201fc00d283a047403a80c10b062a7c4bd8a8c803300342e9822b151a0f6402b823322fa29fc1728a84802f00740068017152e106c21b838500ba0064533805301062aac5da800b14d900660068a9f20922a5a00bc00d008201fc670801716120b64213811d199a054cadb881b103e43dc879881726ae2d8c02180670362110c02f80930b060014042803f034a013200bc00d00ce010403f8ce100a6005c6368ccd08624fa48b7811d0126016400c915d009e2d8a00bc0171999010603f8067001a0f2c0638437070a034c029805f0126160c042808f1a0e106c40c8bb5027a2dd47ce804107c23ac2047c067010a014c02f8583079610dc047841b0b9e206413c813d1f3a01e2069c0c7019e010c1e5801101a62c6c4a683131809034e033805f0b0602141e5841b2af621e440b81a302ce057c43b90fd086e206409e80110b9e412400b8901156e2bbc3a890692331031e00683850022047403f878b05b2001c1e580c7073e25341898c18818f0034033811d00fe05ac1e582d900a6017c2c190e910f2205c0d0813d1a0e3e7427c8c90817303a48eb8148809b080402640b78626004204cc307002102465fc8b9d17a9022635b801080fb0094035c06d01ed0196006807d00f61a4402185110a1a4d4c10e8389017234a429b921080c7019c05b851d09c60332013c00d1522059c53640118022019c38680252b4e146c0318103020e01ac0d780190b42354427184ad004e0194066406b801a01a439d808880cb01ac0ad40638602004600e800300222e645d6802b814245e2008c02b0022000c5614037801a2a5c53391af153d00ae012800d01321ba4021850b00ce14448ae80630e0e043c06b80910056168407484b30aba00da015c00d0112000c032806d00560472031c7070e664a742778062805700345d68a77166e00ac5cc409d801a29b204cc01d001a0c8a048c00d2b66027404884eb01c5024600695b301a90236048808d004d01c629a85890a9101be084946f19a901ae3ca853b0189012e0fc80f0806705a40194047808e573406d403f8ace01ba016c5350ba20bc2011c2ed068d003e6e68ddb02c63742001c24300ce000c007929f0086008c271805e80470014001800f021a019c021805f048644f42d0931b1c121582007c00300ce010c121850d001e01c401f802309d6017a011c00d0131003e007810d048600b42b9400f8486010c066800300ce1a2c32d926d00bd000e121809f0006033407780c68007027c03d8089021a090c012806b001e000c006802311123d8c76340038486022404f8025001e0034001400f8e66003a001c24300f60094035809f0112043400188f31d8e008c7b1400380861444121807b004a01ac086800329d23b1a001c09f0112000c02185110096037c03d80d304863d8a06fc24300f60094035809f01120434021849701ca168476382671ec501ae021811f01be1442001c04300f6000c3698511036606d4066804b004e01ac08682431a5203dc1fe849720c9031e03d80430a1a047c06340a580e6138c052410d84860432087c0b9092e0012086c10d24ca019c4ec410d80f63c4404f402180ce010c04b809f0a16138c0104105a2b6309207fc717258900b6066802d00e502f6044927d0f95010605e80411e96596c9a340fd96c60e7461d40fb83be2fe2050c0a110ed03e60558a6681ef0054074c07b013e03a4817816f22bd) (ReplayFast.packedGroup 5 0x4c876800b004a2dd42d085e5180a00cc01e8ccc8027019c00985a100bd004e00980170016009c5b18021000e002c5c390ed168206bc2a8805516aa0e0c7ce814f0081009e01e800e802f03d42c181690bca14d406c8813004e005c24f80bb0ab2070446088312a5a026a00bc0670b0605a406c8813004e005c28e4027801e00d4a9880e0802f001c006809f21da1b32007c025001a003c54f4001813e000490f80b8801f001c01384610086005c00285a1001e06c42b180bc801f019c003800d002e16840028aa7005e00640da84050062003c6ed8dd10aca12cc0a381730e4a4ab408580651b46371a00cc00d0b42010c00c85612c8602a4ad6806a805f009c230801f80ce001c02187cb00c1005e006806d1546007c00b809d0bca009c29a858302d254b4415882f0fd625242ac849f013e353c01f401780ce001c006802708c200bc95680170a3a138c03996030199005e006801f005e4ab40368aa3006e003404f86ef01ba009c00b80e72a5a29b201bc00d1e7612bc90980a4805f019c0068043003e01840368aa3004e1eb429080dd083655fc536401f801a01b4551801f02be05ac1ca8a90803f00340368aa3003e00340058583004e118453380370076017424580a700e5007e006800722b6009c230849900e6033405780d70da629fc361801e804f00340138a97019600340018a77004a2aac0178aa3283a01b45368005017e03e2017c007001a0c3c53f8aa70bc600bc5368169131a0c0c542402f800e003455383a322b603740768a84804f009c025800d01962aaa013c00d152e001c006800314ee00bc0138a6d154e263409c402f801a1e840d89609005e013606780050086158c01240478da60332020c043069d008600380b0803b106405140198086067a008c0111795005e0068a84800f001c00e80171932011c0068007003a333400c807f19c201040d78011023a13e4636843101820f6419d916f16c601dc11280af016e02444148c3b01fa1094426853f27961bbc20386d30041011e020805300990106003801d1612019c04b8007003a054c00b8007003a3264027800d00ce348440f88b1000e007402080110b06174c00c8e8d00ae1b4c0238ccd17f202d46ae8d5b1e56016c1a0404f9a42206c00b8007003a006403f8c9900820cec00883d9012a54dc3a893b5030a0fdc1058ce117f244ac05a8b63014e3c22020c15701921d8c32c8f8a800f01040218007009b019c049805f283a0132020c00d0082001c0598019002204740278051165e2adc0388b9d15de0db456f405180ce0034027811d000e02cc029805f0b420164056805100e315441b940519922))) (q (ReplayFast.packedGroup 4 0xfb4246400f801a0474002915b001e33340158c46801f003408e8005001e054ca4485d1103e22c4037848b1f020332007c00d023a106400780a10bfd003e20c85d122b6064c01d801d2bde008c1e0848b186204143a88073066e029a004c0071a0604045968cdf01d63162002c007004a160c0028b871a062cb466f853501e65702002c0250b06001458d8b09156e14d420d80d9003500160028b75028a00b4024848b008d00160028015199900162f280390011000e006800f0002033c08e80030016021c002801100262cbc5618ab70c3a0c0c56f4013801a047401285830006004c0558d07002b14d406c808a8027003c59b94ab061e2d02008c007170e340c59680291a310016003800d00060e8c002810100222cb4746830f0da601a2002c00f22b6000c0028adf173252ac1878bd4800b003cb04815f074606c40018005179a2cbc091830f1831001600680dd019e047401285830006178c16c91190dea25144a387eb10aa0b7cb0f85590a6603146f285191b9d00060038025001600142d080130362456c026856124fa0002009c00d004a168400280130ac2590c07b80152b5a099c02281488027001c007800d1ba205dc08080851aea03fc694400b8026024c00281af001600942b096430032007c070914b1af601f2009c00f01ea) (q (ReplayFast.packedGroup 1 0x3400580250002033c08e8003000a456c004800f16362c2456f8439000e1e4c22e8d55030e173c70f8499008d001e0038adf00c62cbc06e85e30b0e) (ReplayFast.packedGroup 0 0x86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38078 : (runProg 6 (evenMask 217) (s38078,get4 s38078 0) p38078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h62 h64 h76 h80 h88 h102 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R (R Z7434 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z905,(R (R Z4503 u60 60) u124 124),Z905,Z905⟩,⟨(R u93 Z1489 93),(R Z5489 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),Z6366,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u12 Z152 12),Z3620,Z7522,(R u12 Z152 12)⟩,⟨(R u88 Z1034 88),Z4812,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),Z6680,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3820,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1231 88),(R Z5141 u106 106),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5846 u106 106),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2812 u39 39),(R Z6873 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z561 u76 76),Z4196,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1358,Z5303,Z1358,Z1358⟩,⟨Z2241,Z6206,Z2241,Z2241⟩,⟨Z3042,(R (R Z7192 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z941,(R (R Z4578 u60 60) u124 124),Z941,Z941⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5516,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2499 49),Z6424,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z194,Z3665,Z7559,Z194⟩,⟨Z1095,(R Z4888 u106 106),Z1095,Z1095⟩,⟨(R Z1786 u39 39),(R Z5688 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2649 u60 60),Z6761,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u88 Z382 88),Z3852,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1247 88),Z5179,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5962,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2843,(R (R Z6940 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4252,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1391,(R (R Z5349 u60 60) u124 124),Z1391,Z1391⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6264 u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3211,(R (R Z7296 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R (R Z7471 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z988,(R (R Z4683 u60 60) u124 124),Z988,Z988⟩,⟨(R u29 Z1565 29),Z5550,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2520 113),Z6518,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3724,Z7734,(R u102 Z277 102)⟩,⟨(R u88 Z1133 88),Z5084,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1823,Z5712,Z1823,Z1823⟩,⟨(R Z2679 u124 124),(R (R Z6790 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u12 Z470 12),Z3881,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1292 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,(R Z6000 u104 104),Z2151,Z2151⟩,⟨Z2893,(R (R Z7053 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z714,(R Z4343 u106 106),Z714,Z714⟩,⟨Z1413,(R (R Z5405 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3298,Z7318,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7490,(R u1 Z100 1)⟩,⟨Z1018,Z4755,Z1018,Z1018⟩,⟨Z1606,Z5597,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z6592,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z303,Z3767,(R Z7831 u64 64),Z303⟩,⟨(R Z1172 u24 24),Z5114,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1840,(R (R Z5751 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u102 Z2763 102),Z6833,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u12 Z513 12),Z4122,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨Z2220,Z6048,Z2220,Z2220⟩,⟨(R (R Z2994 u124 124) u126 126),Z7086,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4411 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5439,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2386 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R (R Z7438 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z920,(R Z4526 u106 106),Z920,Z920⟩,⟨(R u93 Z1493 93),Z5495,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6378,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z161 12),Z3637,Z7528,(R u12 Z161 12)⟩,⟨(R u29 Z1044 29),Z4828,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5644 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6694,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3824,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1235 88),(R (R Z5145 u60 60) u124 124),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u102 Z1970 102),(R (R Z5854 u60 60) u124 124),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u103 Z2821 103),(R (R Z6902 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4213,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1368,(R (R Z5311 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u12 Z2246 12),Z6224,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3047 u124 124),(R (R Z7197 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R Z7459 u16 16) u80 80),Z35⟩,⟨Z954,(R Z4654 u106 106),Z954,Z954⟩,⟨(R u93 Z1527 93),Z5521,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R Z7587 u64 64),(R u65 Z226 65)⟩,⟨Z1113,Z4900,Z1113,Z1113⟩,⟨(R Z1791 u39 39),Z5693,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2653 u60 60),(R Z6771 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z406,Z3857,Z406,Z406⟩,⟨(R u88 Z1251 88),(R (R Z5184 u60 60) u124 124),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2049,(R (R Z5970 u16 16) u80 80),Z2049,Z2049⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4270,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6272,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R (R Z7476 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z993,(R (R Z4698 u60 60) u124 124),Z993,Z993⟩,⟨(R u29 Z1569 29),(R Z5571 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3737,(R Z7745 u104 104),Z285⟩,⟨(R u88 Z1137 88),Z5089,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1827,(R Z5733 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2693 49),Z6795,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3885,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1307,(R (R Z5232 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2158,Z6008,Z2158,Z2158⟩,⟨(R u49 Z2913 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4359 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1418,Z5411,Z1418,Z1418⟩,⟨(R u45 Z2330 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7345 u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7495,(R u1 Z104 1)⟩,⟨(R u88 Z1022 88),Z4767,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5603,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6612 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z317,Z3774,Z317,Z317⟩,⟨(R u88 Z1178 88),Z5121,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1852,Z5775,Z1852,Z1852⟩,⟨(R u102 Z2776 102),(R Z6840 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u12 Z519 12),Z4137,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1344,Z5271,Z1344,Z1344⟩,⟨Z2225,Z6092,Z2225,Z2225⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7106 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4443 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),(R Z5447 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3331,(R (R Z7407 u16 16) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R (R Z7442 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z927,Z4538,Z927,Z927⟩,⟨(R u93 Z1498 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6392,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z183,Z3644,Z7534,Z183⟩,⟨(R u29 Z1057 29),(R (R Z4846 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1735 u38 38),(R (R Z5651 u60 60) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2613 113),(R Z6712 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z357,Z3829,Z357,Z357⟩,⟨(R u88 Z1239 88),(R (R Z5154 u60 60) u124 124),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z5861 u60 60) u124 124),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2828,Z6918,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z574 12),Z4231,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1375,Z5326,Z1375,Z1375⟩,⟨(R u12 Z2255 12),(R (R Z6234 u16 16) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3051,Z7202,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨Z962,(R (R (R Z4662 u60 60) u106 106) u124 124),Z962,Z962⟩,⟨(R u93 Z1532 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3710,(R Z7622 u64 64),Z255⟩,⟨(R Z1118 u24 24),Z5063,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1808 103),Z5698,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2666,(R (R Z6782 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),Z5198,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5978,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u88 Z2870 88),Z6949,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4298,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1405,Z5378,Z1405,Z1405⟩,⟨(R (R u45 Z2312 45) u61 61),Z6284,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3246,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R (R Z7481 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1003,(R (R Z4711 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u93 Z1583 93),Z5576,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3758,(R Z7773 u104 104),(R u102 Z289 102)⟩,⟨Z1148,(R (R Z5099 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1831,Z5738,Z1831,Z1831⟩,⟨(R Z2731 u101 101),(R Z6805 u64 64),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z502,Z4002,Z502,Z502⟩,⟨Z1317,Z5242,Z1317,Z1317⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨Z2946,(R (R Z7077 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z745 u16 16),Z4374,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u12 Z1425 12),Z5425,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2336 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3315 u124 124),(R Z7372 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,Z7513,(R u65 Z118 65)⟩,⟨(R u88 Z1026 88),Z4787,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u88 Z1641 88),(R Z5610 u106 106),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2575,Z6632,Z2575,Z2575⟩⟩,⟨⟨Z328,Z3799,Z328,Z328⟩,⟨(R u88 Z1183 88),Z5126,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1859,Z5785,Z1859,Z1859⟩,⟨Z2791,Z6849,Z2791,Z2791⟩⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,⟨Z1348,(R Z5293 u106 106),Z1348,Z1348⟩,⟨Z2232,(R Z6140 u104 104),Z2232,Z2232⟩,⟨Z3016,(R Z7150 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4469,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1474 29),Z5453,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3339,(R (R Z7412 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R (R Z7446 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z932,(R Z4561 u106 106),Z932,Z932⟩,⟨(R u29 Z1503 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2491 49),Z6408,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z190,Z3651,Z7550,Z190⟩,⟨(R u93 Z1077 93),Z4858,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1751 102),(R (R Z5660 u60 60) u124 124),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2617 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3845,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1243 88),(R Z5174 u106 106),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2022 103),(R (R Z5870 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),(R (R Z6936 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4242 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1383,(R (R Z5337 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2273,Z6244,Z2273,Z2273⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7209,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z983,(R Z4671 u106 106),Z983,Z983⟩,⟨(R u29 Z1555 29),Z5537,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3716,(R Z7707 u104 104),(R Z269 u38 38)⟩,⟨(R u88 Z1124 88),Z5072,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1819,Z5704,Z1819,Z1819⟩,⟨(R Z2675 u124 124),(R (R Z6786 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1278,Z5209,Z1278,Z1278⟩,⟨(R u109 Z2122 109),Z5990,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2879 88),Z6954,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z692 u16 16),Z4322,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1409,(R Z5399 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3259,Z7311,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R Z1010 u24 24),(R (R Z4727 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1593 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6576,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3762,(R (R Z7802 u64 64) u104 104),(R u102 Z293 102)⟩,⟨Z1167,Z5109,Z1167,Z1167⟩,⟨Z1835,Z5743,Z1835,Z1835⟩,⟨(R u62 Z2745 62),Z6812,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4038 u60 60) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1327,(R Z5251 u106 106),Z1327,Z1327⟩,⟨Z2211,Z6036,Z2211,Z2211⟩,⟨(R u62 Z2964 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z750,Z4398,Z750,Z750⟩,⟨Z1441,Z5433,Z1441,Z1441⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6324 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3319,(R (R Z7398 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z7518,(R u65 Z128 65)⟩,⟨Z1030,Z4800,Z1030,Z1030⟩,⟨(R u88 Z1650 88),(R Z5633 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2579 49),(R Z6650 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3813,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1200,Z5133,Z1200,Z1200⟩,⟨(R Z1866 u104 104),(R (R (R Z5840 u60 60) u106 106) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2805,(R Z6860 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z556,(R (R Z4179 u60 60) u124 124),Z556,Z556⟩,⟨Z1354,Z5298,Z1354,Z1354⟩,⟨Z2237,Z6180,Z2237,Z2237⟩,⟨(R Z3024 u60 60),(R (R Z7173 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z883,Z4498,Z883,Z883⟩,⟨(R u93 Z1485 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6352,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3359,(R (R Z7419 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R (R Z7435 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z906,(R (R Z4504 u60 60) u124 124),Z906,Z906⟩,⟨(R u93 Z1490 93),(R Z5490 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6368,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z158 12),Z3632,Z7524,(R u12 Z158 12)⟩,⟨Z1035,(R Z4819 u106 106),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5640 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6688 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3821,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1232 88),Z5142,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u102 Z1967 102),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2815,(R Z6877 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z562 u76 76),Z4198,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1359,(R (R Z5304 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2242,Z6208,Z2242,Z2242⟩,⟨Z3043,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z31 65)⟩,⟨Z944,(R (R Z4579 u60 60) u124 124),Z944,Z944⟩,⟨(R u29 Z1508 29),Z5517,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6426,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R Z7560 u64 64),(R u1 Z195 1)⟩,⟨Z1101,(R (R Z4891 u60 60) u124 124),Z1101,Z1101⟩,⟨(R Z1787 u39 39),(R Z5689 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2650 u60 60),(R (R Z6764 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u88 Z385 88),Z3854,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1248 88),(R (R Z5180 u60 60) u124 124),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5964,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2846,(R (R Z6941 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4254,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1392,Z5353,Z1392,Z1392⟩,⟨(R (R Z2293 u76 76) u124 124),Z6266,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3229,(R (R Z7298 u16 16) u80 80),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R (R Z7472 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z989,Z4692,Z989,Z989⟩,⟨(R u29 Z1566 29),(R Z5566 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),Z6520,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3729,Z7738,(R u102 Z282 102)⟩,⟨(R u88 Z1134 88),(R (R Z5085 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1824,(R (R Z5714 u60 60) u124 124),Z1824,Z1824⟩,⟨(R Z2680 u124 124),(R (R Z6791 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),Z3882,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1293 93),Z5224,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6002,Z2152,Z2152⟩,⟨(R u49 Z2895 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,Z4350,Z715,Z715⟩,⟨Z1414,Z5407,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3299,(R Z7319 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7491,(R u1 Z101 1)⟩,⟨Z1019,(R Z4761 u106 106),Z1019,Z1019⟩,⟨(R (R Z1627 u16 16) u24 24),Z5598,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z305,Z3769,(R Z7842 u64 64),Z305⟩,⟨(R Z1173 u24 24),Z5116,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1846,(R Z5770 u106 106),Z1846,Z1846⟩,⟨(R u102 Z2770 102),Z6834,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u12 Z515 12),Z4124,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1336,(R (R Z5265 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2222,Z6060,Z2222,Z2222⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7088,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4418,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5440 u60 60) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2394 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,(R (R Z7404 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R (R Z7439 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z923,(R Z4527 u106 106),Z923,Z923⟩,⟨(R u93 Z1494 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,Z6384,Z2467,Z2467⟩⟩,⟨⟨Z164,Z3639,(R Z7530 u64 64),Z164⟩,⟨(R u29 Z1050 29),(R Z4831 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,Z5646,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6696,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z3825,Z347,Z347⟩,⟨(R u88 Z1236 88),Z5147,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5856,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2822,Z6903,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z568 12),Z4215,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1369,Z5321,Z1369,Z1369⟩,⟨(R u12 Z2249 12),Z6228,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3048 u124 124),(R (R Z7199 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z958,(R Z4658 u106 106),Z958,Z958⟩,⟨(R u93 Z1528 93),(R Z5525 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3694,(R Z7597 u104 104),(R u65 Z232 65)⟩,⟨Z1114,(R (R Z4902 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u103 Z1796 103),Z5694,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2654 u60 60),(R Z6778 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1252 88),Z5186,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2050,(R (R Z5972 u16 16) u80 80),Z2050,Z2050⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4275,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1396,Z5369,Z1396,Z1396⟩,⟨(R u45 Z2301 45),Z6276,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3237 u61 61),(R (R Z7303 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,(R (R Z7477 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z997,(R (R Z4699 u60 60) u124 124),Z997,Z997⟩,⟨(R u93 Z1580 93),Z5572,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z6540 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3739,Z7748,(R u102 Z286 102)⟩,⟨Z1138,Z5090,Z1138,Z1138⟩,⟨Z1828,(R Z5734 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6799,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,⟨Z1309,Z5236,Z1309,Z1309⟩,⟨Z2159,Z6012,Z2159,Z2159⟩,⟨(R u113 Z2921 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4360 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u12 Z1419 12),(R (R Z5412 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6313 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7361 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7496,(R u65 Z115 65)⟩,⟨Z1023,Z4771,Z1023,Z1023⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5604,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6616 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3793,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1179 88),Z5122,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1853,(R (R Z5776 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u102 Z2779 102),Z6841,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u12 Z522 12),Z4138,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1345,Z5273,Z1345,Z1345⟩,⟨Z2229,(R (R Z6110 u16 16) u80 80),Z2229,Z2229⟩,⟨Z2999,(R Z7120 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4454,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),Z5448,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3333,(R (R Z7408 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z929,(R (R Z4542 u60 60) u124 124),Z929,Z929⟩,⟨(R u93 Z1499 93),Z5502,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6396,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z186,Z3645,Z7546,Z186⟩,⟨Z1065,Z4848,Z1065,Z1065⟩,⟨Z1736,Z5653,Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z6714,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,⟨(R u88 Z1240 88),Z5156,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z5863 u60 60) u124 124),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2829 103),(R (R Z6932 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4232,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1378,Z5329,Z1378,Z1378⟩,⟨(R u12 Z2257 12),(R (R Z6236 u16 16) u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7204,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z40 1)⟩,⟨Z967,(R (R (R Z4663 u60 60) u106 106) u124 124),Z967,Z967⟩,⟨(R u93 Z1534 93),Z5531,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z259,Z3712,(R Z7629 u64 64),Z259⟩,⟨(R Z1119 u24 24),Z5067,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1809 103),(R (R Z5699 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2667,(R (R Z6783 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1260 29),Z5203,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z2871,Z6950,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4302 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1406,(R (R Z5379 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z6286,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3255,Z7307,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z87,Z3538,(R (R (R Z7482 u16 16) u64 64) u80 80),Z87⟩,⟨Z1004,(R (R Z4712 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u93 Z1590 93),Z5577,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3759,(R Z7786 u64 64),Z290⟩,⟨Z1160,Z5101,Z1160,Z1160⟩,⟨Z1832,Z5739,Z1832,Z1832⟩,⟨Z2734,Z6807,Z2734,Z2734⟩⟩,⟨⟨(R Z506 u76 76),(R Z4023 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1321,Z5243,Z1321,Z1321⟩,⟨Z2199,Z6022,Z2199,Z2199⟩,⟨(R u62 Z2952 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4378,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u12 Z1427 12),Z5426,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7374 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z7515,(R u65 Z125 65)⟩,⟨(R u88 Z1027 88),Z4789,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1643 88),(R (R Z5614 u60 60) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2576 49),Z6636,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z3800,Z329,Z329⟩,⟨(R u88 Z1184 88),Z5128,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1860,(R (R Z5787 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2794,Z6853,Z2794,Z2794⟩⟩,⟨⟨Z550,(R Z4162 u106 106),Z550,Z550⟩,⟨Z1349,(R Z5294 u106 106),Z1349,Z1349⟩,⟨Z2234,Z6170,Z2234,Z2234⟩,⟨Z3018,(R Z7162 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4486 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1477 29),Z5458,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3351,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R (R Z7447 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z933,(R Z4563 u106 106),Z933,Z933⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5510,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2494 49),Z6412,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3654,(R Z7551 u64 64),(R Z191 u76 76)⟩,⟨(R u93 Z1082 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1757 102),Z5666,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2626,(R Z6747 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3847,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1244 88),(R (R (R Z5175 u60 60) u106 106) u124 124),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z5874,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2835,(R (R Z6937 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4243 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1388,Z5342,Z1388,Z1388⟩,⟨(R (R Z2289 u106 106) u124 124),Z6252,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7280,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R (R Z7468 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z984,Z4677,Z984,Z984⟩,⟨(R u29 Z1556 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6510,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3718,(R Z7717 u64 64),(R Z270 u38 38)⟩,⟨(R u88 Z1125 88),Z5075,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1820,(R (R Z5706 u60 60) u124 124),Z1820,Z1820⟩,⟨(R Z2676 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨(R u93 Z1281 93),(R Z5215 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z5992,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2881 88),Z6955,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z694 u16 16),Z4326,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1410,(R (R (R Z5400 u60 60) u106 106) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z7313,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R (R Z7486 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z1014 u24 24),(R (R Z4728 u60 60) u124 124),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1594 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z294,Z3763,(R (R Z7816 u64 64) u104 104),Z294⟩,⟨(R Z1169 u24 24),Z5110,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1836,(R (R Z5744 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u62 Z2749 62),Z6813,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4039 u60 60) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨Z2212,(R (R Z6042 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u62 Z2965 62),Z7082,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z767,Z4402,Z767,Z767⟩,⟨Z1444,(R Z5436 u106 106),Z1444,Z1444⟩,⟨Z2382,(R (R Z6326 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3320,(R (R Z7400 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z7519,(R u65 Z129 65)⟩,⟨Z1031,Z4801,Z1031,Z1031⟩,⟨(R Z1655 u80 80),(R Z5634 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),Z6668,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,Z3814,Z334,Z334⟩,⟨(R u88 Z1228 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1867 u104 104),(R Z5842 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2808 u39 39),(R (R Z6862 u64 64) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z557,(R (R Z4180 u60 60) u124 124),Z557,Z557⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨Z3037,Z7174,Z3037,Z3037⟩⟩,⟨⟨Z894,Z4499,Z894,Z894⟩,⟨(R u93 Z1486 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z6358,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3372,(R (R Z7420 u16 16) u80 80),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z7 1)⟩,⟨Z907,Z4510,Z907,Z907⟩,⟨(R u93 Z1491 93),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6374,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u12 Z159 12),Z3633,Z7526,(R u12 Z159 12)⟩,⟨Z1039,(R (R Z4823 u60 60) u124 124),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5642,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z6690,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3822,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1233 88),Z5143,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u102 Z1968 102),(R Z5849 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u103 Z2816 103),(R Z6882 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4206,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨Z3044,(R (R Z7195 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7454 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z945,(R (R Z4580 u60 60) u124 124),Z945,Z945⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5518 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2506 113),Z6428,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3689,Z7582,(R u1 Z207 1)⟩,⟨Z1102,(R (R Z4895 u60 60) u124 124),Z1102,Z1102⟩,⟨(R Z1788 u39 39),(R (R (R Z5690 u60 60) u106 106) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2651,Z6766,Z2651,Z2651⟩⟩,⟨⟨(R u88 Z391 88),Z3855,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1249 88),Z5182,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2047,Z5966,Z2047,Z2047⟩,⟨Z2852,(R (R Z6942 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4258,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1393,Z5358,Z1393,Z1393⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6268,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z991,Z4694,Z991,Z991⟩,⟨(R u29 Z1567 29),(R Z5567 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6524,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z283 102),Z3733,(R Z7741 u104 104),(R u102 Z283 102)⟩,⟨(R u88 Z1135 88),Z5087,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1825,Z5716,Z1825,Z1825⟩,⟨Z2681,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z472 12),Z3883,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1299 93),Z5229,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z6004,Z2156,Z2156⟩,⟨(R u49 Z2902 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z718 u80 80),Z4355,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1415,Z5408,Z1415,Z1415⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3300,Z7323,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7492,(R u1 Z102 1)⟩,⟨(R u88 Z1020 88),Z4764,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5601 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6604 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3771,(R Z7845 u64 64),Z308⟩,⟨(R u88 Z1175 88),Z5117,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1847,(R (R (R Z5771 u60 60) u106 106) u124 124),Z1847,Z1847⟩,⟨(R u102 Z2772 102),(R Z6838 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u12 Z516 12),Z4126,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1337,Z5267,Z1337,Z1337⟩,⟨Z2223,Z6068,Z2223,Z2223⟩,⟨(R (R Z2996 u106 106) u124 124),Z7092,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z776,Z4422,Z776,Z776⟩,⟨(R (R Z1464 u76 76) u124 124),Z5442,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,(R (R Z7405 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R (R Z7440 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z924,Z4534,Z924,Z924⟩,⟨(R u93 Z1495 93),Z5498,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2473,Z6386,Z2473,Z2473⟩⟩,⟨⟨Z177,Z3641,Z7532,Z177⟩,⟨(R u29 Z1051 29),(R (R Z4835 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1733 u38 38),(R (R Z5647 u60 60) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2605 113),Z6704,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨(R u88 Z1237 88),(R Z5150 u106 106),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z5857 u60 60) u124 124),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u103 Z2823 103),Z6906,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4226 u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1370,Z5322,Z1370,Z1370⟩,⟨(R u12 Z2251 12),(R Z6230 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3049 u124 124),(R (R Z7200 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z37 1)⟩,⟨Z959,(R Z4659 u106 106),Z959,Z959⟩,⟨(R u93 Z1529 93),Z5526,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3707,Z7612,(R Z244 u101 101)⟩,⟨(R Z1116 u24 24),Z5060,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1797 103),(R (R Z5695 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2660,(R (R Z6779 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1253 88),(R (R Z5187 u60 60) u124 124),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5974,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2867,Z6946,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4287 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1400,(R (R Z5370 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u45 Z2302 45),Z6280,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3242,(R (R Z7304 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z998,(R (R Z4700 u60 60) u124 124),Z998,Z998⟩,⟨(R u93 Z1581 93),Z5573,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6544,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z287,Z3741,(R Z7769 u104 104),Z287⟩,⟨Z1140,Z5096,Z1140,Z1140⟩,⟨Z1829,(R (R (R Z5735 u60 60) u106 106) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2714 113),Z6800,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,(R (R Z3963 u60 60) u124 124),Z478,Z478⟩,⟨Z1311,Z5237,Z1311,Z1311⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z722,Z4366,Z722,Z722⟩,⟨(R u12 Z1421 12),(R (R Z5416 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2333 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7369 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R Z7500 u64 64),(R u65 Z116 65)⟩,⟨Z1024,(R (R Z4781 u60 60) u124 124),Z1024,Z1024⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5605 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6620 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3794,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1180 88),Z5123,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1854,(R (R Z5780 u60 60) u124 124),Z1854,Z1854⟩,⟨(R Z2782 u126 126),Z6845,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,⟨Z1346,(R (R Z5274 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2230,(R (R Z6112 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3011,(R Z7127 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4458 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,(R (R Z7409 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R (R Z7444 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z930,(R (R Z4543 u60 60) u124 124),Z930,Z930⟩,⟨(R u29 Z1501 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6400 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z188 u76 76),Z3647,Z7547,(R Z188 u76 76)⟩,⟨(R u93 Z1070 93),(R Z4852 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u38 38),(R Z5656 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2615 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z3842,Z366,Z366⟩,⟨(R u88 Z1241 88),(R Z5172 u106 106),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2020 103),Z5865,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2830 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z579 12),Z4238,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1380,(R Z5333 u106 106),Z1380,Z1380⟩,⟨(R u12 Z2260 12),Z6238,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7205,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z41 1)⟩,⟨Z970,(R (R (R Z4664 u60 60) u106 106) u124 124),Z970,Z970⟩,⟨Z1553,(R Z5535 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z261,Z3713,(R Z7689 u104 104),Z261⟩,⟨(R Z1121 u24 24),Z5068,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1815,Z5701,Z1815,Z1815⟩,⟨Z2670,(R (R Z6784 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1261 29),Z5204,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2873 88),Z6952,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4310,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1407,Z5381,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6288,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3257,Z7309,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R (R Z7483 u16 16) u80 80),Z88⟩,⟨Z1005,Z4718,Z1005,Z1005⟩,⟨(R u93 Z1591 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3760,(R Z7797 u104 104),(R u102 Z291 102)⟩,⟨Z1161,Z5102,Z1161,Z1161⟩,⟨Z1833,(R (R Z5740 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u62 Z2736 62),Z6809,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4028,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1322,(R (R Z5244 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2205,Z6024,Z2205,Z2205⟩,⟨(R u62 Z2953 62),(R (R Z7079 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4394 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u12 Z1430 12),(R (R Z5428 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6321 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3317,(R (R Z7376 u64 64) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7516,(R u65 Z126 65)⟩,⟨(R u88 Z1028 88),Z4795,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1645,Z5616,Z1645,Z1645⟩,⟨(R u49 Z2577 49),Z6638,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3810,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1190,(R Z5131 u106 106),Z1190,Z1190⟩,⟨Z1864,(R Z5838 u106 106),Z1864,Z1864⟩,⟨Z2796,(R Z6856 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,⟨Z1350,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1350,Z1350⟩,⟨Z2235,(R (R Z6174 u16 16) u80 80),Z2235,Z2235⟩,⟨(R Z3022 u60 60),(R Z7166 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4487 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5459,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2421 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3352,(R (R Z7416 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R (R Z7450 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z934,Z4567,Z934,Z934⟩,⟨(R u29 Z1505 29),(R Z5514 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6416,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3656,(R Z7556 u64 64),(R Z192 u76 76)⟩,⟨(R u93 Z1083 93),(R Z4885 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1762 u106 106),Z5667,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2628,(R (R Z6749 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3848,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1245 88),(R Z5177 u106 106),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5938,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2840,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4244 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1389,(R Z5345 u106 106),Z1389,Z1389⟩,⟨(R (R Z2290 u76 76) u106 106),Z6254,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R (R Z7469 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z985,Z4680,Z985,Z985⟩,⟨(R u29 Z1557 29),Z5547,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6512,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z275,Z3719,(R Z7722 u64 64),Z275⟩,⟨Z1127,Z5082,Z1127,Z1127⟩,⟨Z1821,(R Z5710 u106 106),Z1821,Z1821⟩,⟨Z2677,(R (R Z6788 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5216,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),Z5994,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2884 88),Z6957,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z695 u16 16),Z4331,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1411,(R Z5402 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,Z7314,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R u88 Z1016 88),Z4751,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1595 93),Z5593,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),Z6584,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3764,(R Z7822 u64 64),Z300⟩,⟨(R Z1170 u24 24),Z5111,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1837,Z5746,Z1837,Z1837⟩,⟨(R u62 Z2752 62),(R Z6817 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4040 u60 60) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1330,(R (R Z5255 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2217,(R (R Z6044 u16 16) u80 80),Z2217,Z2217⟩,⟨(R Z2970 u60 60),Z7084,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4406,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1450,Z5437,Z1450,Z1450⟩,⟨(R u45 Z2383 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3321,(R (R Z7401 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7520,(R u65 Z130 65)⟩,⟨(R u88 Z1032 88),(R Z4806 u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6672 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3816,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1229 88),Z5137,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1869 u104 104),(R Z5843 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2810 u39 39),Z6863,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z559 u76 76),Z4190,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1356,(R (R Z5300 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2239,Z6192,Z2239,Z2239⟩,⟨Z3038,(R (R Z7188 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z900,(R (R Z4501 u60 60) u124 124),Z900,Z900⟩,⟨(R u93 Z1487 93),Z5472,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6360,Z2435,Z2435⟩,⟨Z3373,(R (R Z7421 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3385,(R (R Z7437 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z908,Z4513,Z908,Z908⟩,⟨(R u93 Z1492 93),(R Z5493 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6376,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z160,Z3635,Z7527,Z160⟩,⟨Z1042,Z4825,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5643,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6692,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3823,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1234 88),Z5144,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u102 Z1969 102),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u103 Z2819 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z564,Z4210,Z564,Z564⟩,⟨Z1362,(R (R Z5307 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2244,Z6220,Z2244,Z2244⟩,⟨(R Z3046 u124 124),(R (R Z7196 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R Z7455 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z953,(R Z4651 u106 106),Z953,Z953⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5520,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,Z7583,(R u65 Z221 65)⟩,⟨Z1105,(R (R Z4898 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1789,(R Z5692 u106 106),Z1789,Z1789⟩,⟨(R Z2652 u60 60),Z6770,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3856,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1250 88),Z5183,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2048,Z5968,Z2048,Z2048⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6943 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4266,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1394,(R (R Z5360 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6270,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7300 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R (R Z7475 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z992,(R (R Z4697 u60 60) u124 124),Z992,Z992⟩,⟨(R u29 Z1568 29),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6528,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z284,Z3735,(R Z7743 u104 104),Z284⟩,⟨(R u88 Z1136 88),Z5088,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1826,(R Z5732 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6793,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z473 12),Z3884,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1304,Z5230,Z1304,Z1304⟩,⟨Z2157,Z6006,Z2157,Z2157⟩,⟨(R u49 Z2908 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4358 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u12 Z1416 12),(R (R Z5409 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2329,(R (R Z6310 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3310,(R Z7331 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7494,(R u1 Z103 1)⟩,⟨(R u88 Z1021 88),(R (R Z4765 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5602,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6608 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z3773,(R Z7851 u64 64),Z314⟩,⟨(R u88 Z1177 88),(R Z5120 u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1848,(R Z5773 u106 106),Z1848,Z1848⟩,⟨Z2773,Z6839,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z518 12),Z4134,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1341,(R Z5270 u106 106),Z1341,Z1341⟩,⟨Z2224,(R Z6072 u104 104),Z2224,Z2224⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7099 u104 104),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z830,(R Z4442 u106 106),Z830,Z830⟩,⟨(R (R Z1465 u76 76) u124 124),Z5443,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2398 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,(R (R Z7406 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R (R Z7441 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z926,Z4535,Z926,Z926⟩,⟨(R u93 Z1497 93),Z5499,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6388,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z180,Z3642,Z7533,Z180⟩,⟨(R u29 Z1056 29),Z4837,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1734 u38 38),Z5649,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2612 113),(R Z6708 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z3827,Z354,Z354⟩,⟨(R u88 Z1238 88),Z5152,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5859,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u103 Z2827 103),Z6911,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4227 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1374,(R (R Z5324 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2253,(R (R Z6233 u16 16) u80 80),Z2253,Z2253⟩,⟨(R Z3050 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z38 1)⟩,⟨Z960,(R (R (R Z4661 u60 60) u106 106) u124 124),Z960,Z960⟩,⟨(R u93 Z1531 93),Z5527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3708,(R Z7617 u64 64),Z247⟩,⟨(R Z1117 u24 24),Z5061,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1798 103),Z5697,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2664,(R (R Z6780 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z5191 u60 60) u124 124),Z1254,Z1254⟩,⟨(R (R Z2052 u38 38) u39 39),Z5976,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2868,Z6948,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4293,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1403,Z5377,Z1403,Z1403⟩,⟨(R u45 Z2305 45),Z6282,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3243,(R (R Z7305 u16 16) u80 80),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R (R Z7480 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z999,(R (R Z4710 u60 60) u124 124),Z999,Z999⟩,⟨(R u93 Z1582 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6548,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3756,(R Z7771 u104 104),(R u102 Z288 102)⟩,⟨Z1146,Z5097,Z1146,Z1146⟩,⟨Z1830,(R Z5737 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z3992,Z491,Z491⟩,⟨Z1316,(R Z5240 u106 106),Z1316,Z1316⟩,⟨Z2197,Z6018,Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,Z4370,Z724,Z724⟩,⟨Z1424,(R Z5424 u106 106),Z1424,Z1424⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6316 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3314 u126 126),(R Z7370 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7512,(R u65 Z117 65)⟩,⟨Z1025,Z4783,Z1025,Z1025⟩,⟨(R u88 Z1637 88),Z5607,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2574,Z6630,Z2574,Z2574⟩⟩,⟨⟨(R Z325 u39 39),Z3795,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1181 88),(R (R Z5124 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1858,(R (R Z5783 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2787,(R Z6848 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z530,Z4146,Z530,Z530⟩,⟨Z1347,(R Z5292 u106 106),Z1347,Z1347⟩,⟨Z2231,Z6136,Z2231,Z2231⟩,⟨Z3012,(R Z7149 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4459 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1473 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z25 65)⟩,⟨Z931,(R (R Z4544 u60 60) u124 124),Z931,Z931⟩,⟨(R u29 Z1502 29),Z5505,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6406,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3649,Z7548,(R Z189 u76 76)⟩,⟨(R u93 Z1076 93),(R (R Z4856 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1750 102),Z5658,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2616 113),(R Z6730 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3843,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1242 88),(R Z5173 u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2021 103),(R (R Z5867 u60 60) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),(R (R Z6935 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4241 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1381,Z5335,Z1381,Z1381⟩,⟨(R Z2263 u60 60),Z6240,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7208,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z42 1)⟩,⟨Z979,(R Z4670 u106 106),Z979,Z979⟩,⟨(R u29 Z1554 29),Z5536,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R Z6504 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,Z3715,(R Z7705 u104 104),Z264⟩,⟨(R u88 Z1122 88),(R (R Z5070 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1818,(R (R Z5702 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2673,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1267 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z5988,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2875 88),Z6953,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨Z1408,(R Z5398 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,Z7310,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,(R (R Z7484 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1009,(R (R Z4726 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u93 Z1592 93),Z5580,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R Z6572 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3761,(R Z7798 u104 104),(R u102 Z292 102)⟩,⟨Z1166,(R Z5108 u106 106),Z1166,Z1166⟩,⟨Z1834,Z5742,Z1834,Z1834⟩,⟨(R u62 Z2743 62),Z6811,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4030,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1323,Z5246,Z1323,Z1323⟩,⟨Z2209,(R Z6028 u64 64),Z2209,Z2209⟩,⟨(R u62 Z2963 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4395 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1440,Z5432,Z1440,Z1440⟩,⟨(R u109 Z2359 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R Z7387 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7517,(R u65 Z127 65)⟩,⟨Z1029,(R (R Z4796 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u88 Z1647 88),(R Z5632 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2578 49),Z6648,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z3811,Z331,Z331⟩,⟨Z1193,Z5132,Z1193,Z1193⟩,⟨(R Z1865 u104 104),(R Z5839 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2802,(R Z6858 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z555,(R (R Z4178 u60 60) u124 124),Z555,Z555⟩,⟨Z1353,(R Z5297 u106 106),Z1353,Z1353⟩,⟨Z2236,(R (R Z6176 u16 16) u80 80),Z2236,Z2236⟩,⟨(R Z3023 u60 60),(R Z7169 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),Z5460,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6350,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3357,(R (R Z7417 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,(R (R Z7451 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z936,(R (R Z4577 u60 60) u124 124),Z936,Z936⟩,⟨(R u29 Z1506 29),Z5515,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),(R Z6420 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3660,Z7557,(R Z193 u76 76)⟩,⟨Z1091,(R (R (R Z4886 u60 60) u106 106) u124 124),Z1091,Z1091⟩,⟨Z1765,(R (R Z5669 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2647,Z6757,Z2647,Z2647⟩⟩,⟨⟨Z380,Z3850,Z380,Z380⟩,⟨(R u88 Z1246 88),Z5178,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5960,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨Z2841,(R (R Z6939 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4250,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1390,Z5347,Z1390,Z1390⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6260,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R (R Z7470 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z986,(R (R Z4682 u60 60) u124 124),Z986,Z986⟩,⟨(R u29 Z1564 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6516,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,Z3722,(R Z7733 u104 104),Z276⟩,⟨(R u88 Z1132 88),Z5083,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1822,Z5711,Z1822,Z1822⟩,⟨(R Z2678 u124 124),(R (R Z6789 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z465,Z3880,Z465,Z465⟩,⟨(R u93 Z1287 93),Z5217,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z5996,Z2150,Z2150⟩,⟨(R Z2887 u104 104),(R Z6958 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z696,(R Z4342 u106 106),Z696,Z696⟩,⟨Z1412,Z5403,Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R (R Z6305 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z7316,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1017,Z4753,Z1017,Z1017⟩,⟨Z1604,(R (R Z5595 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2551 113),Z6588,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z302,Z3765,(R Z7826 u64 64),Z302⟩,⟨(R Z1171 u24 24),(R (R Z5112 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1838,(R (R Z5747 u60 60) u124 124),Z1838,Z1838⟩,⟨(R Z2757 u38 38),(R Z6831 u104 104),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,⟨Z1333,Z5257,Z1333,Z1333⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7085,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4410 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1460 u76 76),Z5438,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2385 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3323,(R (R Z7402 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7521 u64 64),Z141⟩,⟨(R u88 Z1033 88),(R (R Z4810 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5637 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3818,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1230 88),Z5138,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1870 u104 104),(R (R (R Z5844 u60 60) u106 106) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2811 u39 39),(R Z6868 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z560 u76 76),Z4194,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1357,Z5302,Z1357,Z1357⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨Z3041,(R (R Z7191 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z901,(R (R Z4502 u60 60) u124 124),Z901,Z901⟩,⟨(R u93 Z1488 93),(R Z5488 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2440,Z6362,Z2440,Z2440⟩,⟨Z3375,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38078 ok38078)
