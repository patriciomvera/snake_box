import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s31807 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008900880973979692) (lf 155653) (lf 155653)) (node (lf 62126769446957) (lf 810743595270570030) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288983) (lf 738675561106538518) (lf 6510288983) (lf 6510288983)) (node (lf 17114783987) (lf 6125057700878335901710) (lf 17114783987) (lf 17114783987))) (node (node (lf 11476770955) (lf 1008913531800387648) (lf 11476770955) (lf 11476770955)) (node (lf 4094074925) (lf 1080962874132250676) (lf 4094074925) (lf 4094074925)) (node (lf 15101272273) (lf 118757658394672) (lf 15101272273) (lf 15101272273)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163))) (node (node (lf 117658348609670) (lf 1080987068958376032) (lf 117658348609670) (lf 117658348609670)) (node (lf 1035945575395639430) (lf 1144026463994495052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1071975468972752984) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 7674737337554715590692) (lf 3473729) (lf 3473729))) (node (node (lf 7046750217) (lf 1080950779504345118) (lf 7046750217) (lf 7046750217)) (node (lf 62127843434573) (lf 698136016963354636) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1044936277747367944) (lf 1974385) (lf 1974385)) (node (lf 3211639) (lf 1062977062656868400) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1597579) (lf 918829986596020270) (lf 1597579) (lf 1597579)) (node (lf 103916265447573) (lf 95662746697774) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056413) (lf 1071941933532561430) (lf 2056413) (lf 2056413)) (node (lf 16443449529) (lf 101164599607310) (lf 16443449529) (lf 16443449529))) (node (node (lf 9961593097067773902854) (lf 117660831105096) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362592287) (lf 1008911876090298432) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 138002669437008) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 1062931982679670806) (lf 3408153) (lf 3408153))) (node (node (lf 156136825651212) (lf 1144052852273938499) (lf 156136825651212) (lf 156136825651212)) (node (lf 57729259970569) (lf 1144037459110920270) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 639585917098639368) (lf 1941613) (lf 1941613)) (node (lf 3375437) (lf 936839987327270950) (lf 3375437) (lf 3375437))) (node (node (lf 26941055131685) (lf 7895990184446622285868) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 9002902895471056437256) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506559) (lf 1044949475108126800) (lf 3506559) (lf 3506559)))) (node (node (node (lf 11074117765) (lf 107214463893556) (lf 11074117765) (lf 11074117765)) (node (lf 1396180759026647062) (lf 8855401021365870575662) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 8389369933) (lf 1071946881670430756) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703836) (lf 6124994653782087483412) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14026907785) (lf 1135019267223158860) (lf 14026907785) (lf 14026907785)) (node (lf 12953575609) (lf 8855401031261475225664) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 1062957274601717828) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 8781623039076013375510) (lf 3227941) (lf 3227941))) (node (node (lf 15101075615) (lf 9371729702649489375262) (lf 15101075615) (lf 15101075615)) (node (lf 59928820162629) (lf 698136016694919176) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 7305586267904576503816) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539287) (lf 7969930279830390702118) (lf 3539287) (lf 3539287))) (node (node (lf 1062944631225090188) (lf 8265006130714777223212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832672917) (lf 137998239137806) (lf 14832672917) (lf 14832672917)) (node (lf 7986913395) (lf 8707502790911056789516) (lf 7986913395) (lf 7986913395)) (node (lf 918821190502998046) (lf 8781623064364780814404) (lf 918821190502998046) (lf 918821190502998046)))) (node (node (node (lf 11208302727) (lf 1144013269854871604) (lf 11208302727) (lf 11208302727)) (node (lf 2056381) (lf 9371810779537410097204) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 8523751521) (lf 891794094777827348) (lf 8523751521) (lf 8523751521))) (node (node (lf 12147925139) (lf 138551552344142) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512599404548) (lf 131948912164936) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1071965573368102982) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 1062939679261065252) (lf 3391797) (lf 3391797))) (node (node (lf 1026919682631049378) (lf 9298023791147809767454) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707800064226900869260) (lf 891797947497889800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 8707610875103090622472) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178857) (lf 972885277557686320) (lf 3178857) (lf 3178857))) (node (node (lf 91277957943850287122169870) (lf 963864884029276204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511405016791359471638) (lf 747682760227078164) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549875) (lf 972878683977744396) (lf 16980549875) (lf 16980549875)) (node (lf 1144021518340046878) (lf 8781623070961850581072) (lf 1144021518340046878) (lf 1144021518340046878))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971124496269356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 434227) (lf 8855247898978539700270) (lf 434227) (lf 434227)) (node (lf 1777879) (lf 137998776008726) (lf 1777879) (lf 1777879)) (node (lf 16577781975) (lf 7305649321597894688782) (lf 16577781975) (lf 16577781975))) (node (node (lf 3020005387) (lf 1135012667535679552) (lf 3020005387) (lf 3020005387)) (node (lf 8389107757) (lf 8855401024664405458996) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 129752774836272) (lf 942181) (lf 942181)) (node (lf 3514795) (lf 9076536757075279380502) (lf 3514795) (lf 3514795))) (node (node (lf 5972877321) (lf 1135030264486920288) (lf 5972877321) (lf 5972877321)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1130534363923857512) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 9076689887159191650340) (lf 3178821) (lf 3178821))) (node (node (lf 7046832137) (lf 8855401012569777553438) (lf 7046832137) (lf 7046832137)) (node (lf 53331750395977) (lf 698140415009931276) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 7674728314962298044424) (lf 62129856946225) (lf 62129856946225)) (node (lf 3187075) (lf 891820490707484740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 1008901984982138926) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 1135002771931070510) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 90170355744804) (lf 2056415) (lf 2056415)) (node (lf 135256306548920) (lf 7674728318260832927758) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 11745222795) (lf 138549404860488) (lf 11745222795) (lf 11745222795)) (node (lf 1040447) (lf 918839882334961728) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 129754721378412) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 936849887629803542) (lf 3391773) (lf 3391773))) (node (node (lf 1288081172555022350) (lf 774706002158518302) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 57730333745161) (lf 8855446079352376918102) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722466349) (lf 8559928836122088685576) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 891813892429758502) (lf 3359055) (lf 3359055))) (node (node (lf 59926672416805) (lf 7084360466799689891884) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 1130531059214909452) (lf 1728659) (lf 1728659)) (node (lf 7583965233) (lf 8707800026287440527368) (lf 7583965233) (lf 7583965233)) (node (lf 131954482479139) (lf 1098997068683182168) (lf 131954482479139) (lf 131954482479139)))) (node (node (node (lf 13221798021) (lf 963869287243235380) (lf 13221798021) (lf 13221798021)) (node (lf 12886417588) (lf 9298167915131978907694) (lf 12886417588) (lf 12886417588)) (node (lf 15101305037) (lf 91269867372582) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 7674521155976508391444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1543675923) (lf 1144026463994478659) (lf 1543675923) (lf 1543675923)) (node (lf 581699) (lf 9298167925027583557696) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1130537660042870852) (lf 16443580645) (lf 16443580645)) (node (lf 3506473) (lf 7231871364596804927524) (lf 3506473) (lf 3506473))) (node (node (lf 319523) (lf 810734799580200990) (lf 319523) (lf 319523)) (node (lf 100344827939109294114947140) (lf 698140414741495816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 828752500516749320) (lf 139104127590605) (lf 139104127590605)) (node (lf 3473755) (lf 8781623047872106397734) (lf 3473755) (lf 3473755))) (node (node (lf 1433647) (lf 918828887084433452) (lf 1433647) (lf 1433647)) (node (lf 1098997070428668052) (lf 891797947900542990) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880275) (lf 738667307924226060) (lf 16577880275) (lf 16577880275)) (node (lf 963857187447791646) (lf 8560226107782356140102) (lf 963857187447791646) (lf 963857187447791646)))) (node (node (node (lf 13355835527) (lf 918839888039215168) (lf 13355835527) (lf 13355835527)) (node (lf 2056383) (lf 1008905279020531764) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1130534359494672422) (lf 15101321431) (lf 15101321431)) (node (lf 8389533761) (lf 1098959680723877908) (lf 8389533761) (lf 8389533761))) (node (node (lf 2080563219) (lf 1008923977362178134) (lf 2080563219) (lf 2080563219)) (node (lf 1630279) (lf 1080981565829988424) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 1130522267685158992) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 882806693040783396) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 963857187447832606) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 972862740790706184) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203907735787) (lf 882780298319101960) (lf 140203907735787) (lf 140203907735787)) (node (lf 3178861) (lf 972886377069330480) (lf 3178861) (lf 3178861))) (node (node (lf 1071961176664260774) (lf 1144008871808450604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 101165002874900) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 7969930265536739541004) (lf 16980549813) (lf 16980549813)) (node (lf 810742501865848876) (lf 9076861048134287851600) (lf 810742501865848876) (lf 810742501865848876))))) (node (node (node (node (lf 1335429) (lf 1144008874291871788) (lf 1335429) (lf 1335429)) (node (lf 1089970077883973778) (lf 7527136368864564609070) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761939) (lf 1130511268676403222) (lf 761939) (lf 761939)) (node (lf 16577896681) (lf 8781388847497343172622) (lf 16577896681) (lf 16577896681))) (node (node (lf 13758472331) (lf 1144021520621748288) (lf 13758472331) (lf 13758472331)) (node (lf 16980123837) (lf 9298167918430513791028) (lf 16980123837) (lf 16980123837)) (node (lf 876611) (lf 134150821412912) (lf 876611) (lf 876611)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 153937533648904) (lf 1135039058432458864) (lf 153937533648904) (lf 153937533648904)) (node (lf 57730333745223) (lf 9372026965513663807564) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 1071986464089030764) (lf 1925227) (lf 1925227)) (node (lf 3293509) (lf 9002947946860493013028) (lf 3293509) (lf 3293509))) (node (node (lf 3154485291) (lf 9298167906335885885470) (lf 3154485291) (lf 3154485291)) (node (lf 12396716465226540220488) (lf 1130494775330652172) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211025) (lf 8781532959386884407304) (lf 7584211025) (lf 7584211025)) (node (lf 3416479) (lf 1062957276547874884) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 1080959575597277230) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 9298077843139431333934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 7969885230639977381902) (lf 1024123) (lf 1024123))) (node (node (lf 783713206178758790) (lf 139651063988296) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953575599) (lf 9298077853035035983936) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 891820486613844036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 1098979474215436310) (lf 3522845) (lf 3522845))) (node (node (lf 10671546511) (lf 8855211861385427648542) (lf 10671546511) (lf 10671546511)) (node (lf 1663051) (lf 9372026971011221946454) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 828743704423596040) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178833) (lf 1062950678270148646) (lf 3178833) (lf 3178833))) (node (node (lf 90673421238059478307651596) (lf 8264952087519248678956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564352149) (lf 1130534357749841932) (lf 14564352149) (lf 14564352149)) (node (lf 132507057856721) (lf 8781623031379431981064) (lf 132507057856721) (lf 132507057856721)) (node (lf 810737553727979550) (lf 8560181070686570725444) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 4764803079) (lf 1008905279020490804) (lf 4764803079) (lf 4764803079)) (node (lf 516139) (lf 9372080992216517935150) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1130511269750145062) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 7231862348601457147924) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013723795) (lf 117660831105102) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 9372081002112122585152) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1130517868967493702) (lf 15906676933) (lf 15906676933)) (node (lf 3440943) (lf 8560036937906308562980) (lf 3440943) (lf 3440943))) (node (node (lf 1466531) (lf 9297969747952281223198) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 747682759421771784) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 7969732104954111623176) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408225) (lf 114361557975088) (lf 3408225) (lf 3408225))) (node (node (lf 26941189316623) (lf 1080958476085690412) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 1044920335231418382) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 8560027917512914272268) (lf 2007157) (lf 2007157)) (node (lf 1008913529518686238) (lf 8707836089169320017990) (lf 1008913529518686238) (lf 1008913529518686238)))) (node (node (node (lf 7305658333200028598407) (lf 105558351306816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400987) (lf 918833285265195060) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 12349300784) (lf 14967038111) (lf 14967038111)) (node (lf 1729451534465237056) (lf 7674737328758622568468) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 712727) (lf 1135024764781297750) (lf 712727) (lf 712727)) (node (lf 98531217785703672605851654) (lf 1135030259721961544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 1130533262801600592) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 1044936279626416164) (lf 3522871) (lf 3522871))) (node (node (lf 126455515504802) (lf 1144001175227007006) (lf 126455515504802) (lf 126455515504802)) (node (lf 100949364644900102929465414) (lf 1062934733338279944) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 1044909887320358920) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162479) (lf 972891874627551280) (lf 3162479) (lf 3162479))) (node (node (lf 3288719405) (lf 9371909854331165917228) (lf 3288719405) (lf 3288719405)) (node (lf 9076798002144061571270) (lf 1130512368053829652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 8707836057283482812428) (lf 16980549861) (lf 16980549861)) (node (lf 107213927022636) (lf 9076861052532334362712) (lf 107213927022636) (lf 107213927022636))))) (node (node (node (node (lf 1335431) (lf 810743594935025710) (lf 1335431) (lf 1335431)) (node (lf 11363464594523139899412) (lf 8855301942174068244526) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12765696389844770111562) (lf 1130517865746268182) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16577798329) (lf 828753600431046670) (lf 16577798329) (lf 16577798329))) (node (node (lf 918828891447050372) (lf 10939383880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1135012671898681516) (lf 9372080995515052818484) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990885) (lf 138001864130628) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 101165136478230) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 1144046255204073539) (lf 1269899) (lf 1269899)) (node (lf 57729796874309) (lf 1135024762163740750) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 7969624018563054534664) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 9076770951952484466724) (lf 3227975) (lf 3227975))) (node (node (lf 11745452171) (lf 9372080983420424912926) (lf 11745452171) (lf 11745452171)) (node (lf 15101206733) (lf 138001058463756) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695761) (lf 7969885227341442498568) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359103) (lf 1044943977549987910) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000343173) (lf 1144009971319988270) (lf 10000343173) (lf 10000343173)) (node (lf 7986274327) (lf 1080959575597367342) (lf 7986274327) (lf 7986274327)) (node (lf 1810525) (lf 1044925283906158628) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 8781587005880947834894) (lf 2056435) (lf 2056435))) (node (node (lf 1171593) (lf 1008918473160097859) (lf 1171593) (lf 1171593)) (node (lf 17114325167) (lf 1080969471202017344) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 972885282054144068) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 8560181045397803286550) (lf 3473695) (lf 3473695))) (node (node (lf 14966841503) (lf 783713201815928862) (lf 14966841503) (lf 14966841503)) (node (lf 13758980235) (lf 9372081019704308629600) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 6124994647185017716744) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408215) (lf 8560172046994641551398) (lf 3408215) (lf 3408215))) (node (node (lf 130304812884133) (lf 864785691287486508) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443449541) (lf 738675560569667598) (lf 16443449541) (lf 16443449541)) (node (lf 132507124990160) (lf 8781695088973470040072) (lf 132507124990160) (lf 132507124990160)) (node (lf 864777994370547742) (lf 8560226106682844512324) (lf 864777994370547742) (lf 864777994370547742)))) (node (node (node (lf 4764917767) (lf 1080971125033140276) (lf 4764917767) (lf 4764917767)) (node (lf 1564861) (lf 7896071253637961613364) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 936839992360697894) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 828753600833699860) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 172051) (lf 131948912164931) (lf 172051) (lf 172051)) (node (lf 11953940561512800755778) (lf 1080976068271767624) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15369543845) (lf 1044943973456347206) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 891802890870849572) (lf 3211569) (lf 3211569))) (node (node (lf 99517413499013) (lf 864777995108745246) (lf 99517413499013) (lf 99517413499013)) (node (lf 121509793800333) (lf 101165472743432) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 7231871349203642138632) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3514795) (lf 130854232637488) (lf 3514795) (lf 3514795))) (node (node (lf 61026049777679) (lf 7896125292435443646508) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 1071941932995690510) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675407238955302964) (lf 936825693676109836) (lf 1675407238955302964) (lf 1675407238955302964)) (node (lf 1134993975838007326) (lf 8781713137456840015942) (lf 1134993975838007326) (lf 1134993975838007326)))) (node (node (node (lf 598025) (lf 963877535526600768) (lf 598025) (lf 598025)) (node (lf 4362575925) (lf 9298077846437966217268) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 108862053597232) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 6125057705276382412822) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 1144031961552699459) (lf 86871553228934) (lf 86871553228934)) (node (lf 126458200121538) (lf 1144052852273938504) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040911047) (lf 1130538760359821392) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 7674728330355460833316) (lf 3522875) (lf 3522875))) (node (node (lf 2617548809) (lf 9298077834343338311710) (lf 2617548809) (lf 2617548809)) (node (lf 100949364644899552838074382) (lf 1098963530357309448) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317913796782) (lf 882806691161735176) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3482023) (lf 1044953867785797680) (lf 3482023) (lf 3482023))) (node (node (lf 7583703087) (lf 9298239971626505338924) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061472918) (lf 1062934734143586324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 6051207674188580175886) (lf 2023543) (lf 2023543)) (node (lf 94568939372588) (lf 9076897092324469669996) (lf 94568939372588) (lf 94568939372588)))))) (node (node (node (node (node (lf 286725) (lf 1008913530458210348) (lf 286725) (lf 286725)) (node (lf 7583834161) (lf 810743595673223214) (lf 7583834161) (lf 7583834161)) (node (lf 5973401673) (lf 747682760361295894) (lf 5973401673) (lf 5973401673)) (node (lf 16577880279) (lf 738668407435853838) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 1080969474624847936) (lf 13624270987) (lf 13624270987)) (node (lf 499765) (lf 1135006070466002996) (lf 499765) (lf 499765)) (node (lf 1013431976714764496) (lf 138003205521456) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935))) (node (node (lf 963857191810515078) (lf 1135030259721961507) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 44535120453701) (lf 8855401037858544992332) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1062977065811017832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 7969885242734605287460) (lf 3506497) (lf 3506497))) (node (node (lf 3288637449) (lf 1134993975838097438) (lf 3288637449) (lf 3288637449)) (node (lf 53331750412361) (lf 1130481581190922252) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1062950676256882696) (lf 62129856946281) (lf 62129856946281)) (node (lf 3252619) (lf 1071984262045827120) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 918841538044854318) (lf 1335443) (lf 1335443)) (node (lf 101716973625493) (lf 963865983540854830) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 1130534358420930582) (lf 1810587) (lf 1810587)) (node (lf 15638143161) (lf 936826793187737614) (lf 15638143161) (lf 15638143161))) (node (node (lf 9961593105863866925062) (lf 123158389325896) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8523358271) (lf 1080969471201968192) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 118759605100632) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 1071939182068629526) (lf 3424537) (lf 3424537))) (node (node (lf 1279072875734794252) (lf 1144052856904466556) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 57730333810761) (lf 1135039055815114830) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792478797) (lf 7231763262812585050120) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391821) (lf 972868784883105830) (lf 3391821) (lf 3391821))) (node (node (lf 26941055131661) (lf 8264925065921484406828) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 936833944040112140) (lf 5839151123) (lf 5839151123)) (node (lf 7584161873) (lf 9076689871766028861448) (lf 7584161873) (lf 7584161873)) (node (lf 3539327) (lf 1062963873617641552) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 918833285130903604) (lf 13221601413) (lf 13221601413)) (node (lf 1396180759831953430) (lf 9298122879135705120814) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 761933) (lf 1130534359360454692) (lf 761933) (lf 761933)) (node (lf 1139548161054703804) (lf 675621311187435540) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1712269) (lf 1135019264605519939) (lf 1712269) (lf 1712269)) (node (lf 12953559225) (lf 9298122889031309770816) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 1130533261996294212) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 9076861016248450646038) (lf 3309861) (lf 3309861))) (node (node (lf 1843393) (lf 7084360459103108497438) (lf 1843393) (lf 1843393)) (node (lf 44535388872717) (lf 1130481580922486792) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 7674521149379438624776) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359067) (lf 8560226090190170095654) (lf 3359067) (lf 3359067))) (node (node (lf 1062952877763674252) (lf 8855301941074556616748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269854691524) (lf 101165472792590) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852679251) (lf 6051207673089068548108) (lf 7852679251) (lf 7852679251)) (node (lf 86866653634590) (lf 8707908145663846449220) (lf 86866653634590) (lf 86866653634590)))) (node (node (node (lf 13355786375) (lf 1144021519816441908) (lf 13355786375) (lf 13355786375)) (node (lf 1564851) (lf 918833285130944564) (lf 1564851) (lf 1564851)) (node (lf 8523604047) (lf 1062940781927301158) (lf 8523604047) (lf 8523604047)) (node (lf 8523751489) (lf 972858889278455828) (lf 8523751489) (lf 8523751489))) (node (node (lf 12147925125) (lf 139646433083459) (lf 12147925125) (lf 12147925125)) (node (lf 15369609413) (lf 138546787237960) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 1130534361642156102) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 1071946878650023972) (lf 3424565) (lf 3424565))) (node (node (lf 1026915284114751620) (lf 9371810767442782191646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 1130512367248523272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438094895) (lf 8781397851398063046664) (lf 69826438094895) (lf 69826438094895)) (node (lf 3211625) (lf 1044942872669356080) (lf 3211625) (lf 3211625))) (node (node (lf 91277957943850287122137102) (lf 1008900880974069804) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215052822) (lf 85222083657748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576181) (lf 1062950676525318156) (lf 139104664576181) (lf 139104664576181)) (node (lf 783720896249823267) (lf 8707908152260916215888) (lf 783720896249823267) (lf 783720896249823267))))) (node (node (node (node (lf 1106053) (lf 1135001675037114412) (lf 1106053) (lf 1106053)) (node (lf 3557187603) (lf 9297969756748374245422) (lf 3557187603) (lf 3557187603)) (node (lf 15101272279) (lf 101165472858134) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421719) (lf 7674584203072756809742) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5167751181) (lf 1135014321366990912) (lf 5167751181) (lf 5167751181)) (node (lf 1024061) (lf 9298122882434240004148) (lf 1024061) (lf 1024061)) (node (lf 827427) (lf 138004547862576) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 747680004737122326) (lf 3547567) (lf 3547567))) (node (node (lf 5972860937) (lf 1144037461594194016) (lf 5972860937) (lf 5972860937)) (node (lf 48933703852103) (lf 9298167931624653324364) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145191) (lf 1099005862830047336) (lf 16175145191) (lf 16175145191)) (node (lf 3195205) (lf 7969930278730879074340) (lf 3195205) (lf 3195205))) (node (node (lf 1333122666856742920) (lf 9298122870339612098590) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 62127843418185) (lf 738675560435449868) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211049) (lf 7969876220142187741192) (lf 7584211049) (lf 7584211049)) (node (lf 3219847) (lf 936856486981271620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 1008901980485607470) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 1144009971320029230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 137999715532836) (lf 1826971) (lf 1826971)) (node (lf 1108019664322756792) (lf 7969876223440722624526) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10671480967) (lf 138546787188803) (lf 10671480967) (lf 10671480967)) (node (lf 4228243487) (lf 7896125303430559924288) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 130854233006190) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 972878684648833046) (lf 3440925) (lf 3440925))) (node (node (lf 1288081174635470870) (lf 7527046288075924013086) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 99135164195684672269221896) (lf 9298167937122211463254) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 8781289765007005958152) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408207) (lf 936849888703545382) (lf 3408207) (lf 3408207))) (node (node (lf 59926672416781) (lf 810742495758942252) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 1062934733606715404) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 9002947931467330224136) (lf 132507192107241) (lf 132507192107241)) (node (lf 774708756708950046) (lf 1108015263054217324) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 1105927) (lf 963869282075697204) (lf 1105927) (lf 1105927)) (node (lf 499763) (lf 9371954891426951331886) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 137999849750566) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 7969669061156398088212) (lf 2089087) (lf 2089087))) (node (node (lf 10109185075051545919507) (lf 1144026468625399884) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 614467) (lf 9371954901322555981888) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1107993270875504708) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 7896017198347805163550) (lf 1351843) (lf 1351843)) (node (lf 100344237589254090412032012) (lf 1130485978969063432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 7231862342004387381256) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539291) (lf 9076861025044543668262) (lf 3539291) (lf 3539291))) (node (node (lf 26941189349415) (lf 94563235069996) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269451923604) (lf 1130512367651176462) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880243) (lf 828752500785184780) (lf 16577880243) (lf 16577880243)) (node (lf 963877533244899358) (lf 8707800060372300988486) (lf 963877533244899358) (lf 963877533244899358)))) (node (node (node (lf 11208417415) (lf 918839882200670272) (lf 11208417415) (lf 11208417415)) (node (lf 1466539) (lf 1080962874132201524) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130537658029604902) (lf 17114603743) (lf 17114603743)) (node (lf 8389402689) (lf 972878684514615316) (lf 8389402689) (lf 8389402689))) (node (node (lf 5838659603) (lf 1080981569252753494) (lf 5838659603) (lf 5838659603)) (node (lf 47834058006599) (lf 1135024762163740744) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 891813892295540772) (lf 3424567) (lf 3424567))) (node (node (lf 385063) (lf 1008893184392626206) (lf 385063) (lf 385063)) (node (lf 44535523106831) (lf 1130522262853320712) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090799) (lf 891787497708060680) (lf 132507192090799) (lf 132507192090799)) (node (lf 3244397) (lf 1044943972181000240) (lf 3244397) (lf 3244397))) (node (node (lf 1071952929991475342) (lf 8265105209906579554348) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 138001058529300) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007269) (lf 8707800028486463782924) (lf 2007269) (lf 2007269)) (node (lf 864785697394393132) (lf 8707908156658962727000) (lf 864785697394393132) (lf 864785697394393132))))) (node (node (node (node (lf 1597573) (lf 1144008871808360492) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 864786791201767470) (lf 1482805) (lf 1482805)) (node (lf 1007709) (lf 891797948437413910) (lf 1007709) (lf 1007709)) (node (lf 16577896665) (lf 9002749776382260445198) (lf 16577896665) (lf 16577896665))) (node (node (lf 11610988677) (lf 112155286896675) (lf 11610988677) (lf 11610988677)) (node (lf 12685058221) (lf 9371954894725486215220) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 135250333057072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 153937533632520) (lf 1135039055815114819) (lf 153937533632520) (lf 153937533632520)) (node (lf 48933166964745) (lf 9372081008709192351820) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 9076734923155465437220) (lf 3342661) (lf 3342661))) (node (node (lf 11745468587) (lf 9371954882630858309662) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078771788) (lf 85221546786828) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584210993) (lf 9002893888271801679880) (lf 7584210993) (lf 7584210993)) (node (lf 3473789) (lf 1098986073566904388) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 1135002774548742190) (lf 4630683653) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 891802894427799588) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 8560181040999756775438) (lf 1040507) (lf 1040507))) (node (node (lf 9597722761) (lf 112163272900684) (lf 9597722761) (lf 9597722761)) (node (lf 12953575583) (lf 9371864829330008408128) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 7674728322658879438870) (lf 3359007) (lf 3359007))) (node (node (lf 12819095703) (lf 9297933719155262193694) (lf 12819095703) (lf 12819095703)) (node (lf 5302231115) (lf 9372081014206750490710) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 7231790284410349322248) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211601) (lf 7305793449980110340134) (lf 3211601) (lf 3211601))) (node (node (lf 90673421238057828838834188) (lf 8855247897879028072492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443400389) (lf 1130537656284774412) (lf 16443400389) (lf 16443400389)) (node (lf 1085498367919587536) (lf 9002983960264349253640) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 810734798842003486) (lf 8707755023276515573828) (lf 810734798842003486) (lf 810734798842003486)))) (node (node (node (lf 1543626759) (lf 1008913530995081268) (lf 1543626759) (lf 1543626759)) (node (lf 417835) (lf 864790089333997620) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 891803996086911014) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 7305649324896429572116) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14161207443) (lf 123156241842254) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 112155421147208) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 972886381565771846) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 8707610890496253411364) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 9371756724247253647390) (lf 1351717) (lf 1351717)) (node (lf 130305886871693) (lf 1130494775062216712) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 8560027915313891016712) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3440993) (lf 118759604551728) (lf 3440993) (lf 3440993))) (node (node (lf 61026184060967) (lf 1135001672419442732) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 1130531059349127182) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955417700) (lf 747674507178983436) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 1080953531370700830) (lf 8781623065464292442182) (lf 1080953531370700830) (lf 1080953531370700830)))) (node (node (node (lf 1122313) (lf 107215269249088) (lf 1122313) (lf 1122313)) (node (lf 2056363) (lf 7896125296833490157620) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 16845832240) (lf 17114587295) (lf 17114587295)) (node (lf 1729451534465105984) (lf 8560181044298291658772) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 5838725143) (lf 1135024762163740739) (lf 5838725143) (lf 5838725143)) (node (lf 98531217821732469624815622) (lf 1144037459110920264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1071971070926241872) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 1062950678135930916) (lf 3359035) (lf 3359035))) (node (node (lf 126455045701766) (lf 7896125284738862252062) (lf 126455045701766) (lf 126455045701766)) (node (lf 100948774286038799349235726) (lf 1130533257969762312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485231) (lf 1062924286098276360) (lf 140203773485231) (lf 140203773485231)) (node (lf 3244399) (lf 1044949469739221040) (lf 3244399) (lf 3244399))) (node (node (lf 35737416622125) (lf 8855446056262632734764) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191327264458147414166) (lf 936833944576983060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461493) (lf 8781713105571002810380) (lf 139104664461493) (lf 139104664461493)) (node (lf 918828887084204067) (lf 8781713156148537688168) (lf 918828887084204067) (lf 918828887084204067))))) (node (node (node (node (lf 1597575) (lf 864786796906020910) (lf 1597575) (lf 1597575)) (node (lf 11363716799950764785684) (lf 9298023799943902789678) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827037) (lf 1044920335768289302) (lf 1827037) (lf 1827037)) (node (lf 16577667257) (lf 7674593210272011567118) (lf 16577667257) (lf 16577667257))) (node (node (lf 1171471) (lf 5235081283) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 918839882200711232) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 108864000450630) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 891795194289455126) (lf 3293455) (lf 3293455))) (node (node (lf 156134677839884) (lf 1144046259834699888) (lf 156134677839884) (lf 156134677839884)) (node (lf 44535120437257) (lf 1144031961552699470) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 8559919828922833928200) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 9076843009546522525732) (lf 3293511) (lf 3293511))) (node (node (lf 15772016811) (lf 783720897994670124) (lf 15772016811) (lf 15772016811)) (node (lf 16174948557) (lf 882790748511567884) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695729) (lf 8560181037701221892104) (lf 62129722695729) (lf 62129722695729)) (node (lf 3383707) (lf 1062958376059502662) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 864790095440904244) (lf 11074084997) (lf 11074084997)) (node (lf 1396149972701069334) (lf 1135002771931119662) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 6510321741) (lf 1130531060825522212) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 8560262105793049591822) (lf 2056427) (lf 2056427))) (node (node (lf 14026924169) (lf 1008918479804039244) (lf 14026924169) (lf 14026924169)) (node (lf 17114325151) (lf 1135012667535769664) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 1130522266879852612) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 7969930271034297679894) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140077751713934) (lf 8264925058224903012382) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772246155) (lf 9372081028500401651824) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 675614714117668872) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424599) (lf 7674737338654227218470) (lf 3424599) (lf 3424599))) (node (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564237461) (lf 747682759824424974) (lf 14564237461) (lf 14564237461)) (node (lf 132507124957392) (lf 8781713103371979554824) (lf 132507124957392) (lf 132507124957392)) (node (lf 878307491057238046) (lf 8707800059272789360708) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 1548467) (lf 8265006135112823734324) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 1130517866820010022) (lf 6510338079) (lf 6510338079)) (node (lf 8523849841) (lf 7231871355800711905300) (lf 8523849841) (lf 8523849841))) (node (node (lf 3556941843) (lf 131954482479182) (lf 3556941843) (lf 3556941843)) (node (lf 11953832472922519257092) (lf 1135019264605519944) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 1130531063107223622) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 936838887815643172) (lf 3244337) (lf 3244337))) (node (node (lf 125906229502117) (lf 7896071241543333707806) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 138001058430984) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 135252279214128) (lf 3539297) (lf 3539297))) (node (node (lf 91276186993368266130636814) (lf 8265060173910305767468) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151174) (lf 1130534357884059662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549875) (lf 972854491231944716) (lf 16980549875) (lf 16980549875)) (node (lf 1135014319085289502) (lf 9076861042636729712710) (lf 1135014319085289502) (lf 1135014319085289502)))) (node (node (node (lf 9195012228) (lf 1008911876090232867) (lf 9195012228) (lf 9195012228)) (node (lf 4362575917) (lf 9371864822732938641460) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 138001997414448) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 738672805482364950) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1144031966183538774) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117661100425350) (lf 1008918473160114252) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040911015) (lf 1044953871208480856) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 7969876235535350530084) (lf 3375425) (lf 3375425))) (node (node (lf 7046750245) (lf 9371864810638310735902) (lf 7046750245) (lf 7046750245)) (node (lf 1712209) (lf 1130537656016338952) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374702) (lf 891813890416492552) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3195253) (lf 1062968266563715120) (lf 3195253) (lf 3195253))) (node (node (lf 62126769446959) (lf 9372026947921477763116) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 1130533258775068692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 6124994650483552600078) (lf 7986896983) (lf 7986896983)) (lf 107213927071788))))) (node (node (node (node (node (lf 90119) (lf 1080958479508570156) (lf 90119) (lf 90119)) (node (lf 11216124835161333678124) (lf 7896017207143898185774) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510288969) (lf 1130494776001740822) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 828752500919402510) (lf 17114783975) (lf 17114783975))) (node (node (lf 7453250302387237781643) (lf 1080969471201927232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389107765) (lf 1144013269854961716) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 127553751547952) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 7969732112650693017622) (lf 3449251) (lf 3449251))) (node (node (lf 1543675913) (lf 1135030262339436640) (lf 1543675913) (lf 1543675913)) (node (lf 48933166964805) (lf 9298122895628379537484) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 8560181053094384680996) (lf 3522881) (lf 3522881))) (node (node (lf 7046832165) (lf 1144001175227056158) (lf 7046832165) (lf 7046832165)) (node (lf 62127843434569) (lf 698139315498287116) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211053) (lf 1098979473275912200) (lf 7584211053) (lf 7584211053)) (node (lf 3309943) (lf 1071986461069115440) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1597587) (lf 95668451000366) (lf 1597587) (lf 1597587)) (node (lf 134702591025317) (lf 1008901980485648430) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 135256306680024) (lf 972855590743572494) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 9961593105864873598982) (lf 131948912115779) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516143) (lf 1135012667535720512) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 127555698122856) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 1107967979624464406) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 6420241643651337650206) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 1144046255204073550) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 7305550239107557474312) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457357) (lf 1044926379994775590) (lf 3457357) (lf 3457357))) (node (node (lf 24741897609229) (lf 8855220876281263800364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761491) (lf 1130517865075179532) (lf 1761491) (lf 1761491)) (node (lf 7584161841) (lf 7969930263337716285448) (lf 7584161841) (lf 7584161841)) (node (lf 3178881) (lf 1044953873154637912) (lf 3178881) (lf 3178881)))) (node (node (node (lf 11074183301) (lf 98961281540148) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544167936022) (lf 9371909855430677545006) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1024093) (lf 1107975678689460260) (lf 1024093) (lf 1024093)) (node (lf 1139548161054572732) (lf 828744804740546580) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1712265) (lf 1135019269370642508) (lf 1712265) (lf 1712265)) (node (lf 106115624304824) (lf 9371909865326282195008) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 1071964473856475204) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 747687701318516772) (lf 3326245) (lf 3326245))) (node (node (lf 15033958558) (lf 810734799177547806) (lf 15033958558) (lf 15033958558)) (node (lf 59928820162573) (lf 698139315229851656) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 7969669054559328321544) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391835) (lf 8781587019075087368230) (lf 3391835) (lf 3391835))) (node (node (lf 8707709974640019669132) (lf 9298023798844391161900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990910679371776148) (lf 882790748645785614) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577896691) (lf 828744804203675660) (lf 16577896691) (lf 16577896691)) (node (lf 107212987547678) (lf 9076861041537218084932) (lf 107212987547678) (lf 107212987547678)))) (node (node (node (lf 10134610055) (lf 105557948653632) (lf 10134610055) (lf 10134610055)) (node (lf 1564843) (lf 98961281581108) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 1130533259983028262) (lf 6375989279) (lf 6375989279)) (node (lf 8523620417) (lf 1044916484390125588) (lf 8523620417) (lf 8523620417))) (node (node (lf 98966046916740) (lf 139651063988302) (lf 98966046916740) (lf 98966046916740)) (node (lf 13758931077) (lf 139646433083464) (lf 13758931077) (lf 13758931077)) (node (lf 7986864231) (lf 1130537660177088582) (lf 7986864231) (lf 7986864231)) (node (lf 3506485) (lf 1098968476816900132) (lf 3506485) (lf 3506485))) (node (node (lf 1026919682161262724) (lf 918821190503039006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 936833943771676680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567834670) (lf 9002758780282980319240) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3228009) (lf 1062957271447273520) (lf 3228009) (lf 3228009))) (node (node (lf 131403384938639) (lf 1080958476085739564) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038389123694614) (lf 81372115238932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 7969876222341210996748) (lf 16980549861) (lf 16980549861)) (node (lf 783720904101576748) (lf 8781695128555888640080) (lf 783720904101576748) (lf 783720904101576748))))) (node (node (node (node (lf 1138821) (lf 1135001672419401772) (lf 1138821) (lf 1138821)) (node (lf 12148170899) (lf 9371756733043346669614) (lf 12148170899) (lf 12148170899)) (node (lf 1843417) (lf 138001058545686) (lf 1843417) (lf 1843417)) (node (lf 140204310323415) (lf 7969732108252646506510) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9887797121270128132100) (lf 1144019869408149568) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953559221) (lf 9371909858729212428340) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 130852286480432) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))) (node (node (lf 153933104447496) (lf 1144037459110920259) (lf 153933104447496) (lf 153933104447496)) (node (lf 57729796874311) (lf 9371954907919625748556) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175145189) (lf 1130537662458789992) (lf 16175145189) (lf 16175145189)) (node (lf 3227973) (lf 8560226089090658467876) (lf 3227973) (lf 3227973))) (node (node (lf 1333122667527847944) (lf 9371909846634584522782) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 62128917192781) (lf 1130493675819008012) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8560172030501967134728) (lf 62129856913489) (lf 62129856913489)) (node (lf 3375485) (lf 972885284000301124) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630585349) (lf 1008913530592428078) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 918829986730311726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 101166076878884) (lf 1728715) (lf 1728715)) (node (lf 135255501242552) (lf 8560172033800502018062) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 11745222791) (lf 138551552344136) (lf 11745222791) (lf 11745222791)) (node (lf 8523341871) (lf 8265060184905422045248) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 138004682702958) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1062950677196406806) (lf 3473693) (lf 3473693))) (node (node (lf 1288081174635470862) (lf 7895981169550786134046) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 99135754491495030974873608) (lf 9371954913417183887446) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 110016382146554406048989228) (lf 6124985639985762959368) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457359) (lf 972878685722574886) (lf 3457359) (lf 3457359))) (node (node (lf 59926403915789) (lf 7527082324569524437036) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1130533258238197772) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 8560262102494514708488) (lf 132507192107217) (lf 132507192107217)) (node (lf 878296495940796446) (lf 7674737355146901635140) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 1543577607) (lf 963877534721294388) (lf 1543577607) (lf 1543577607)) (node (lf 499755) (lf 9298239972726016966702) (lf 499755) (lf 499755)) (node (lf 1810637) (lf 101166211096614) (lf 1810637) (lf 1810637)) (node (lf 8523800687) (lf 738671705970737172) (lf 8523800687) (lf 8523800687))) (node (node (lf 10134659219) (lf 117658683621454) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 9298239982621621616704) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130538759554515012) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 7674593222366639472676) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 8264952079822667284510) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 738675560167014408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 7305649318299359805448) (lf 139104127393965) (lf 139104127393965)) (node (lf 3318163) (lf 107764488110128) (lf 3318163) (lf 3318163))) (node (node (lf 26941189349391) (lf 963864884029227052) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269854576788) (lf 936833944174329870) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16309182643) (lf 7305649320498383061004) (lf 16309182643) (lf 16309182643)) (node (lf 1008895937332641822) (lf 8781587036667273412678) (lf 1008895937332641822) (lf 1008895937332641822)))) (node (node (node (lf 13355901063) (lf 918841539252813888) (lf 13355901063) (lf 13355901063)) (node (lf 1466523) (lf 1135006070465953844) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 1107976778201088038) (lf 15101321375) (lf 15101321375)) (node (lf 7584096321) (lf 1107986673335975956) (lf 7584096321) (lf 7584096321))) (node (node (lf 253975) (lf 1080981565829988419) (lf 253975) (lf 253975)) (node (lf 98531217821735768226848834) (lf 1144031961552699464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663)) (node (lf 3473719) (lf 936849888569327652) (lf 3473719) (lf 3473719))) (node (node (lf 127005338427527) (lf 1080950779504295966) (lf 127005338427527) (lf 127005338427527)) (node (lf 61028331806735) (lf 1044920334828765192) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 936823494652854280) (lf 140203907735783) (lf 140203907735783)) (node (lf 3309933) (lf 1062958370958917680) (lf 3309933) (lf 3309933))) (node (node (lf 1071961176664260750) (lf 8855401020266358947884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804653068487) (lf 882790749048438804) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547829) (lf 8781587004781436207116) (lf 16443547829) (lf 16443547829)) (node (lf 864785690951942188) (lf 8781695132953935151192) (lf 864785690951942188) (lf 864785690951942188))))) (node (node (node (node (lf 1138823) (lf 1144021519279570988) (lf 1138823) (lf 1138823)) (node (lf 64324987412517) (lf 7896071250339426730030) (lf 64324987412517) (lf 64324987412517)) (node (lf 778323) (lf 1130512368188047382) (lf 778323) (lf 778323)) (node (lf 16577896633) (lf 9076536752677232869390) (lf 16577896633) (lf 16577896633))) (node (node (lf 13758472325) (lf 112155286896707) (lf 13758472325) (lf 13758472325)) (node (lf 16980091061) (lf 9298239976024551850036) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 138005219033136) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 8781397859094644441110) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 1135039060579942512) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 1008923970718318670) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1130537662861443182) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 8560262117887677497380) (lf 3162439) (lf 3162439))) (node (node (lf 11611234443) (lf 9298239963929923944478) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078771784) (lf 137998104920076) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856716849) (lf 9076680864566774104072) (lf 62129856716849) (lf 62129856716849)) (node (lf 3506557) (lf 936857586492899398) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 1135002771931029550) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424645268) (lf 963865983540903982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1663131) (lf 1130512369127571492) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 7969930266636251168782) (lf 2072827) (lf 2072827))) (node (node (lf 1171597) (lf 963882476215304259) (lf 1171597) (lf 1171597)) (node (lf 17114341567) (lf 963875879145553984) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 936856485035114564) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 7674737329858134196246) (lf 3408159) (lf 3408159))) (node (node (lf 14966579351) (lf 9371720695450234617886) (lf 14966579351) (lf 14966579351)) (node (lf 5302214667) (lf 9298240000213807661152) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873069) (lf 7305577260705321746440) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244369) (lf 7674728331454972461094) (lf 3244369) (lf 3244369))) (node (node (lf 130303739125925) (lf 9297969755648862617644) (lf 130303739125925) (lf 130303739125925)) (node (lf 14161584277) (lf 1130538755796418572) (lf 14161584277) (lf 14161584277)) (node (lf 132507124990184) (lf 9076770936559321677832) (lf 132507124990184) (lf 132507124990184)) (node (lf 878300893987373086) (lf 8781541999571487998020) (lf 878300893987373086) (lf 878300893987373086)))) (node (node (node (lf 2617368583) (lf 1080962877555081268) (lf 2617368583) (lf 2617368583)) (node (lf 1007667) (lf 7527136372163099492404) (lf 1007667) (lf 1007667)) (node (lf 6510338135) (lf 891803993939427366) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443547838) (lf 8560027921910960783380) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7748434236364146507923) (lf 123151745400899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 963882476215304264) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1130522267014070342) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 101166076002340) (lf 3506479) (lf 3506479))) (node (node (lf 3557138469) (lf 864777994706092062) (lf 3557138469) (lf 3557138469)) (node (lf 130306155323589) (lf 85221278351368) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368015970476) (lf 747672308155727880) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3473761) (lf 127555697705008) (lf 3473761) (lf 3473761))) (node (node (lf 61026184060943) (lf 1144008871808401452) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 1062934733740933134) (lf 65426915254295) (lf 65426915254295)) (node (lf 1675407238955417652) (lf 101164465389580) (lf 1675407238955417652) (lf 1675407238955417652)) (node (lf 1080950779504255006) (lf 8707908146763358076998) (lf 1080950779504255006) (lf 1080950779504255006)))) (node (node (node (lf 73735) (lf 963875884313002048) (lf 73735) (lf 73735)) (node (lf 2056347) (lf 8265060178308352278580) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 107762541953072) (lf 1843297) (lf 1843297)) (node (lf 1729451533659799616) (lf 7969930269934786052116) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 118208171532435) (lf 1135024766928781398) (lf 118208171532435) (lf 118208171532435)) (node (lf 98531217821735768159698950) (lf 1135039055815114824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 1130534362313244752) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 1098979475154960420) (lf 3391803) (lf 3391803))) (node (node (lf 1035923583015338118) (lf 8265060166213724373022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929465358) (lf 1071941932593037320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 1071931485487235080) (lf 140203773452463) (lf 140203773452463)) (node (lf 3285391) (lf 1062963868517138480) (lf 3285391) (lf 3285391))) (node (node (lf 62125695688749) (lf 9298167914032467279916) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571222) (lf 1130517865612050452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 9076861010750892507148) (lf 16980549813) (lf 16980549813)) (node (lf 918828892922937388) (lf 9076861061328427384936) (lf 918828892922937388) (lf 918828892922937388))))) (node (node (node (node (lf 1204363) (lf 864786790463569966) (lf 1204363) (lf 1204363)) (node (lf 101716973740197) (lf 9371810776238875213870) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 1130531059885998102) (lf 1810643) (lf 1810643)) (node (lf 16443580633) (lf 7969741115451901263886) (lf 16443580633) (lf 16443580633))) (node (node (lf 43433863667727) (lf 13086867528) (lf 43433863667727) (lf 43433863667727)) (node (lf 532543) (lf 105558351347776) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 138001998348358) (lf 1876131) (lf 1876131)) (node (lf 3391763) (lf 972859988790083606) (lf 3391763) (lf 3391763))) (node (node (lf 156136825323532) (lf 1144052852273938467) (lf 156136825323532) (lf 156136825323532)) (node (lf 57730333745221) (lf 1080987063388209230) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 6051171642093026263048) (lf 16040943787) (lf 16040943787)) (node (lf 3408201) (lf 9076861023945032040484) (lf 3408201) (lf 3408201))) (node (node (lf 8633859947400709554314) (lf 7527055302971760164908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16175079633) (lf 1130511268005314572) (lf 16175079633) (lf 16175079633)) (node (lf 7584194641) (lf 8707754990291166740488) (lf 7584194641) (lf 7584194641)) (node (lf 3408255) (lf 1098987173078532166) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221568645) (lf 878307492533633076) (lf 13221568645) (lf 13221568645)) (node (lf 1396180759832051750) (lf 1144009971320078382) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 8389402717) (lf 1062939682415673380) (lf 8389402717) (lf 8389402717)) (node (lf 8389566573) (lf 8781623034677966864398) (lf 8389566573) (lf 8389566573))) (node (node (lf 1712271) (lf 1080976068271767619) (lf 1712271) (lf 1712271)) (node (lf 1581121) (lf 1144019866924728384) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1044942876092203076) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 8560262110191096102934) (lf 3522847) (lf 3522847))) (node (node (lf 1581215) (lf 8855220868584682405918) (lf 1581215) (lf 1581215)) (node (lf 1053954476615417994) (lf 698134917183275016) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091621) (lf 828744803935240200) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473751) (lf 7969885243834116915238) (lf 3473751) (lf 3473751))) (node (node (lf 846771849111306380) (lf 864785691690139692) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443449493) (lf 1130494775464869902) (lf 16443449493) (lf 16443449493)) (node (lf 132506990739664) (lf 9076861008551869251592) (lf 132506990739664) (lf 132506990739664)) (node (lf 86866250981406) (lf 8560262135479863541828) (lf 86866250981406) (lf 86866250981406)))) (node (node (node (lf 9597689991) (lf 1135006070465912884) (lf 9597689991) (lf 9597689991)) (node (lf 1548459) (lf 8855301945472603127860) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 972868789379727398) (lf 6376054863) (lf 6376054863)) (node (lf 8523849825) (lf 7674593213570546450452) (lf 8523849825) (lf 8523849825))) (node (node (lf 172037) (lf 138549404860494) (lf 172037) (lf 172037)) (node (lf 97926681079912863791333380) (lf 1144026463994478664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1062958374113345606) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 972867685371478052) (lf 3309873) (lf 3309873))) (node (node (lf 125906229436549) (lf 8265006123018195828766) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132676) (lf 882790748243132424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574799) (lf 7969741112153366380552) (lf 69826572574799) (lf 69826572574799)) (node (lf 3162467) (lf 891820483057057840) (lf 3162467) (lf 3162467))) (node (node (lf 91277957943850287122169894) (lf 8855355984270085161004) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103366625961301253300994070) (lf 1130538755930636302) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007283) (lf 1062926485121531916) (lf 2007283) (lf 2007283)) (node (lf 1144003926154002462) (lf 8560262142076933308496) (lf 1144003926154002462) (lf 1144003926154002462)))) (node (node (node (lf 1006739467) (lf 1008911880586788928) (lf 1006739467) (lf 1006739467)) (node (lf 532541) (lf 963869282075787316) (lf 532541) (lf 532541)) (node (lf 15101305049) (lf 114359611818032) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 828752501456273430) (lf 3219847) (lf 3219847))) (node (node (lf 117658348609682) (lf 1080987066810892384) (lf 117658348609682) (lf 117658348609682)) (node (lf 126457193447558) (lf 1080976068271784012) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577781959) (lf 1130531064315183192) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 8560172045895129923620) (lf 3408193) (lf 3408193))) (node (node (lf 3288653833) (lf 963857187447881758) (lf 3288653833) (lf 3288653833)) (node (lf 44535523156041) (lf 1107970729612066824) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788341934) (lf 936849886690279432) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3277173) (lf 1071975465952673840) (lf 3277173) (lf 3277173))) (node (node (lf 4362477613) (lf 9372080991117006307372) (lf 4362477613) (lf 4362477613)) (node (lf 1777753) (lf 1071941933398343700) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 675618012652552206) (lf 8523800663) (lf 8523800663)) (lf 963877534184423468))))) (node (node (node (node (node (lf 286727) (lf 1080958476085649452) (lf 286727) (lf 286727)) (node (lf 1466419) (lf 8264952088618760306734) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 85222217875478) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 7231862345302922264590) (lf 17114783959) (lf 17114783959))) (node (node (lf 1155085) (lf 1135012670153392192) (lf 1155085) (lf 1155085)) (node (lf 499757) (lf 8265105214304626065460) (lf 499757) (lf 499757)) (node (lf 876645) (lf 138004279394352) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))) (node (node (lf 5972877333) (lf 1135030259721961539) (lf 5972877333) (lf 5972877333)) (node (lf 57729259987013) (lf 9371909871923351961676) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1071984265065775208) (lf 7584161865) (lf 7584161865)) (node (lf 3547567) (lf 8707755005684329529380) (lf 3547567) (lf 3547567))) (node (node (lf 7046733833) (lf 8265105202209998159902) (lf 7046733833) (lf 7046733833)) (node (lf 62128917192783) (lf 1130484879725854732) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 7305793433487435923464) (lf 62129856946257) (lf 62129856946257)) (node (lf 3449251) (lf 1108015258624950320) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 107214061289518) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025301) (lf 1080959575597318190) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 1130494776941264932) (lf 1827019) (lf 1827019)) (node (lf 135256306679992) (lf 7305793436785970806798) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10671480971) (lf 131954482479176) (lf 10671480971) (lf 10671480971)) (node (lf 516127) (lf 1144019866924679232) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 138004280049768) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 891813891356016662) (lf 3375389) (lf 3375389))) (node (node (lf 1288063580368977934) (lf 6641602572536254922782) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 57729796874249) (lf 1144052852273938510) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 7969633025762309292040) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539277) (lf 882806693175001126) (lf 3539277) (lf 3539277))) (node (node (lf 26941055082509) (lf 9297942734051098345516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1990867) (lf 1044920335097200652) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 8560226073697495678984) (lf 62129454063665) (lf 62129454063665)) (node (lf 3211649) (lf 1062968271664152664) (lf 3211649) (lf 3211649)))) (node (node (node (lf 13221666949) (lf 107214463942708) (lf 13221666949) (lf 13221666949)) (node (lf 12953526453) (lf 8855446057362144362542) (lf 12953526453) (lf 12953526453)) (node (lf 1843421) (lf 1130538757407031332) (lf 1843421) (lf 1843421)) (node (lf 1139548160517701820) (lf 7305586274501646270484) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 114358739894408) (lf 1144026466477916236) (lf 114358739894408) (lf 114358739894408)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1130534361507938372) (lf 15906709733) (lf 15906709733)) (node (lf 3457321) (lf 828753601907441700) (lf 3457321) (lf 3457321))) (node (node (lf 303139) (lf 7527082316872943042590) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 1130484879457419272) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 738665108900970504) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440987) (lf 8560262118987189125158) (lf 3440987) (lf 3440987))) (node (node (lf 1062952877763625100) (lf 9371810775139363586092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269854691476) (lf 1130511268139532302) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547)) (node (lf 963859941058854942) (lf 7969930297422576746566) (lf 963859941058854942) (lf 963859941058854942)))) (node (node (node (lf 11208351879) (lf 107215269199936) (lf 11208351879) (lf 11208351879)) (node (lf 1564827) (lf 963869282075738164) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 1071947981182058534) (lf 8523603999) (lf 8523603999)) (node (lf 8389533793) (lf 1071938082557001748) (lf 8389533793) (lf 8389533793))) (node (node (lf 1237015) (lf 1008923970718318659) (lf 1237015) (lf 1237015)) (node (lf 1026932878448541828) (lf 1008923970718318664) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 1107975676205858852) (lf 3359031) (lf 3359031))) (node (node (lf 8412526040113556504708) (lf 86866653675550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898083468) (lf 1130517864806744072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110620845065368920025317422) (lf 101164196954120) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3309929) (lf 936857579513495600) (lf 3309929) (lf 3309929))) (node (node (lf 855780147877691534) (lf 1135001672419491884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 101165472841748) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072821) (lf 8707754992490189996044) (lf 2072821) (lf 2072821)) (node (lf 878297596391964716) (lf 8781713142954398154832) (lf 878297596391964716) (lf 878297596391964716))))) (node (node (node (node (lf 1204357) (lf 1135014320024813612) (lf 1204357) (lf 1204357)) (node (lf 16308936883) (lf 864786790799114286) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 882790749182656534) (lf 778333) (lf 778333)) (node (lf 1144050111280365782) (lf 8560027918612425900046) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11610988683) (lf 1144019866924638272) (lf 11610988683) (lf 11610988683)) (node (lf 12953559213) (lf 8855446060660679245876) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 138004682096688) (lf 843811) (lf 843811)) (node (lf 3178765) (lf 7231871356900223533078) (lf 3178765) (lf 3178765))) (node (node (lf 153937533648916) (lf 1144037463741677664) (lf 153937533648916) (lf 153937533648916)) (node (lf 44535120453641) (lf 9298239989218691383372) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 1130538761970434152) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260741) (lf 8781587017975575740452) (lf 3260741) (lf 3260741))) (node (node (lf 1400875) (lf 8855446048566051340318) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 747682759690207244) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 8707745983091911983112) (lf 62129856913457) (lf 62129856913457)) (node (lf 3391869) (lf 1044942878038360132) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1409392645) (lf 1080959579020197934) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 8265060175009817395246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 882795697320525860) (lf 2056403) (lf 2056403)) (node (lf 134155989614776) (lf 7674737325460087685134) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 11745353871) (lf 139646433034307) (lf 11745353871) (lf 11745353871)) (node (lf 8523341855) (lf 8855355995265201438784) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 891820488761327684) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1071957876451164182) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777367054) (lf 8264916051025648255006) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877768) (lf 9298239994716249522262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 110016824881924623227781164) (lf 666607514862911496) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3539279) (lf 1044936279760633894) (lf 3539279) (lf 3539279))) (node (node (lf 90673421238059478307651620) (lf 7896017206044386557996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564352197) (lf 1071941932861472780) (lf 14564352197) (lf 14564352197)) (node (lf 132507192074449) (lf 8707836055084459556872) (lf 132507192074449) (lf 132507192074449)) (node (lf 783713201077731358) (lf 7969885260326791331908) (lf 783713201077731358) (lf 783713201077731358)))) (node (node (node (lf 2617319431) (lf 1008905283517022260) (lf 2617319431) (lf 2617319431)) (node (lf 516147) (lf 9372026949020989390894) (lf 516147) (lf 516147)) (node (lf 2072797) (lf 882796796832153638) (lf 2072797) (lf 2072797)) (node (lf 115457101795695841518534718) (lf 828752501322055700) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013707411) (lf 117653516173379) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 9372026958916594040896) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 936857584546742342) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 7969741127546529169444) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 8855247890182446678046) (lf 1400995) (lf 1400995)) (node (lf 100344827939107644646129676) (lf 1130493675550572552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167116) (lf 7674584199774221926408) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375457) (lf 108863999754288) (lf 3375457) (lf 3375457))) (node (node (lf 61026184060971) (lf 1008900880974020652) (lf 61026184060971) (lf 61026184060971)) (node (lf 1761367) (lf 1130517865209397262) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 7969732107153134878732) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1008893184392585246) (lf 8560262136579375169606) (lf 1008893184392585246) (lf 1008893184392585246)))) (node (node (node (lf 13356032135) (lf 105564055650368) (lf 13356032135) (lf 13356032135)) (node (lf 2056371) (lf 1144013269854912564) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 1130538757541249062) (lf 17114587351) (lf 17114587351)) (node (lf 1729451534465237088) (lf 7674728321559367811092) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 5838725143) (lf 1080981571400237142) (lf 5838725143) (lf 5838725143)) (node (lf 98530627489893313900199942) (lf 1080987063388209224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927463) (lf 1062963871671484496) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 972878685588357156) (lf 3506487) (lf 3506487))) (node (node (lf 95668720124038) (lf 1134993975838048286) (lf 95668720124038) (lf 95668720124038)) (node (lf 61028197523471) (lf 1130531058946473992) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 972852292208689160) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342701) (lf 1098987168514752560) (lf 3342701) (lf 3342701))) (node (node (lf 1071961176664227982) (lf 9298122878036193493036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 891797948303196180) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 9076734909961325903884) (lf 2007221) (lf 2007221)) (node (lf 94568939323436) (lf 8781713147352444665944) (lf 94568939323436) (lf 94568939323436))))) (node (node (node (node (lf 1204359) (lf 810743601377476654) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 8265006131814288850990) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007711) (lf 936833944711200790) (lf 1007711) (lf 1007711)) (node (lf 16577798361) (lf 747675606690611214) (lf 16577798361) (lf 16577798361))) (node (node (lf 13758734477) (lf 112163272884296) (lf 13758734477) (lf 13758734477)) (node (lf 16980091053) (lf 9372026952319524274228) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 107764488822852) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 9076545764274534137878) (lf 3211535) (lf 3211535))) (node (node (lf 1269907) (lf 1144046257687216240) (lf 1269907) (lf 1269907)) (node (lf 48933703852101) (lf 1080981565829988430) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 630578717843881992) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 8707836070477622345764) (lf 3211591) (lf 3211591))) (node (node (lf 15772000427) (lf 9372026940224896368670) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353741) (lf 101165472776204) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194665) (lf 7674737322161552801800) (lf 7584194665) (lf 7584194665)) (node (lf 3539325) (lf 972886383511928902) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 1144009973803499566) (lf 9463472261) (lf 9463472261)) (node (lf 7986372647) (lf 1008901980485697582) (lf 7986372647) (lf 7986372647)) (node (lf 9224371956932425629850) (lf 972867689868099620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 8560226076996030562318) (lf 2089211) (lf 2089211))) (node (node (lf 14026924173) (lf 963882483530252364) (lf 14026924173) (lf 14026924173)) (node (lf 12819226783) (lf 1008911876090347584) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 7969885235038023893014) (lf 3440927) (lf 3440927))) (node (node (lf 12819095695) (lf 6641611579735509680158) (lf 12819095695) (lf 12819095695)) (node (lf 15772262603) (lf 9372026976508780085344) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 7674512142180183867400) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359063) (lf 7969876236634862157862) (lf 3359063) (lf 3359063))) (node (node (lf 130303739125901) (lf 9371756731943835041836) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832836757) (lf 1130485979371716622) (lf 14832836757) (lf 14832836757)) (node (lf 1085498367919587536) (lf 8707908112678497615880) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 864780749256523806) (lf 7969930296323065118788) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 4764852231) (lf 1080962874132160564) (lf 4764852231) (lf 4764852231)) (node (lf 11585104751533025017898) (lf 864790089736650804) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510338127) (lf 1130512369261789222) (lf 6510338127) (lf 6510338127)) (node (lf 1148555359906676926) (lf 747678905225494548) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1220629) (lf 123158389325902) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1008918473160097864) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1044943975603830854) (lf 16443547813) (lf 16443547813)) (node (lf 3522863) (lf 882795691481890852) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 7527136360068471586846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912724033677) (lf 137997836484616) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 828753600028393480) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490145) (lf 129754720993328) (lf 3490145) (lf 3490145))) (node (node (lf 25841409253391) (lf 918828887218683948) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 1130533258372415502) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675403390463279156) (lf 891789696731316236) (lf 1675403390463279156) (lf 1675403390463279156)) (node (lf 1134996726899245086) (lf 8781695123058330501190) (lf 1134996726899245086) (lf 1134996726899245086)))) (node (node (node (lf 73733) (lf 963875879145463872) (lf 73733) (lf 73733)) (node (lf 9224227824150015983770) (lf 8855355988668131672116) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288977) (lf 138001863180336) (lf 6510288977) (lf 6510288977)) (node (lf 3162371) (lf 9076861015148939018260) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 1144031964036055126) (lf 118208171532423) (lf 118208171532423)) (node (lf 127008023044231) (lf 1144046255204073544) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 1130537660848177232) (lf 16577847527) (lf 16577847527)) (node (lf 3506491) (lf 7305793448880598712356) (lf 3506491) (lf 3506491))) (node (node (lf 3288653861) (lf 8855355976573503766558) (lf 3288653861) (lf 3288653861)) (node (lf 100949364644900102929432590) (lf 1130534357481406472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374758) (lf 1098953083654111240) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309935) (lf 1071971067906097200) (lf 3309935) (lf 3309935))) (node (node (lf 4362477615) (lf 9371954890327439704108) (lf 4362477615) (lf 4362477615)) (node (lf 9076770979996205891734) (lf 1044920335634071572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 828743704826249230) (lf 16443547829) (lf 16443547829)) (node (lf 918841537910636588) (lf 9076870070726705397868) (lf 918841537910636588) (lf 918841537910636588))))) (node (node (node (node (lf 1335435) (lf 878307492130979886) (lf 1335435) (lf 1335435)) (node (lf 103916265447589) (lf 918829986596061230) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 1062934734277804054) (lf 1810635) (lf 1810635)) (node (lf 16443580601) (lf 8560036925811680657422) (lf 16443580601) (lf 16443580601))) (node (node (lf 9961448981879698046982) (lf 117653516124195) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362592303) (lf 963875879145504832) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 114361558589520) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 1044917583901753366) (lf 3375385) (lf 3375385))) (node (node (lf 156136825651220) (lf 1144052854756982908) (lf 156136825651220) (lf 156136825651220)) (node (lf 48933166948361) (lf 1135030259721961550) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 6124958618387998687240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457353) (lf 101166210220070) (lf 3457353) (lf 3457353))) (node (node (lf 1417261) (lf 783720898397323308) (lf 1417261) (lf 1417261)) (node (lf 131956429430988) (lf 891797947766325260) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194609) (lf 8781541966586139164680) (lf 7584194609) (lf 7584194609)) (node (lf 3441023) (lf 972891881070067792) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 98960878886964) (lf 10000375941) (lf 10000375941)) (node (lf 1396180759832051734) (lf 8265105211006091182126) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 794717) (lf 1130533259848810532) (lf 794717) (lf 794717)) (node (lf 114852565098911132447113276) (lf 9076861011850404134926) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1155209) (lf 1080976073842098252) (lf 1155209) (lf 1155209)) (node (lf 1441187619047702576) (lf 8265105220901695832128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 1130531062973005892) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 8707836062781040951318) (lf 3178789) (lf 3178789))) (node (node (lf 1843359) (lf 9297942726354516951070) (lf 1843359) (lf 1843359)) (node (lf 1679437) (lf 1130480481410842632) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 7231799291609604079624) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490135) (lf 8560181054193896308774) (lf 3490135) (lf 3490135))) (node (node (lf 1062952877763674276) (lf 7896071249239915102252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443482309) (lf 85221681004558) (lf 16443482309) (lf 16443482309)) (node (lf 1990771) (lf 6051171644292049518604) (lf 1990771) (lf 1990771)) (node (lf 107212987498526) (lf 8707836088069808390212) (lf 107212987498526) (lf 107212987498526)))) (node (node (node (lf 10134560903) (lf 1144013272338382900) (lf 10134560903) (lf 10134560903)) (node (lf 1548443) (lf 9298023803242437673012) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 1044926383417786406) (lf 8523604055) (lf 8523604055)) (node (lf 8523849793) (lf 101165002260500) (lf 8523849793) (lf 8523849793))) (node (node (lf 434197) (lf 138546787237955) (lf 434197) (lf 434197)) (node (lf 11953940559313576148996) (lf 123151745400904) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1130533262130511942) (lf 7986815079) (lf 7986815079)) (node (lf 3375413) (lf 1044925280483147812) (lf 3375413) (lf 3375413))) (node (node (lf 810742502000967812) (lf 8855301933377975222302) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8117504253868195217548) (lf 1130511267736879112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 8560036922513145774088) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195235) (lf 936856480001851440) (lf 3195235) (lf 3195235))) (node (node (lf 91277957880799342247591950) (lf 9371864818334892130348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038939215151126) (lf 738675560972320788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662517) (lf 936849886958714892) (lf 16443662517) (lf 16443662517)) (node (lf 1144001175226966046) (lf 8707836094666878156880) (lf 1144001175226966046) (lf 1144001175226966046)))) (node (node (node (lf 2885787659) (lf 1008911876090257472) (lf 2885787659) (lf 2885787659)) (node (lf 8389140541) (lf 1008905279020580916) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 138002668585008) (lf 15101305041) (lf 15101305041)) (node (lf 3227907) (lf 7231862349700968775702) (lf 3227907) (lf 3227907))) (node (node (lf 117657878806662) (lf 1080987063388209219) (lf 117657878806662) (lf 117657878806662)) (node (lf 1035945575395639430) (lf 1135019264605536332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1062968269717995608) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 9002893903664964468772) (lf 3440961) (lf 3440961))) (node (node (lf 7046832167) (lf 1008893184392675358) (lf 7046832167) (lf 7046832167)) (node (lf 53331750412365) (lf 1130538755527983112) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983726) (lf 972878683709308936) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3309941) (lf 1098997064119550000) (lf 3309941) (lf 3309941))) (node (node (lf 7583703085) (lf 7084360467899201519662) (lf 7583703085) (lf 7583703085)) (node (lf 53332287348809) (lf 1130534358286712852) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386390102) (lf 8781325797102559870990) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 1008900885470511148))))))
set_option maxRecDepth 524288 in
private def p31807 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf478084e11a9e01848078f131d063c2c18883d1216a1c6c3a687670f0a353c030900f1e26053417e817309f63c3c2c5864d0a1212242ff4e839a9e018478082fd1d060c1c77c4e839dda3c046a78061201e3c4c0a682fd09c20b2487a8e83214a1c6c3a6876702e613ec7888f0ea1eb353c030814d05fa1384164816f02e613ec78790f5079e0bcc38d874d0ece3c463108f11096e162c28450f5839203f409280af1c161c2c1b787190d320292831c46f20c543ce01e90f180c201ea877c0b91a9d40fe0a684ff02e1403e0a6903e8f0313f43c042df858e12e416f4747a01e0afa1e0c2c90e8d0ed61e083b49a9f353c76d50c5858e0b7a0bac06b029a05d26a7cd4f03120bf23a3c3d305e51cee20c873b0f0e1d1a786c517086d0fb609f80fc879b01bc81842fd9db6431478683cd09e60b440be82fd1a9d0fae1f683ea87630ec421b50c59e1a0f3427982d1218a3b32876c44d078d0bf603182fca1bf13cc16890c580de0bf21e6cf0d21da0f346a7805f00c243121e6cf01079a3c3418990df1e1543b678083cd1e1a3bb43118f0b06260c146a78ef99df243ae01e807aa1d313042eb46958f121a523b9c7830ee5439e0d584bd068e432a871c13101f51bce3cd86f304ad43167668e8321c63bb21e6c3cd1e1a3bb4862805f00c23a0c76690e38c3208e478950c59e1a0f346a790e3218943961498232a1c7353c0358e8321be042478550e186de435c38550df8c463bb2388c4c70a2a16ac2a9470b89ce0dbc17843cd9e1a1b143888d4f1e1a3c0477686230c32187c7858f131e2242dc766805b216a1c5c3c5870b00f600a401e83f91df10f261e4841d0799437614781bca1b700e403d50d985e2435e05190d58d321c62869c4970af14346216842707e1433e12e81e6a18f0b3c86350cd87d203f2865c5130a59432625184a5004d431e021835b05cd0d661ac8351086d0fae1f584368ebf180425847119e1a42dc86244938f161d7c24946818d021c42862cecd02fa3b6a861c5150aa543060e98566a17f0b1c01682dea17b14542bc50bb8b5615e285cc6a90d6942de27a905ea16b0b2427583d105e542ce8138716a15b1c6c8568508a163109c1ae50af89ee183c253857ea15b1d343b343f9858e130416f43f787ee10941fc50ab80de4102854c3a507e9429e2e284d50961429627583d905e5428e02f807a8d331e0c34c50a1801e002c07c509f801603ea17cc2d105f108d603482fc846308d412d82308f030f9c17c4101892617fc3af878b0f0103f6080801701f942760a5804102bd156606680e48aab156424b85548caf098412c86568d9b1de436643b5876a10da84dc0cd01f542667ba8f770b063dca0bac4ff02e9425e15890368df31e8c12b87070df142563cf86eb8f0e1baa849c3a70b9d424607283c6a11f1d8c3bdc78b0ef51df627682f185920bc23bac7750ef942360a684fb09611b6e3c186daa1171c543985089864e0c345b150878326079a2e4c4b10c72172421b508584ae1bec3cd86f285bb0b1c16e42ed85920bb238ac7890e29420e211843506bd171e31c85c6a1030b1c25c831905b941fe2bc819304ed171e2e38436a0fb17d4322507b866610ec1a5507988e60aec32b5077854e03b409550758556027409645f18be217862f084b08c8f18dc15a846b0caa13dc148844b0c8e1454833507388d641c2324c635089e179c32450718c6e0ad432b506f87be41b634286b6a0d741ac5658ac70cb62b22835d06b166e197c59a506b8cc619a459c506988a2191a833c6350c8a191c2e284cf096119f60a5803b09ae08940b2467b801219f433d50658a360cf2180c06d06011a8e31b86010caa10942e743ef8f0e1a8a180c2d107de13f4180506385721962830c4cd0a1d417e0a681728acb19342b243bf87660efc21b505d889a0d8a82dc5ef0c550bfe16884f305fd416606680fe8cb318dc32c5057859e052c02480268eff0e9421b47718f121dc2340c6810efd2f665ed8bd9086d415626c804905cd414e3a687108d8b13cc82840cf819e09da341c6830d89021608c808485f70b4417d505185a20bf2827c50103d141061689040a0730ac416246b3a0721aca1b9c373209b1a1c35c504b88de412631b8656a08f14542bb50458cce2582821c63702ea13ec27f8658a083140417e503f89fe05ca81ec14d02e940ee06680f8a0731e6c3a75037832607b281ac44d078940ce1688300a0630b442808300a05f05342808174a05b1c34349c7830d251ca63cd87288ed71e0c3b5502b852a40a631a8646a04f1e2c38550258ed61e0c38650238e9e1cde3cd87368e5b1aa43a846878d0e1cb2365c7910d951a16342873a8e7f1cfc3ac86eea0430a3c80946538c6e194a80fc70b0f161d8a80ec5150aa1406e0c981e8a03312842538576a02f125424b8576a02b053c0a88276a027064c0e15011853a15f2807c6fd0d531e44354500d852606f2370c7910dc1402e16982d5086d402616884f900da0bf23aec193052609da382c445023d1a36346873707bd15f6104823e8af715ec24f857c8d171a2c38246d78d161b5a33cc6790eba124a369c7790da51b3e3cd86cea00f03340135005874a0f1a3c7c7910f1d400e37d90018f361aca7ffc7a10d771d6435d47998f361e62344c6890d5d3ff621f827d023d3fee28f8271086d) (ReplayFast.packedGroup 6 0xe4177862300a607240b98ee91b96441403e80a3216a0b6a177c2ef0c3e0f22177ce4f020e3bba16fce811cfe370c1b5805700fa0d0c88a80a2814b0284030903109c6443c0b980a500a601ec014803d006e00e4177836b091e1b2474182df113e374477e8f1b06861d2c2d4908b0721227e27085a705e21c543b086210a1212dc25c8efe85bf227c16f8f15020e395216fc4e105e21c5c81382de913f39440838efa8d933bc46e58edb1dd1123e76f8ed71db63722177c0531e0a3bdc6e68e53058e03a41a1807d01921c2438686950cee1a4c44f808d01de027c0f88ed88317038406a40e9806241ea052c061206201ec01e8037225d02868878ecb014237e47008e050c3208e470a40a19d961414271910f00e605cc76982c906d6015c0528e791d8a02fc6e3807d03161b2435280e901421a5c34c871905e20bbc24783d301d619ec017811281d301f402b836b059203a4077889f05de1c5c38c867b0d321cd401880a31d9207e48808e0c814b05cc88784e31da60dac78480bf01493c2687c87190d32015c1b58e7b03a2028c03e80bf1b853b4e8878ecb224a3a047848eea9da303a404f4ecba216138c8878173225202fc765836b22113b2e7438053221202947688dc71d8a138403e85a705e21c6434c87350142028c1c880ef03e20cfc883834515d2273401e8ed30a820b9a052c0ed01491e2e76e83d51dcd138e271878b02e63b2c31184e31c093b2e8739145214d138e2718061216e138c030903102e643ac82144e38f16138c3118ec702e61e2c89484e3221e02fc7658f19228205cc1b582c90776431c30b907ca18f052402981d11b96393c03e80c9005e44d4051507d84723b9a78cc6231dd53b2e3118e7c9c1b00f43c8c4cb05cd138e894878b221e05cc88b80531c1a138c87d80bf0f22431c884807d03a205fc1b580a30d321c6417a83d90c363c6a271c4e309da3c12706cecb061a3b423c8cdd1061a37323c5c1730f221e2c83e8e0d224a0c2c7044791a1e61e423c5c173221e4474894878b2236014c05f913f224601f430c8f0906160dac7678f1909da07441ec90d58146435417a4f098c323b2c11c8f08a23b05cc88e8791228b00f48a1c06300f53a1e73c8e8702fe39ea8a0ceeb06063ba289fcedd06163b6289ec0f3146944ee2128482a2733bc4763817f1da944de24282dca26b1a6400451338062138483d90b305e544c6216835e9db700c483d84e11db544be6e18e871d0239fc270836b00ae00c476d907aa2071cd438647918f22018c17f91031df60c6478a512d8d7a1062895c06120bd44a603182faa24f17f4744512580c60bfa891cdcd0616373a890c4730275447e2358482a23b3bac1858eeea2373a141858e80a2330ce40424c35986230d421b51179d0e0c3474051158d2e1a64813871922270b7424282f0a22318741e5510fa146003c886c05f01fd442e7078e0102fe380a052c05721f21c6434c80a1014a01f40e88dc8a2133c14765817f1db1441e6e383431d91441677483431b95410e8218f0506323bda881c323062e3bf2880c33f072143fe27082f0a1fb13e481950fb9de20c3477550e79c1e0c3470450c79db20c3476f50a79c1e0c6470350a589c2169c1789081a1160e5283ece0d0646383a83dc343210141ce31785c50c59410e18683031df93fee26882e69e1f13bc8234e1186d60da4708478b8f163c0c1868f148f3713ec81e47918f223c0c1818efa8f230c5c1858ef68f170c8c1858f048f1301ac863478780ba41423c1c14d20851de631d8ffa85fb0b3c17e475980d641623abc58921cd1d3616790a68e970b2485247498c6a41f2323c64720e51d161bf907a8c7f18c431f4157828e055a16cc2c705b10b6e16382da85c30b1c17042f385920bca327c6330c9d0bbe16482ee85eb0b2417a4707863a3c3a378c7070de11af638386bc8d631c1c35847438eb21d5a352c7590d491c6e3a6871a8d371d3434d47258ef21c9238fc7790e3d1b1e3bc86c68dc71e1c371469d8f221a7233fc7910cfd032e3c880ca8e471e4439146f58f361bd2373c79b0dcd1cd63c187348d231e2c34846778f1219da20cc74b08311bde3a484188deb1d0c20c469d8e8a106212bc6f704ad19fe37a825681971a7406540098cfe002233bc677001143e6276805b06d60bc287bc4f905f11c2e02b870a846b0b4411a50938c72424a3bec05b0ef9195e2358656a0cb0b4c83250698c6a41a283ac46520e943d627a906081ab045c06a45cf8c72173a0cec14f0339194631b86508cab18dc32a4171829a05c219ec2d30679059e0a5816682cb052c0b24161829605820b1c14b02c505be0a6816e8a3f18ec28f46458c6a1912321c6350c85190631a864084230544108415f8296057a09dc11502750b9e16782e6a1df01ac807507980d642da82ac63720f13c06037902e9c170b3c82a435780ae016c70042fd86ae0b9a0b9c2fd1e0205cc02b8e0aa18f053407e80af02dd353e1d283f085fb353c17e50b58d2a1c22705d0ef1c15121e2438566838f029c01341c1838209740e34f138b0614226a7c5011a9e3c4603190509e1f00cc16f4f0b80c63be627c90509ddb14542a74edba1660bc2766c4d1218d1abe35782570eb21bda741c061201d17fe19c836282e705cc17ececd0bfe0bf23c2c03d214517fe0bf8eda82e7)) (q (ReplayFast.packedGroup 6 0x46ee0b18b8a8fcf045c08c87e70fca009a8dcc1a9171546de0778128846f193c11b81dca36b113c8d9c2950e9146c61128160a35f022c09051ad8ade41428d5c5330a7e12c28d4c37f0876022c09090e7232d469e26884cf0785469637586fe8a3718ec28d8436a347053c0a681e6a34310fc889519f81c646762f783c8a33703d407b8026a3331164319843f0d39465e21d9164a32b14f429884b08bc7178c2f984b0a327115422c8ac4a3233ee46d383091f91430e2d690c2a31f3d347a9831f1acd459e28b833c8f2711043c99166a31309ec0f99188a31b0ae40f7c60708de19520f5c1ef04ca07aa8c5c1f1231306440d850eb866643aa8c3c54306b946162b89180a30711ac8c0c2b92091078604e856303c145fe37386dea2fb0a44814517b883a0fd2097c467055e17f4097517980ce05ba838c46f20e11b5e269816286eb078436b8374a2ef068410c4fff80d640ea097c0f30c9e3ffc0975175a2de07828b9c4d302c145c633f86e9047545be35d86d4a2db05ac0ed516b8de61b7a8b4c19103ea06c28b3c52b088218fa8b2c3330699458e2a085350961454e14b9152a2c30ba41f8515f8126023c013515d8bce45628adc42706c5456614b844b0c89455e1998348a2ab1bac35b5153889644ba8a8c4d505cd453e27d8170a29b15c415c81e92297019c0f64f2582f23c928a4c465013a04ba8a3c1bd09a605928a0c3a507e544fe0b5823ca26b0ccc1ba513381ae08ba853c499214d44be2a29028a247151c88ec0970385446e82683748df318cc2fe82090df1445e27e82f88e7f1cfc1f1511588ca03cc1758373025d444e06f811ea21708cc884c26b037d441e1d283c2a20b09940df46f98df2193a881c2eb07c5440610486f2865f0bac19750fb815e07b287cd0170e5f13bc28746d78dae1cba879d0c7021943ae1a690e78e4a1ab286bc03b00f51e4e3c987250699431e35486a0a16b0f1c1e190b3808e3fea853c4a70a9d4296022815ea117022c2958de2a0fb13340b0507b82c2057c24a800b2079410e03682faa0631334816c03b02c5401e03290069ff30aec23986549fef11ac32a4ff580d23be27f8c5af0a1d0ede03383b69fd30ae432a4ec3808a3b0a7edc4cb0a1d3f1600581649f5701ac82f4f87808a135c11481649e971ce41ed4f1d8082031a765c33f1c150bf626c804305f93b261a687250ded3b0e2668e778446059271fc06d0d8936f619b851e80b713cc287405580d21b12029c05500b63fd400580531b7a3e1c0be90b71e9537d627a817080b7014c6de81891f0d01560298dbd00aa3c740c18f8680ab014c6de8fab00aa3d2c0be8f8680ab3e1c0298dbd03123fd4266907902ca3b0c11181051ced014e05f8ecb1f0e016c7d58053007a01ec0308f4b02fe188c7fa40539f0e37d47648ec31f8a0b1c0188343017238fc03e80531fd2018c0308fdb1e960c0c1b580549fd33b247618df51f0e436c03d8e770076032478e8147034e19dc347808c9d933e1c851803b1d923c7278dc3cf05e93c6626b81649dd7106c1fa44c5892a414202dcf8700b613147758ff49dff0a4c8094eeb82fe42ac7a544c586ce016e05f8eeb098a3c7401d8df500b605941498efe80b73fc47ed805b1fea0c4427084c51e3a00ec26c84d71f8a3fe401883f90e121c541e090a31d853bfe775901300b63fd47c38edb02fe3d2a76dc06102dd016e7758fdb098a3c7401d8ff11f0e13340b282931e123d2c276805b1db60c141858fc51fd2382c05d80c107360e6471f8df52026143c0e8807d09de3fdc1b780a3146e1a641ff871905e93b6e76d8ecb098a3c7401d84cd02ca3bac7ed814b017e3bfa784c061216d3bfe1b5805705263e1c6fa81c300fa09ac0cb8e131fee13bc28785811ca23f1416784b11de317bc8494eeb9fb6131478e803b1fe23e1c05c80c5017e38fc7f48df500ae0c2c1b58eeb1fea3bbe26681629dd713842d382f11ca21c647e28ee98e6a44047054edb817238fa262cf87098a3b247614ed3817e0d8a262c0bf09891a5e1b590a4898b031426281531f0e37d40e081a71fd245140738ff11fb60fdc1e9830b139913167e28035098a3fc47c380b9018a02fc71f8fe91bea0c5c0d3834300fa1a5a765c0c51fd13b260c281771fea41e47a54e8189b2059273fc2650385395626c81628f3700ec0af436780c61b121b0c361083e0d9a0e3c0cd038e426a1dbc1e50f350ec61db83b0878301641e04e53824a05120dbc5a9072102060db85190101394601883431c2b0e443998731204e1c548894e1380ae1c2c0ea90d69c13066c2584e078ec61422702d0ad05e137e624f854e810302040ce4dd1a03e14226e3c5ef0785370e88180e89b7f12f403e803103561a5e046902d05b901560e8805500fa00c41a180a30d2e1a543488731011a07fc1c8489f824a1b2623a814489c7112c320448f896a166485642ef896a166428442df888e0f12052c44906b902860b9910f09c602840309031014a37e4704805900f600a401e80370072381c6df834305be383c177861d1c263a0c2608e1505c242cc3a542df80b244cc1ec900f1c29029605080612062138c8878173014a13d403d903d005200f401b803903920b7c247836b1ca63bac08386231e05123e0b9910f09c602840309031014a01ec014803d006e13d481e81c905be) (ReplayFast.packedGroup 6 0x6ac1a289c91fea0c0c5b046bf8ede097c13881c30f5616fc4d691c7035600a435f84bd068e02f45a0807d011a1a4c38682e08d7f097c13881c30f5616fc3b789ad238e00a44ce8b5d028e011c5a291db1df22d8416491df017a2d0403e86bea3bf015c3fc51dd830a2d643118b6ca3b712fc0d58157030a085c5ac8b6d0c3e2de235fcb451b7e1afa4d6d1c7135a267401e818523b632f24d6c423086a00f41b2803903560d1c4d68347084610d41b28ef913922fbc18391d917ed26b601e80390fe6037c2f789aca3b700f401c91d98c3a1fca8e3cb3d007a00ec01c8b8b030a2e9c8e387f2a3af108c21883c4a38f108c218861d07891dbe3b785bf03122e9c277817d20be2e3a829c119022a02c40f2817d171d1dbe2df87ab0ede414c8e3818917a247240f291d382fa317a8e3c189238e32f402491cf830630e28e3c3090ef1414e77c818919ad36fe06c86768c93097c21582670b5e187c3088649058a19542cf89f91386197c4fd47f3884610c41e5476f8ede01cc8e287ab04be09c40e18117084610c408c9057008a13343f991b107951fce0be8c4c8edf1dbc2df4779868e36fa3b7c4ef20bd1db61368431201e47622dfc7ab0022004c12f8271038610d42158267084609b421887790ede07a48e3818303121fcc2df8c411a0e1db465547f384da10c45c58ba7172e1db626684f5201e476a2dfc423086a1eac21584310ef209c4133876f03d2471c0c18189239e0d942c481ed00520044009825f038606ac2df876d0fe60d1c02a8cae8fe71fcc8558cae8fe712f48e987568edb32f41a389dd017a16da2dfc5bf197a12f43ab834706121da63b6905305b916fe27382c90356144c27a91d7185a325c26684bd0eae0d1c25887690fe616fc33c51d789ea09b42189079201e475c26691db896247668d885cea3af10ac174843107f630bc6008c45068e0f644ec51cf8022004c1368431009230e48eb8c2ca38f09c4133876f03d2108c215843508621de43d58011002609b48e791c705ae26740c28b6d16b2475e27a84cb201e12c48eac61f0b9d471e8e78b3d04e21eac133876f03da471c0148b5d097a1d5c1a391d38eda474682982e0a39f09c4133876f239b02e40f651c781722dd24cec99d009200f45a6499d96ba00ec61747f5822e045408280f918011dbe3fa876f133a46f25efc04717bd46f65a691c5031240f427a8c38933b1dbc3fa91c50306061481e84f516d91fe605e8b408edf1fd43b78b8b030a05dc5d38d11171d1dbe21184350f5600f41b2825f04e2070c3fa91bd237200f43b78c2f068e26740e987f918491dbe01e818502ee1dbc1a38cbd1a22313a3b7c177097e00e42c48513005214b43b786830ff2055c06f8be0a37b31040c2817723791fd63d5803b0fea2dd40be8189237b319c6838d1189ea40f23fac423086a046408b905706ca1eac01d825f04e2070c3fa8b3d02fa2e3c81e84f503122e9a3fac119022a06ac3fa8347133a1fe405891ca8ff326742158267207a13fc32c89df0ac6275a3facb5d02fa313c81e84f5031232f23d5c25f04e2070c3fd87aa8f5b02f40f647ab8f56097c13881c3022e099c08c91c7237a46e43fa87ad03da07a40a68027059e1fe41678bab187a33041a18cef01761f9e0c18b708f5b46e408b81190fce1eb468881d318c6053401384a320791eb63f38119022a02c408b81192396053401382cf0f5946e68e691b9175546f68e387ab04be09c40e18435022e099c211811906ca0b3c013814d03d247248e587e7239a46f45d551cd834e06ac61e51cba39607540e88c66a39710d4215842308622eec0e98bd8a393046408a80b0a38f1eac12f8271038610d408b82670846046408a8c891726323461491c9035a0d941678027029a07a462487e703b202c45df47ab84be09c40e18435022e108c08c87ab19122e4c8e38c2923920d8c1b282cf004e053462484a5093a05ec7f88c84a39330a40d6811702321fd41a38c75059e009c24e82e6a38f097c13881c30ff546f65c78b81171607440d487e68ff7045c08c87faa37705dc0b947aba37a097c13881c3022e04643d581a903561fec5c551a38606225a3fdc1630296126c01347ab84be09c40e191bb237a468c211843506ca1eac3fa87f9817a1fe23fac11702321fd43fb80268ff31fe41a2834117351fe65d1834719691eae138811704ce046408a81e70fce1eb401387f90f56471c3fa47ad822a1fec3fb87ad238f02745e28347170147168e2817703062d428e2cc2502fa2d328e1d1c3030a05fc61251c3987205dc62f51a384be09c40e18119022e0b3c013849d237610d421182e706c6468c252849d030a05dc7f88c5ea347046408b9057184a02f408c8117059e009c82b826723462ee40e887e6a37f15e405e81e6a37b097c13881c32376045c08c8c63237a009c0a591bea37b097c13881c32376318c8de91bf82ee30f28dec49b02c546ee21a8117084604640a68027059e126c1b291bb175646f40b18c3ca37b0b3c660849b09f6069c3fb834319de46f47f88d02a37b0b4466e82cf19820c1c3f851bb884610d41678365237606a43fb91bf237a47060c28ba6a37b108c21a82cf06ca06a43fb91bf17360d048de8ba2a37f06a41678347068a32d40c28cbd237b16bc2cf8808a377126c16791bb03561fdc1a38163185d))) (q (q (ReplayFast.packedGroup 6 0x131c2d8872f037a016c2878119022e415c25f804523ae188c5ac405b80b6022405e84df219213d4279817d0f5b2e3c6338c531c262eea02dc119022e097c138872f037a415c01485b1098e1eb402d8cb88f5b097c138872f037a00a42d88119022e415c26386230a1e13cc64d8309192d1db6015802d17351cbe26f827104ce1eb43b6872f011234440be91c520fa091c626476d8eda04541cc8144a3c7060c616476d805216c4263876d0aa5334e2c98a268e5f00a426385b10e5e15443b6c49f0a1d1cbe12f842316b2187c32244df805214542d684df0eda1cba65cccd306260c2465c4cd3995e0c7c669476d898e1544277825f0856099c21185770c8a184432a472f8052137c1e080890e5e2db22f1c5e30c891cbe28a817d0306317c61c8ca5029a13ec26987fb0eda004c25844df8782022426f872f23c613ec8e951e382fa417c62f51db8b5a42f28e8c4ef0aed1cbe27780290b5a097c13881bd09a6143a26fc3c1005216b412f8271037a134c3978b6c878300a4138811704be04641e091db09be474482b81bd0f01474677c91e106420c548e851e196c20c1c5ae44dfa3b60f048f08b65061a137c5b051e18782476c193831509be333a8edc0890312476c8ef8088a3b70f040448271022e099c08c905723b62d741838b61209e07b40bf902f16a1413e138826702320454058904f04690f0604481890781474677c8cae8f0313448e844df9fea031a253c4a70aad0f061e0808904e210ac1338b6923c62dd48f382d109be02f45a081ed20920754515864d0f022df226fc4df23c614142dd44dfa3c62dd4044858f23c22d741e08b69167a47a426f8b64a3d302f45ba827104ce2d040f681d5144d479e04491e316ea478459e8b611c262d0405e8b6116ea2d7459e843508462d941af834306d22b4a709c07d06de384a8f2c05721b1478e0148515167a47845ae83c116d2022426f8b650b5a10ac133817f16a213ec80786550aed137e2d284b901d2409c3b1850909b6137c2708b7d16c20f9c81951e18112045c08c91e08783022408b81190782476c5ae91e1a0ae477e0c28b4ca3b706240444559808e15628e8c35521850f061e080888e0f014417943c1831212e459e8031030a05fc5a68b5107821c1c1fc8b451f0e2de21e0d00f16fa137c1fe842b08621c2481387150ec614242c78b7509f63eac5a483f5078240cc5b051c98a2a4232297c187185102260448c851726045429791c918f213848e88b55007a00ec63a8c29060e05ec0628c4918fa3a0c07490a119261c24603871500b20f6417951d1830e30a40228be3022a42840828c06a393022464291c923a22d528e4c52f0112321401d8c2902f647228e8c1812393410462451c782b206f28dcc18718e239dc614452f8a5e022464280c516aa12fc0c0905f189146c6268835505cd14be0448c85022e04642978027029605348d1cc2902f63122297cc7d011232145c9843508460b3c63a835f06320d0c44b4089972610d408b8423023202242978027059e0b4463a8c79236231f41af8343234546c604484bf219326740144dbf8b62143a3fcc2cf084610c430f83c28d871874322452f8a5e1b0a3d5c5e70c8914be1fe852f16aa31c421184310c3e436c1e3452f829630a40a68179189112fe08b8119219102260148b93011231d42978b55097e320418f87f90f5526762d88893898e143a3fcc5b1098e143c138826709de13d42798c8d189207a463c804f23922efc03e87e783b243823d5c08918ea14bc5aa84bf19020c7c5c98c7d21060d0c63e8c810856108c241847715ad1e1e3268adc8edf07a4058452f811214bc361c4bf1901192624f85568a5f00e4211843107fa0f1225fc62318e10226024803d18522d540bc808880531eac25f802918ea00f45aa80491852061c0bc8c85011342dc6244029897e2e4c64487ab04be09c40e18435084610c416b84bd068e0d9429781ad185201141e2804505ae108c218802902c2135c1e5402980762d54022825f04da00a41908c850c461b0c1174029808a2f8c01d8b55058e00a416e8709112601d40448dbe8a5f12fc3d5825f04e2070c29780450c9231c2361c31f0c3a3202324c64909ae46c2324c2d70fe514be211843505ae0d9425f8b9319120d1c25e87ab04be09c40e1852f16aa0d1c03c89c88a5f30a4014803917c6037c0ab91d10d8512fe3d5825f04e2070c21a8423097e2eac2978365198219245b8803b23721dbc66e878717aa02ec6778343060627223c3c0c519ba33bc181836b13951dbe77c84bf0f5619245b8803b187a09c41338177030a318c68184f5207a1e1c0f646c1818a33ba324c4bf0c921afe0c48d028c9305f485b8c628a5f012401e87e7187912fe3d584bf0a5e10c421185bf807a00e41e2452f897e097c13881c30f5616fc3b791c7035614bc35f8347133a2d740238649030a2db2324c423086219241e346bf8ede16fc3d5825f04e2070c8e384bf0a5e3be45b08b69035600a435f899d16ba011c5a291db0d821a4c3fc89ad80fa023235fc43508460b5c1828365139114be5b481ab04be09c40e184350856108c1b18b65068a120c23b89da897f097c13881c30f5616fc3b791c7035600a421a8423135a1afc1b18b650b420d1406391df133a2d7425f8047168a476c360876b0a5e0ee431e8b78a3bf) (ReplayFast.packedGroup 6 0xd0c4e483030632335a10bccaf06d233120f2c19f042e07941ab421780761fea0f2c14d05b6085c0f28319174e069c61c41e5829a121c82081e4890f0b6c10b848709bf47045c54487834e0d0c61c8c411b862fba242c02b00b609c413384f50783473481e43579746069c0b94217890a2e6a002c3430009079621a842b084610c45cf81a71869016e044805b03ca470c21a842b084610c4362821685b7045c08c82cf007a009a10bcc5302ee30d202dc1e50112016c5c781771715016e133827105b6079c21a83c104be07940de805b005602240148423042e137c1af848706861cbc6128357177213b41b5807d03a2436226fc26704e2079c10b8117023200f401387ef1132069c1b58bb8842f045c08c8303090e00f425f80270956085c85d91cb0fca20940d38e10890f30bc5e28c4f034e0dac0e8899e842f097c136830d061630e467d83b90776069c6858bf70466085c3f443c185b60f02242c1a7185d0f0612f827103ca06f4014843508460b3c1af805b0112099c0f383c1090a472c38891c283cb016c0158089005210d4138811704ce108c08c814b20ae00ec1af84bf004e079416d81e7078212148e590bd0b0216ac2438c5f1776313c186836b00ae3942243c1d102fe2f42242c823104e0d0c1b58bc487832e3c5c0839186d6074441342db817200aa0f2c2d1005602245cf8caf068602e41688c5304e2099c0f38bc903a2208a0dbc14b0076009a02dcc590056022408b8423086204640bf817719d605cc64f90571d8619f41e5404d81722f32015c27104ce046408a805b009a0b6c02d802b16ca137c04483c12192060c0b98c9f1d8641e45f98105182d013602d802b16ca00a404483c109be43242d5817d0306316487a817280570e4401580890782016c26f90c9005212140db81e506862e7c026804e83cb32bc1b4836b198a2f1428a85ab09de15e40f2817d189d06de0158391090a022402d833f0782137c8648029086a09c408b825f0856108c218811920ae06f438881b706d2060c620404f809e2e7a242c39109be1214044805b078243240be8183171e2e2c5cb8ec320f22e140828b88890b0e4401580890782016c26f90c9068612140be8183189e30bc64b8ec320f21c1a242c391011200ac26f8271022e097c08c9057037a046408b9057086a10ac2118431036e0c3c04589ca872300ac19f80890782016c26f90c9005209c408b825f0856099c08c8115167a2d841a18b5d20ae06f45a68711034e2dd41b480c7209202c44f481e90c9a403c5be402b805202241e0805b09be432421a8117084604640158b3d090a2d3482b835f16ba1c5c2434005860600c41c88e510e660014348808c8e2f13bc2d5814b0b5222fc8178b58890f2d841818031023204545ba859506d2139c7098bef16821ccc39880b1204e1dc40e4848705b91216044802b167a137c5b083c100b64324014827104be10ac2188153034e06f48e28b59029a13d483c900f16920fec5be83d90ffa40bc4f0836916e90b6e3b780c68057022426f8435022e10ac2118431023200ac187831b195e415c0dbc183186900ae044805b00520f0426f90c9022e04640158b9f00a205f40c18b8f1716415c87a876d173616042d58e15009f0da45d7404d86d6414c5c0402b8112060c026808900b60f0426f90c9086a09c408b825f0856108c2188119005606f461a91c5029a41e48078c0107f631141ec87fd13b21fd40138bdf210500ae044805b0782137c864802b02fa42dc629402b8232045c82b804d0056022402787170e32409c3488735135a05f40db836905b633142428bc4809f016c02680890782137c864804f005112161db8c4e809f00ac242804e8e0f2fb40828c0e890b3b0c0288119022e415c0be870720f2403c2428c0f0e96332a383c117022a2f84082810b1806317486680fb18da0f3c2758706890b014483c848506d243d42d58c2117f912162d48e14809f014408c811720ae00ac64b817d189a013c39984850e1a1a4c4d68bc3076e32ac5f7c59506d20e42242c119022e415c16d8c96809f409c34882dd135a12145e182f1076e0da4655404d8112016c1e084df21922fbc028804f009a314c83c8c1297df02240d3805b0782137c864817d1a02314c6188c9b20f23b0c609810517dd340604481ff02fa069c02d83c109be43240148117023246f41c887310e2a0bc426d84e71a020b3c82b8c251882413c61651bd811207fc0be81a7022e04641b4836b1a02415c6128c41237a07945dc4d018112069c0cf83c100b6137c8648029086a108c1af87111a022ff66208cab1d862ff2680c10b01ae2b642d591d91a01432621a81170846046408a8ba716da33ac66b830f2192475c0d38c390296415c1af8897004e01145fb810523a5475e5d38b6d19d6335c864830f086a045c2118119030630e40a5905706be272444b8027008a05645fb80df14c5432608b81190686432465e44dfa156137a827c14d205f131c13684310a2a12c430f86190b9d30860828c209a0f176c322472f834e272226fc6c507821cba02dcd070782016c5b6808909be09c4133904f03da05f48178c5e9a0f0f0402d8d0719ad474e8508c1a9a0f0f0402d8b6d09be341c5d3808923a632f41848e13017a2f428e9c089022e0464864d057239d1cbe5b691d30111016e014827104be)) (q (ReplayFast.packedGroup 6 0x472c49c80ef1ff628d42a383c7080e122a26fc02b00962e4c6428c791892323403e830d0fcd03260648bbe897f12fc63e448b8192472c24584bf98b205fc675448b85b628e451b838f1441121627b8578886b108c21884de87a7088c33e87f2877b10d4211835f005601740318c7d177e2e4c63a8c7906d6122a0dbc39b0a1d00a60db8c89005201840358b71183e06240c18d03187a12fc654439181860d92014cc8918c60e4401486c0836f00a46778119818600aa014c119005202fc5d5411996e2046461e8183191104660148bab036e318c644811901660e460be8b70823300a45d581190082045c1de8c890296009c1688cdd036e318c138826717aa079c1c843bd890a33741e981b718c60ef45ea8c89090f09c4133809b06d607440f38a20890b018c5b881b7090a318a1e9c029175601041e98b71064e0c6c1928d03198233fc1dd83b9099a097c1368623045e05921e9c3d300522eac020806319ba0c341818d0319823bbc04b8e0c87a700a45d580410296045c08c90570bc6009a0dbc11702320f4c2438b7100c206dc82b85e385a233041818cdc890f0f4c08b8119061e0c6c66e8cc100de415a1e9c029175601041e980611912121c2668165195213b621184311d86089426fc623078d12fe761810517f1121e35f8b7087a700a45d580410296045c08c802705a233741de804f17a90ef601480b5175500a6043802917aa0f4c1de8b71090b05f464443d398c6019c01543bd80522f5404383bc836f045c08c81b68053021c2428b7107a60dac66e806300510f4e2438c6301360dec21a8423010e0d8c138825f04ce070c64481e703a20f4c516448b86860c0c5694487890a2dc404380610051121604d837b010e01cc06343d38116267a1e0c46702590ef602e802886af019c05842f58a12407c07442e1991a05f463342db86da0dac67042178dfa0afa102ca131476197c51e40c997a205fc5dd4071861a1a5a017c02f1892062462f402f82fa0604642400180e200ac0008b4100ce01945ac8619005d028e00c801b09de40ba038c02b00022d040338b5106ae2d52017cb4916a208e45be400196aa00ac0008b6100de2d441ab8b55005600045b0806f00da09c45ac8b490016097c01781bd0c463b0c5b48107168900be77791c4800301c45aa800103aa2dd40e4914e8003028c10b8b69167a00bc5ae8031000100be5aa802b001609c412f91b1038639548ee8b4c80032d5459e821716d200bc138809b04ce07b4051800105d20324240839e81932d742d685af16e22db48f0877880032d740158b55167a0ba410b8b6900e201ac5a4802f04e2026c13381ed0146012c00082c900fa002c21a8423067e0e6c1b280c905b626b434786770916051c16e820516990b6e0cf848481931c2438686770d26051c0468b4d033e1b5a000c48100fa012c00080c9168a0eec1de8b5d16f2130416d87090d2a3b42102d0f523c22db2051c09b018d00be04d80c7042e2da4240802b00e201ac5a48b3d00fa012c08a8145057a00bc05186990e3208145ba84e7127203bc17a42058056012c59e807d01461a6c36e807116aa13ec10290bd16aa2cf4138825f03862dc40d5899e805f085c5b48481022a051415e802b00e201ac5a482e905922cf403e8b55009609c412f836f16ea13ec1708b45078216b410281c316e21b640d587e3005d0f0659e8b5504e2097c08a90bd03862dc40d580ed12490b8624083bb077a2d745bc803109820b6c38686930db6081485e8b7103560d1c4d642058b0216b410281ab16e10b6e5ae90c505c2478419f8b6d0b5e0e7a038c21716d20ba459e807d01362d54015804b04e2099c08a8b5103ce01c406382db06de2dd41e0857b07a603f2017c02f01b219ea1f4c74f08f10f4e215826707d219521e0c5af06af05fc5b642db83a213b4051869901fa1c6478d42178136031c01582db16a201ac5a483d307fa10ac21882e907e62cf45aa827104be045410b81c903aa2dd41ab81c316e206ac496809d13c10d5e27d91da842f00ac16d8b5100d62d241fe842b08620ba41f9821706ae0f4c59e8b5504e2097c08a81c316e206ac076892c86af09c404d826703da00ac0358b3d16aa002c1ab83c1090b069c36b8b4c87831e045ae830516920f4c1fe842b08620ba41f989cc86af09c404d826703da16b428a802b02da01ac5a483d3167a012c00c800b0036097c211819f037a134c0b283570bc6153a1abc33f06aa2d740188305135a1a3c34987150e1a44dc1794217805601ac5a483d307fa10ac21882e907e6085c5ba836f1469085e1fe842b08620ba4015806b07e62d241e98a3516920f4c1fe842b08620ba41f9821714450b6e1fe8b550056002c211843102d247140bf8b6d16b213347618165044a0f1a10bc3fd05d22cf45aa827104be10ac218831105d62db42d784ef0af642f40e18b71035626840f2c60707e1016e2c788a680570134062802a809b016c026808989f6417a027c36b11390136242802b00b6053404481170232013c675804d05a2009c01d818502e50136242804f19d633cc015805b029a0b6c65a8ba30112333c1838e130099013e015805b04e2099c027803b097e0f02027c0890056016c24281e5029a0b6c138825f037a410421a842306be013c4eb82170686137a10bccbd030a30ba027c04f042e) (q (ReplayFast.packedGroup 6 0xab44c94c5d8ada194a62cc42f08420f1234bc4610d2d314e86381129883310476f8f251ae131066208181030e3b123b2c76b0ec9313e02e806103cd2e0631a8ff920aa11cc27b8b80989305bc78f4c45a20a0b12620cd4702f6355261ec4a3095215da2f9c2930be6152c3214c39831205f47974c2f985e1ada382c28b0e0930de285862c986b0eac30185df16e130c61838d96985f0fbc08847978f2e18fa614cd770c7a35ca612c26b0379308684a8bf6983f15845904c1b8c7a361260bc28b21e61c12609c6e70d4d303e0b58d569817453c81f8652980f07b40f384fb22552cf615c8b3c98070adc3ae47f98a821fe2600c0ed047d2ff6233907697f340fc780816f00d60fda5fbc0f10bfa0902033c4730576019a5f9c26b04652fb614a8bcc97cf15143484be38e8e046a5f0c70704612f7e27b860e967b15d42b98b3c97ab151c0e043bda0aa15a41de4b81a016419a033c067170219625e8cf1f1bea3d525e6c54320d12f260b58a48978b05445a24bc383260ae42b8848b13ae13fc80d4bbf8a423bfa5ddc41b22b52ee631d819704ed2ebe149815b0bda08b25d5c5f91ff12e9e0798461057e400c0954ba3822e08343ae4b9f83b6094c122462b8bda18aa5cdce2122f23c7a5cbd18917271b343564b8f8136090a5c5c5c103750716149854102b607125c4c06b20791e0e812852c80cf05d43c1806704852e1624a90d297030edc3c1806b02752df60b58f1e96f309ac12e827113952dd6135825d04592dc610785ce837706ec0194b6d845a08bc022816296cb1ffc40184b0969b1a9438148fd91fa24042584a2d945a2d342584b598a4e276a5a8c20f0bbe1a8a5a6c66911f92d263039062968b08340134b418bda189a59ec2930eba405410784b0945b19a44804a2382d6385a4f0d075055645d24ecc5710b75275e0f4899f03d9272e80a8e0904ed267e033905e924b083c13b48fb84ee40540cb84b09133056c0e04827803a03fa412c25303b9208e7fc848520a91ff610e82768cb311cc15d86588ff715d425847f98526056c0c981be8feb15ac2b784b08fe70a9c88a47e7860639423f1c28723510d5626e83548f5b0dfc8cb476f88c246da3b6c28322251d7e03290e28e970a1c36e4691852a1a42297c28b0a5d0fe62798fda806700cc1fc473380be426a397c4cd02c9016602c874a8e2f0dbc2c484e703aa144c2b347078092395236ec443235d1b6e2218747235d1b667058ecd03791b06224839709051afe2f783c68d3715c482a4697a0de04aa34ac46101de04aa348c5e90c851a061499109045914be22281208a23099412c84ed8a8e070a26fc54d20d1122e15c85710ca50f56302875e877b0aec23990550caa15b43af424385764482120c243049e0902094c46506e604a21aac4b51e2506de27a81b685c3017c82c426d9c06385c0bc8d20828f0d542a740a386de164c51c404d89720b72017c0290003028c000804d09a60324015800b028e0594111802f00d609b40c48bf7020a306a136c0a3000200bc02680c9005601ac136404d809a14bc642404d8312473a000c0a3009a00045aa8b6d0192477a136c0a3180e32140c38c2909a60324015800b237204145f14147994a062463840a3828e0324026800105c209b4051861707790b8630c826c814701340a380c9000200ac035806d00ca122c051807905c200ac02583d502fa2e4c5df81d900fa438463c43d58f5a3122136c26d028e131c064802b00160594026800109ea13b4245426d828e0324015800b1dde131c0b2801b029609b421884df044a0f5226fc4c7028e0324015800b02ca006c0268001029609c4133826d0862122c033817103da145425885df0b9d122e626817d18e10f562e784b10a6a224a064c0410191051e026848709ea051c83c804d16b22d242158267084610c4311861907ea2da45be865507aa224c2d885ab16ca120c5ba84770c9a2cb20a3c04d090e13d42158431028e30a48f190791802188c30c83f5186e31141ea8893186e10ac21185b102e6120c192847715cd051e0c18c7109be051c1388267207e452c807414784ce10ac26f9049191a41e4603814709ea0534263826d0862324c86f861f09ca193463c83fb1922173c16483d90b82130c24544df89ea053481786230ff1122e08088fb0a2212c2243d1c5189230a40bc8b54877b302c0848ca283771a0487440c989a606ec0b1404d8192017c02640c989be122c0648691018a0eec86d805d00c602fc1de8c9f1786313464d8c970606121a348c039019201ec02e8063018a328c64f8c711786313464d830b090d137e06484df04be099c08a82c50bc710340a244df8192302c5f381071945122e030804c886b07641b783d3a27a24e2064c0c9009a018402f8c03180e05fc0bb8c1b18023b0c33e843485b70dbc8f240c98192002c01b802a809b031405f804c81930324062807b01ce09c4215826708620174030806303ce0f4c051861907f6028426f8177239631645dd8c5318da0b6c24544df8856039c21883fb04ce09c40f38c7d177e31e46248c8d19260b6c0ec848b87b228d21e9d1c323463212064c0c504e210ac13384d30cfa05940b18223037600ac02e806103ce0f4c21a80c90a2a382c2a3857b090a1952064c02b00ba018406484bf00c6099c13881e7084610c408a82db09be) (ReplayFast.packedGroup 6 0x111c88352378e5a11e291ac28d240a0b12919c399089242c42415231889a441a8d3c2910c8515962728564a00b111c20390049e1b469c2a7863b1e1948be38290b9025548b63b690b90d2948ae2a19052a177414c7fc8537217548a61488bcca44f0ae4329522582aa05ca911c4f305f136f629b8dbca443027488d521f8506047a7e2c17102de12547e2520182be0584005849520bd01c602b8070a3cf09f4900454b852e152a8d0c283234109c6138802f0a42097c0e141c780ca071a36dc2870db53d0e0c281771e853df68f391e89e9347143a74e259b160c646d64e1d9e92387471e81d31c493d267a48f7d1e4548761438120a4030a1c900521b802a002c04c52199ada05e47904f279e4e05f46bc521788b2116c22a898ca42b0eec6365213877208ba908c2a10d29483e0369032a41b1404258520ba1de0fc2904cd79060e35ea7cccf8f06123e62903d1f323eb362c8fa8daca3db47b46d6817f1ab9481613182590459480e0bb81831ab547e60a591f8843f310410f8c8716ae474e0c08c4a98e7474c6395201851627120c5c3a9031547fe1d481029de3083c77851fd86423eda8e9cb5b0312329a61ccc3923a547ee13e8120a3e747cc7de83091f9d47e60a781bea3ef47cc6c591f5860e36628f9c31506423eba8f8c4d30aad37ae0d481a71bd547be26484cd045947b60be81891e8d47ae14381fd0db547a676e8f2302f235ba61ccc3923d205fc6ab51e998723602253c499094d479e8f38d5d02ee35428f3c18302fa3b3a8f2c2e7002212c28f1cf1310e9025604a8026831708340c551e1893a12ac2ab502d89a640b2324c4950c91477e70591dea39f088c8e751df878a08a41e148fb852623ea8eecfc71fba0c546d251db83ee3102885c29322151ff6359812a843f087c3fe51d9a3b2476c0bd81871ab9476e6a881811d9d476678a8dad02f23d1a8ebc26b04ba08ca8e9cf1f1ace06047aa51cf9c1608941e451cd887a10ec55851c5a00241da5a2d015168a09da7a4c1d503a23d227bec1d91ef9470e0b58f2aa38307c44df4ddb9bb606b476e423d853a08f2731ce9d1ade041473143db88aa0f6a413c015104d1e4e29582890f25468e15591a28bd717742f54ca38576328a829c44f20a51b7604585290db946f60b58e8aa3733c4c54351b785561a520eec1f103b9172e08a85cb027520965fe86b90da6157c0fc816b104a335a0eec19103b946be0aa81ff1c9946a63839173213a0d828d2c20901be394466b8179226d3946104828301be2ff4728821899af0abc0768cd717f9468e80086e70de6049c0eb823aa32f055452d5189898e133c31346cb854e1b2a8bcc4c72039172e2e58276a2eb0aec8b4c1ef01fd44fe14e8f248a97152c2f286429947045431b90151945172e06885cb042142561048e55854e3952660c2a90bfa330484a913ea2ab113c1e142578322095a8a5c2a9198144f623890a8a26f0aa423380ed18fb31f4095513385221eaa890c279043544562e883fd0bf21892882c6032209444e30183ab07e14426301860922c5441630491aaa1e7072c11d45c989fa1722365c6b70dd61b2a600c191050219fa365c209180106be365867f042a06ba680cb59161627d42948b3496b334042928b589a0334044f94d07852e341a874c1bd0a2a438e269854e97030aec31b8115202a2e0481450c78c0e431a5c0c53917014386226843706a20f2a86fc087037943661529100a1a70a0c36f86e50de61a24768c4130ed91abe3b682a504121aba2e6c28301be3b443b643ad8b9a0eb41084cc188be3302866c5210ba218fa26fc29709bd338667089048f57113c3d550c98aba28da863c409215142ee83183d4a107198c586506388a2418a837c4611659418e2a485e50c81178622890690c8a14dc2a485e0a0af13cc25850538bce19025c9c66315251b768b48b930db9325e83a89e28df3325c3554257854a157c22f86f88343068412b504f85420afa80fc4d3203d41060c99013205f06fc020872ea04b1774849501f807605920f1c0df182d077e0f1825103bd3f6e26681c09e4b404478dd1a5057d3c6601c80e49e270a9c34a4e8180923a02768c6ab0dc6086272ac0f308c208fc8aa812a9ca31b8c35b45eb8bd612c23cbc44505161e5c2974e21838606fc0208f188bb30b5416783c28bab42e43a544898bb212242ea4e1784f606ba3fdc5730ff5385611780450459384623382af02550f0615783c09c130b9407190349c0711341b2842d0795370e35887409aef00f41b04c93992600ec1154d738bde44ca5a6cb4d0221342e212813a9a072dec31e8b729a0314ac5844cff8806044267dc29d057d33ce2018abe8d4b1a940884cef81e203b44c34ceb82ba08c2670c87d0cbe242a66ec8810cbe243a66bd1550475324e1158c9302c5333e3e88bfd121d332e80b8162998b134c2a84cc18bfa193a65ecd67020a3a6265ac49f0aa132be652806b03cd32ae2268c78924b18e44924ca9807e01041184ca583da02240f3477f889a1dfa651c45120d214dc5c04c9f82d6395a64dc6b7192f0fbc0874c938456135c1174c9193ea197c4fb4c678322319a646c4410a4a18fa644c22d09a62db263ec6b707de04320d8cb93036131e6204900498eb11c409d4c6d889a0d72633c56113c11e5e358879698c70ad41624c5f8556))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc0e8920d1a1233d4278836b07f60f4a906c1d1085210bc1b78939147203bc2ca8ca1146a33b430c83fa99d30c341f34cd5997e0c0c6764cbb9976483466a830319d1483618b830519a132ee6598cb7061632ea037c06f231e48320afc27304c2057c0b284d3038501be0378fa3247632fc91ecfa3029613642919130a47701bc0c48181247642ac628523b829613642918c4a8a5b144c2c1852ca41b052c0378b5f09b213162918b531f4613145b745c996ce035617e870680df0b4431d843304ea10a4210814b241a0c8403785230b920354036806316962d4c11c8b7e81ab4834190814b00de148c18c80d524272d4c262c17f16ad03560a582d10a4609cc219826f085e00ec0b190a321b60354013915f010a02ec1f3cc7f02fe316a037d20d063a0c84262806d00de018c5a58b5316d608e41f38b7ea41b3e8c8bf919f96de463e03190d69f47052c2668fa2a2ff42ac898cc6102fa321a1f3c6390c6e13f41f345238c7618e4168920c8007148c0018492a20f0eec90950578b4e163464741478c7618d42c085a70b362d9c0a38b729f5312e419090be85fb0124139826105f93e9e31d827304d218dc27c8ff503ce15fa17ec2fd2362070a7d1c63b0c720b4482b4f9d868e0b721f3c3e70c1d3e6e5bf8ce7061233327c9cb5318ae0c246284f659eca2dac66a830919753d967b28b5f062632ca7b2c305063e2d8a792cf25061a0c646594f2599a20c1c65b4ef595de2b841bf8ad89de718ec31c814b059e13642584de199b632fc1848b6e9b9f12e425b8cc89b0b06a46e74d8389aa401264dc7270d621d2a633c2472071306e226913107952cf6150827904120afc8d186fa95af0e6c2a385b88ed30274633475d8c6e2cf23a4c29508961d223abc2b50ca91cee0768c9b20ed1a0e149875d177215e2340c05f21b50e4639d83e4816f0d1c01887690ead00d63088619098e132c01a86171bc21a0c7b2831f016e0c1427883911e223e6a1c8c63d06ce3e7205bcc1b1b0500d67928d850d0600d41c884cb098e133430c86110c2e3bd40ff81f9138a286c34081c10326410404b825915620e2c05b80c10b3e3e8a05bcef315ae02dc798d0ab03cd3c9634180350996186430b82031deb463c7a68f53060a0d9c7a74ef39f3e3e2c18f8d7c95af3bcc56b8f8d061235fa56bd23d15ad3bce7cb8f89063e35ea6c2c4c720a51a0e1c884c70d0636148298aa49b0b184426380350d06361482982031de6198c57c4ef3853a09e42fc860715d603c47924d858cc619b43898ef304063612779ca6d09c629a26c2c6070d222bc4575829d04fa0afc37d9001242204fc4b7471395f21a445374683806a0e4426686190c221a0c3348a530bf2199c32d8aa1154e181c54f8209027e39544aa46838462035c334865b154e181c54f86830cce04fc550468392aa0a9c2d4c0f308c248ba0abc65f15ed00d67d3850d07222a8c30b84cb1de6467c3088619099a08c426390530b52378406b821309663cc47c98ef5006a0c1418f8f9d2286361201ac03504fe431438987050d061aa40ab829d0dfa3e460fe82be9e633bcc3088619099a08c4263850d20a616a406b863d0cbe3e4491f80f11d5a305c8778f309de73ea42868ef31f2229aa7d4c50d1de63ea45354ef38c2e184430c84cd0a1a131c265839120a616a47d38aa3050a17e41e480d71de6197c91f820901e2086c8bf90109de718f42fc8ef30cd6197c10a8aef247e395409f896c9f4f184430c84cb1f4e3e4630b86110c32131c26590530b523784278863d1f220c1418f8f9b1e22360a7d4c4cb0c3218447d3cf930c2e184430c84c720a616a46f08305063e184430c84f11f3a3c446c24f659f2618f47c84de19f523e9a680c665152d16a626584c70a1a1864308861715ea01e42d48d7f1f1a3e9c6808f65161d34061a083471f3e03046f045a9880a100c59a9107165d0e4626584c70a1a133430c86110c2e0e442d44ad79af20c146bd45a9a34e31142d48af513a607fc91a8a6d02aa3b522d4cad71a0216a40628143188a469c7b2923524760e3c7b8859f1fbd48ee4fa8a91161605541c581729a03469c0a1813d00f210142018b2b1322181c1e48b3901ae44da56bd1a702862cd491d84050b5301e46bf439195ae16a426584c70a1a133430c86110c2e31148d383912482050c6805241872231147d4865d248214ac56c8b1107fe181c5814391a47211341c88c6ca48327444fd83ff0c0e27b291fcaf70c0e2ba291ec31f06263e2291dc3c9007201ec00b8039246a039291cc42d083e0f0a56bc5a90996131c28684cd0c32185c56b523388d245027bfc44722760f0a56bcf7f15ae050c06280bf1f4e3e447d18de308ee0d0c58452319b063cc677981791e613dfe7b28ad79b063d5c0c18ef28b53132c26384cd0c323dfc2d48ad72476360c7b2c0c5017e0d8256bc5a91efe132c26384cd0c22185c293923924662b5c4e78401246227325acc44d07852b5e2028403246227aa2d4c4c70a1a133430c85a90286199c6228b588b533dfc26584c7099a186491d8d83018a050c05f866715ae16a47d14ad79eea37747b28343062e2b5a91dcef302f23cc487781091d593dfe30886171efe48ea7d4c63d1f5148ee26386190c2e3e9a7bfc59f0c7a3dfa622c28f188948e604b81c09b6736bc31e8db2a20f) (ReplayFast.packedGroup 6 0x161c57e439598ca322c2ca81d314710bb60018cd500be18ec31c86350c6e052c65b82ed197e13341ca8cc30a9e16ac6638369113a12c4278877519990e561768cbf000632dc31d8637072a16042c391d1198d0e560018cb70f12331c1b48789198e139c0018395196e335402f8ad30ece0d143bb8b9d0e360bc402887728f130e5429082ed197e133431d82730c7209840a584ef0962004c0b181c3076e314463b817d0ee702cc5af476785da32fc266805f029631dc3b384db09de13d46638c510a2643023b3c63b0c721c5e44e84b0872b0bb465f84cd000632dc02f814b178e0dac38b8719072a31da38bc63b0c721df43858c51198e2274846439586d618ec31c86350c6e1cd43b983950e2e331c27784b10e27238432e88e485db000c65b805f09c20bb45e3870f0e361d9c63b805f0312169c64c8b5f0cfa373c28442ed8e2613840018cb700be31dc0c4817f0b4e32645af8c5100ba19f48078dcf199a14243b0871505da01641e7878918211dd63268ae48e27000c65b836906d6331c5e383b718a205fc63b470f80ae0dac87f44ed8c3e3282275c0030b7913060188f9c87b30d041a18bfb01922e1a001c00307fa0f647c38c5887b3000c1fe8421085e0f0a16dcb730312322a001c0c500060b6c63940bba04611e2001c0bb0c42000c16d805f07b2343c66684e11b9e03145bf84c10a121d8c81390be8983169464a43d98c3602ee16d84ed19f9000e38980bb0b0213ac16d805f084210bc5b58621000632fc6648dcf0a1217043b1877b0796174c39784d30c7a330a001c4c105b616041ec8b470c4213ac1648421085e000c16cc72f0795000e02f849509a63eac0018b7b030231aa001c4b90b8214243b190270ef63ea486282d90ba6000c5b944c185b616041ec8b470c4210842178d0d16de13042e08b4b0e1e1dd41e5872f09a6341431e85d29697130402f90be87b317e4174805f085218d431b842f07f62d2c60e83d909022bac576865d15cd2d2e02f84eb097214243b18761204e1c5402c8fa9018a2d2a5ecd0ad00b12dae16d8cfd0e2613b62768b6b0312320a389c71305b6329a389cc990176160427582db00be12e428487610e2a31cc02c8b47181913b6210842f0cfa0f0a05dc71305b602ec67e8d09190e0b6c65f84ed1a0a0b6c2cf805f0c6a329c3108af50c7a3432276c05f0c7618d406484d30a9e33145d4833f033e00c45ec82dd0e1a13b43498c61135a0edc5e94bd9898234343108ca689db321c02f87090e2a01640be8c1d168e2dba05dc71309d6017c31d86350176331c25c8bd91a260324269854f1762323c19f80310b4a13b25ecc4b909d6017c2cb85090ec21c5402c8c23168e2ddc0c48c8e96b72f5c66180570972381205dc4eb00be18ec31b857b0aee13ec5ad87610176314425c85090b4a312a05dc27304d205fc0c08b570176079a5adc05f0e2a01645ad817f03022d5c5a38c0896b730145a38b530312312a5a3c03b21451cbe0228e768e271c4c02f86370c9a162c57b471385b6017c31b864d190e164c57b44ed9ba20b7216dc0bd05b510ce21985610ac62bda219cae50abe2b8216dc0c3099a33a4134827303da017c16d8b9517622e0c0ea836f14410b6e2668ce904d209cc0f684ed00be18ec219863904c210a4210842f02961c4c0e18eef0026002c2588d1109b60b6c6478bd9198e1de46894713899a33a402f85b11b7e43d426d82db0b93323c0be8c6885b717246258bc100fa076416d45c99c2605f45de44ed818a13b42d88b57099a017c13982690c6a18dc67490f516ee2d4c0f481d31456289c32d8a2889db10d42768b72886b40c41398261086913b65af84bd09da108421785c916fe185c1e145c996f62d7c266805f0b8217245a380450e5e084c31b8d030e2633a43268b768b932dec019870f0eea340c2e944ed8c3e2d6a037c63b0c6a16c42a7405f80be13b47058f2500de3d942e486231bc22d6a792c05f09da382c03785c9099a3d9430b8f9b0c7618e431a863702962d8c659831b19a233a4671864d1e4a13d4258861d1b7e248c672863d19bd3c9602f84ed1c1601bc5b18f9302fa31ea6f0c309193133a62778ff099ab10cc210835f01920d72276ccd50b9201142668163012e017c0378ce919aa172476184ed21ea3e4c64e8b5b061205f463b4ce999aa17247618f871de60eec278862889db10cc21084ed0e0e0d7c2d8836499ab172402f806f084210bc65d8e8122223d9265dc261084209bc21785ef078e188c11744ed84e6098427645c98b92017c0378de116de336c1878c1581aa33b22e4c06f00be422460a8315060e17245af4c1580de017c8448b6319a20c8406a8cb2886b03040e1405fa1ae01bc062805f00c210d465d8f2519aa315c60a8cdb0c2e08e46734cd5a1ae01bc06284351e4a017c030805d003618ec31c814b19aa1334258850b19d110d606290d700de1c1c7798e0b04d209cc02e806103ce017c1308637224615ec6748cd11796315c63d8ce306da10d2674c26904e6079c31b857b19d20f4c6028c0918322edc611836b086b16540e88a3887a710a4134827303ce18dc2bd813b085e0f4c6438bc11896323c27883fb08690f4e31b857b07a6316c5de8c6906d616540ea8a3887a710a431b857b04d204ec1e98bcf17b616540e9836914710f4e31b857b0852)) (q (ReplayFast.packedGroup 6 0x17c0be8c6906d20bc438c87351d962fba060c27304d22d5c5a98b6f09de07a45bb836903a6288205bc02d1d0102ce28280031d0200b4909406f86d2013e3268b2480830104383404d8bde18ba020c0971c1500ce39790ec80631cbc1e3402d80e609cc13a826918e6062410f400786f616f2001c0032156001c0018fa3009e44c2002c17d18c1000e001800519b601c40034005800e000c659802d000a0dec66a805f029613340188cdf097a0d0416e870d0ed601040cf804d0066338a026c587219501060018cb3000a00c466f8341000e00b402f84bd05ba1c2426682c70c7618e40a5907d1dde004c258814919ca089464e4007800a0dec66a800300be09cc130814b000e13347d18cb316c640c40188cdf03860d040198ce315a602cc02640338c7618e42778897096100c60018fa319661334002837b19aa017c31d86390c6e052c06482d91742338c1a18897096213c43c38ce6800f000c0198b630006336c63d81b70006017c0028cb319b6001c66f8c7b00622e841bd8cd50082338c2db80b30e3601361b68bca8083000c0028cdb000e0dec1db85bd05e900c625c80b70ef206dc67183b71795001e0018cb3097200141bd8cd500be03241ec8007174231ec2c0819f00620d0c074870d204e1a4c3b189ad179606dc1db8ce309ba1422019d18f16de42ac9094005800601040028521009a00cc03780c516dd01be7d1843516c500ce0268003084210bc0378cdb01823b0c01983ca8293136c27784f109ea338c6738c570a2617040a486788183000c64e406f809a3e8c8bf404d809a010403780c1018a01645bb40c1800603145b1406f800601c4855804f8312474a026c041009a013c062806e80673e1c019406f96ae42ac8e9404f800631ea026c041009a463c020804d031205fc8558b52809b000c002805f096a32cc05b8ba1031203045b140058006017c0278cb319be134c63d806f19b6057c5b1803b02ca084c0268ce30b1e327433e822319ca00145f8404d82be2d8c816819f01922e84018806f19b631ec02f85ad07b20cfc026870d0d2626b45e583b7036f05fc62b415f80de336c038c18918f501be269806f0b6231ec02f827304d206dc6748c5719c607a40e98cd2809f052c7d1804f1a0a134c2918c8718c205f48cf4059a1563e9a027d0ab009e312c0c080c516ad013e0bf8189018a2d4a020c00319a201048558c5a8083000c6688fa319da05fc63f40338c423162003c63b0c6a47c2002c4b9006606ec813848d1c0d000e00182ed000a013c676807119ee01040038059214a088c6504059884210bc1e5404180be03242698c7f031205fc5b38ca118b600ec741872f02be33e43b98bf4800f067c1768003000a013c67684b900be33c416d8cf50a26160c0038ba5068e1e0c2604007800a000c678804f19da0b6c67a85830a260bb40388cf709721384164805f0296010463f85b7031205fc5b38c5b1d0633e42e083550ec61d8481384930e2a00cc00387a905e601643858bf5079e30640e38bce85b700140018cf105da013c67684b909c2017c63f818902fe166c5b38c5b1d0613ec67c8fab17b23062038cc7f03122d9c33e8ca0809f001400184ed000a000c210842f19423b0c1e5400585da000c66a805f0c7618e40a5800500e2133427784b100263bbc16c827304c2070c0278341112d013e645804f076e31940be80b316e5013e0278bd685b318ec31a85ab0a9d01c617682d906820d0c0388d0501922ea2038c00505da0b641a1863b0c7218d431b871705b603242698b95072a2e0c846807106d61c4a16dc00505da0b641a1871709c20d0416d858100be0bbc1b58b5a85b7000c66a83d91a0a1c5c17a42d98006335402f82d907b20b6c6828599190d0b6e0018cd505b20f64002805f04e6098431b82f50e2e021c0e182db0076332a16dc58d05b50bd631d827304d218dc2bb857b09f6079a16cc00505da017c2c082d909d603245d482f50e2e2e0a177c4e100be2f5c1778bc109f606245a18e831f562f745db848f00b11c5e1db83950e2e312c0c480b316a51c5e0c0817f01662d5a1cacb9502fe2e4217ac4b909c242b438742d9800616f41768581072a001402f84d305ea321c16c8bd3076e318216cc421085e05f45b78ca70cfa0b621cac05706d61f9a177cbd3178205fc5de400585da000c66a805f0c7618d40a580050e2e16041778d130192134c2ab8bb106860e5468482f589c212e417a43958c72225c285916285df0014176805f097a0d041ca8b77005a0b74813876305de323c0be8cad18d23b0c83c8bff020a308a177cd0909c20bba1cac2ed0682148438b8005000633542db805f04e609848188ad306d60e545ed4717800a000c1768cd500be0f646898341191e16662d08ad88b1b166456c43958166070a002c00319aa0bb41ca8369000a017c38d83d91a0a163457043d98c7618d4871400580063354176839506d2017c31d86390c6a052c2c0871709a6155c002889d22c5001617683690192000c66a863b0c6a134c2ab819f000a017c3b38343172a06240bf8b99167e2e44397867d007613fc1ec8bb302ca2ed43b9c21317151d9e1b4800319aa017c5694005800a2ea238bc00319aa0bb42d9839586d2017c31d86390296133438b84cd06d218ec31a84f50a16153c38d827304d207a41ca471b8682) (ReplayFast.packedGroup 6 0xb3c06f83c90bde214a16dc48d0812228c16d88e8891b0b44215848f091a366a247c2d10c4635ec246c0791145122622891b2886b482418a83211f1110be16782d50bea113c1e5442b816e228a214c89701161fc2210c52b0fc50f9e1bf887287b302dc43341c785a60b3c8c3411988560464241415f816e057c0a1886682bf02dc0af801b023211fc0e380e90c6a22c432f88ac82bf02dc1ec88b10cbe057c45643d988d60f4e2238482876f112c88f439f873e22fc2958808873f149429387f6872b06140bb8f4686ab11a41f942fd9eda3b640d68dd685eb197444542f38562421a05bc013003601ec05b42f188d2120a177c0b91c690b760d38df0816f0b4405b84a305de0b7400d905f05e20c240be8f3c85e30b3c0be8f3685df0b7405b82d1059e3d841848f6885db03b407887ca85bb02dc18f8313059e0b4416c801b1eba05f485b8f3285b347cc1898329063e3ec2137c46f086d02de0af80b6843f0c141888d8c82bf179c17640b782be02dc10f82d105de0b74487826f11d20b6416d8d9885b323a416882cf05e216bc46b82eb05b10bc647482d1004a006c16790550fa2040c0798d41060a34fa16ec21f05de2424167815f016e0b741788305062236342d885af1b1e364431e864d1b2618446ca42dd843e0bbc484815f016e0b742d885af1b6636c4308864d1b690bc616882cf1b0e0c746cd85b10b5e36746cf863d0c9a36843088da285df0bbc17882d10cba057c05b84051b320b742d78db1017a23941b78d2685e30bc415a840502be02dc16e85b10b5e36cc308865285e30b4432e866b112209bc43c83ff1b320bac43942ef82be02dc202839b016e057c16e85b11b5e0b3c6c588c5068e030c68c4225851e40e205bc0b704490b7616882cf23e90b6e17588d683130624330865d1229062648d86671245057e0af82cf05a2126c25182dc82bf057c2f382d102be0b6c182831d1b36184410f8403080a12a4251849b05a212b416a88fd11d224241f8865b08de243a0afc2db043e12a4251849b05a212b40c482ef060a0ffc47e815f05da22ec2a789090a4a3672177c15f044a087c1cf42ed859e0b548aa4189859e0b44251849b03120b768fb850f1b59062616d84a909360b4416782d5060a06240af83c3089e153c16e8d9c8313126c16882db060a368410f84a9059e0b540af83c30836113c0c4854f1b3a18f448a89090cc2248a16ec8b711de149447a407d80fa435216dc2cf0936128c6c582d11b0e0c442878d8c84df11bc0c4421f859e0b447b2821f016e09bc182831316ba071a16ccd8704eb0c746cd426f843e02dc16782d11eca09bc5b081c684df087c05b82cf05a23d9465c81c6843f0b3c1688f65043e08940e3c2d305aa071a112c2d1059e08946c58d9906063692112c2d1059e0894187831b1f5d089616882cf1f6e0c247e3421f85a20b3c65c8b68838f11fc23d8436816f02dc16882cf038d07961908c30838f071c6c3830b1b11071e18b83051b2d02de18f80b6836f0a34633418985a20b540f2415f889a17620a4c7250691051e22b845511a103a631b846b2015035683b87be81833c9c7a640b785a20b3c19283131f5902ce2168c6c80e311ac360406f818a02fc02fcde902e6069c7b8405d892a127c2a940539b5a35440c28d6e80a30f148a883c6806306147a8402d91a61f3404e8828800b40a42258144800700c40028ca1005a000c740822509b21cbc210842f078d013630483f080630354001402d80063a04130826f220e00140018e81044a014467b804d1de600c427f8cf9096e170431d82cf0c7213648468cf509b6084c02f858b005a1422028c04d00063bcc018863b059e18e426c908d1d02089426d82130092017c8d880511a26345425a863d0b2e1424847848880a3000c705833f009246c40268ef3006213fc26d8707033e017c02880530b2e12d429687650a11014602f80031c16013431b858b0c9a0e6c57b404d80063bcc01884f5000a3052018c00500061c1c17e80310c4633b2018c00500061c1c17e83e6805b1d8c3bd85d6800b000c7798e810e0e0124139826104de0014016850500620ee41dd8e0b045e01ec02e806100c6448c17a861b0a0500c60018031005a14140268e808063001400184d9084210bc33e8030805b00148c780031de63a0438380491c1600b464e837b04e60984028868100f60174030912307a63032028c26104de013e2f7822e805b0dec0018e0b000a463c74084d90e0e01241398261085209a4397878500f60174030912303ce04ec17a8cbb18c2321c66d8c1d17a64834684400580060014016804f247a000c7798cdb09ea31ec0be8c56809f00b400280710296000c26c85230a0a02dc016c003000a13640a584c516c50016016837b0c76000c167863909b200148468ef309fe13d431b85bb009e06246848d0f0b2a01ba027c37b0b7618dc6438c8f192a415c037402d86f618ec00182cf0c721364002908d1de613fc27a8b6f16ee2dfc82b83690b7618dc027400580063bcc26c8051000a2d5c0a3859516de13bc5bb400580a200b42d385950b92000c0028ef2805b01440018ef31d0202cc0168c86816713bc2c88c8e80a3000c779805f016601446438c4b09de323c1b4877d1dd21c62028c05f00063bcc05980c100a20016277800480a301440018ef309b6))) (q (q (ReplayFast.packedGroup 6 0x71c32e88e51196108440a41c78e1a2314491880f08b248dc3a540a580520e6c0148031038e029400d801305a60b3c17a807b07b216ac63644bd9b5218f46d542f5915a197445840e981d2248c335889081d3199417a40a5805200c4052865d11620e0c47240a586f6071c456838311c100a625e8719187a1cd400982d3059e008439780e9005202641cc80a481d3112c074825f205112f639a8c3d0e3212a424d855108fa12fc25e846b02cd11f6254849b0e5a154a1b2c45708f100a631b846b08fa12a424d855105a60b3c805836500520e7e1cf8915101e14a4462477383260a3c3b5c0c3038503a622580e88e3330f438c8c3d0e6a12a4251857903260ae43b580b503ce11ac00d900f0ca91dae2358637003600ac23e900a8dbb0a1c36e476788b2116c3f047658a521f8a3b1c15f02ce02dc3b0c4bf11611cd60af872f82ce12fc61e472d88a2154238dc661114d1c660b384bf897e0aec0f78031097e0aec23984a90946009400d80ff0276415405785788e2f037c39d47158a5a41da389c43f0e1114b635a84ed8d52468225fc6c9056a176415a8031004a006c0f780fb00260394251905f05da1c2c21f84bf10b21ed4426884720ee10041c386b2897f037c10485cd1c8605dc72044bd8c6e402c133825f0caa184c32243d985a20b3c1ec9191060e12b618a8d8887b30b441678fad03ca3f2206ac2bd028900c601882bd08ea0b5425f80d50c26123a06ac03105aa0f6425e843f07fa0b54276803108ae0e0c23c874f0ea21ca43548ffd01ae1b9406a866b11ea23143ed82eb066612b482a42d5804a004c16782d5089e179c29644bf816e12f633588ac81ab00c422d80d507b319ac47042db85d60dc206ac70d006203541bf803105b619ac47a42db88021acc90840d58cd62312040c2b9097900c6018839b01aa020443982db10da219c19980b7080a10241ec887905d612fc1fd883c897f115c16782d5236a17bc445828b08f21d3c3a887290d520dc408f855b01ae412420d83ca87f7115c38440818062128c00d82b5018a020405b83fb017a1c4c81e8c390b5e185c32943fb804a004c16782d5048e188430d80e507f50206018839b22661c3415a81ef01aa228404084550802091c3848840895b156c1b843d9856a0aec15c887310da219c43c87bb103e0ccc04e87f287a30aec0f74081873612a424d8867112e318c147829101861fc42ab908b115900c61ec867907b2009415a913301aa126c00984ad059e0b54072821102ca00c41e88c63051e020430e861707f70f2c20d875681030b3c1fd83c8806305cc251801b027a0ad482f8637002600842dd85bd097e15c40588031058609dc040807b018d00c60188fa087f712a424d82cf05aa0f1481a841b0aae195430885bc87b3035443983d90f760aec0f7887910ce0bac15d81ef10f20b44012801b22ea03c475a43d987b20b6c092887308ae03541fe83fb10f211e43a790011e250b6e21e843b11160b6c43647138ae2122c80781ea8e1b10f421d88c48e17115c22d87c48e1311e439691a08d671acc23c46e5859e0b54349c44d0795051e155922c81ab1a4c37280d5056a07bc0a388d10802037c39d813d0f89035622b838323421a9c800813d01a91a4e34986e590e60e0c43346938cf2211c1c188408cf30a342fac2b50b2116362c688b30706225a2ecc28d0b2117260aa8599841217322c8c247058916361c4837f1139161e06f810e87cf0f9c43644eba0ea0ccc04e837f2235059e2758013004a059c16782d5089e14b68da80e50795148e14b85450c85142614b912e89d7179c0b3442f82aa07f476a42db8736071e22881c682cf10bc0b3888109d6242413f82db0e0a1aa466e86fd057e12a4251849b095a07f40fb8b65178620b2276c1ef05760fea21ac4351f3236021fdc2d1004a006c16a846f0c0e03e41fd44eb853e0a8c150882d121e1a6c3e844e183e613760c884b7813a2782246c38122c910be4808167110219a4484848d085e46d425b448d89ba12dc0b38881120219a424644dd9202059c4408663121e059c16d80250036051415d917503de391407888e8885f12b424d84a3095223f40b3888104060b6c1e88e650a0e228a1e8c2cf0c3e188c1e4416785b612a4251849b004a006c00984ad085e0f44416816711fa039481e81f9193d059e21780250026039421788530412059a26dc54522f9059e1e8882d085e214c14182db0946006c0098167043240f40b58e57030601ec696416787a220b421788530936004c372868902ca059c152818f21a5059e0b3828f085e214c14182db037e06f42a2808712121114091416787a210bc0b344cda2d608620b3c49b0026059c401882d10a6128c00d903d098b05540f8816b1d8913068e286a6897b15c40f643d1885e12dc25e890f11ae0ac442982db05a2009400d81ef11d203fc09e80f108ba1f44104873b1c8e0f4472a44bd885e214c09e91a50fa112e6076922e896f009400980e4896b0ad40f7449381da3912217c42f091b46d4484442f851a0b6c38286a72002091c631813d199d0b6e00d801300f610bc06f885305b60b441678247086a228a217c0df10a6035c217890905b60b4400d8013059e337424688a300f610d430d848f9ff2051216dc2db0857006c009807a809f0b14131804e85b70b6c215448d81ae) (ReplayFast.packedGroup 6 0x82400c8139039604dc07c8e4501da03c411c87dd0fe21f1a09bc29b029a39645f482b7057604dc41b8df703ae074433f82168397072c15982bb1119072e00c802301f2391407687dd056a1eda09cc0df004600443f080e5029e1f9c0a88beb04ee0a6c0a68e590296393c5f4828304121294257864b02721eac0e587050cba1a9c35590010de61b8c5fe821b0ba2124c3e6840d200a183c3144493829a396415982b7026e206c0eb8df6839700640118887056603e424987d682730a6c14180df0412053c0a5865f0cca198c09c86a70dbe1bec3b6811b22420afc21c80870ba2069c32281bd101504e632f82bd05360a0c06f820920021bcc5fe81390d561aa437186fd22420afc2e881cb0fee19142258145056e20a23fbc7d7056e20ca09cc76d08861eac3eb89051182244420681390d811fd623790c68fe3181c73641418282197442747e7829a052c6268c2d02ee31c23f0c151029617bc11647db81be1fa23e8c46b23091f2e22d846708ca2c8228fc6050c0212a4829441f8a62107c824841b084e40a412e851e883f09641329029083e147a3e2c381226916ce0f685b303cd1efe10f8d868f771be438247b588b61ea621f84050e110dde17583768f130e943b1900907e91e1e0cd8dbc8c1b18142ba92268c17183430583d8816f064c0f39013016e06f22acc3c70ab20f0a3c2c46f0ca11e0e22584690906414c2f3900502ca011c8d8477d88d6112c32a83e7209106e69109074836b06d40dc82768ef3191420d84230caa40541ea4775852e341c2a590290a720f621f3c4f7205214541f3477380d20bea3b3c7ab20a6096c12c86a30ca615b4254476388d2353a3b0c45b0ffa11e2009c013200d1d7600990ba8e6b004c8f2471b802623ea387c01317891c360098b448bd7004c2f5470b80264412372c0132211178600985e08d87004c3fd464780261d722f8c0131395178e0098b78877b004c1de43d580260f522d9c013239116360099162897f004c3fa44b18026466a254c0132329128e00991aa8937004c8af447d80264232215c0130be110a6009864687cf004c83343d9802612c2013c013004d0e7e362800b0f210db623786070ca10d1e18690810e1d0d161a28e3d06d63f4a1a2c36906da38c2169c00305a630ac5ca81ad19150d0e001818502fe309a1a0cc010df90bd60c2817718c10bb60018b4f03522dca169c00305da0b4c61f42ed8352069c5d642d383562e32168c17703062d4a0c4c003189630ac0bc8b5682cf059c0c48a410aba29120c4c5630ac22cc20b3cb1b146a157c58b4165874a101c1e1415f89e200d428740958026024404a40e983fa080c4ee40b78026134c8e44031801e427a010c021006237a41a08de480630d141a38fb680433f7c6f883431f7d004e009813f0042059a014c0af056e40da009c0130bc6004c0af8144804b0adc87d4021897e004c074401b88d61942009c189003600840a181670062126c0128013027a03e403d82d3005205945f382f500f202dc20482ed1a7900a6010828f05a60b1413280290026006c03d8ad709460b4481e814302ce06f4061858d0e310b4e09e814302ce00c412382d3116221048d287be85a7091c014813d0286059c0188767087e02dc1fe86230b760dec1f342d1804200a425182b10326275a0e3c0d7023d0086010837b0286059c0c48031073610fc16891330e6a02dc1fe84790ea21aa43ba865d038d06260a18167226612fc0c442cf855e1a52052d139014a06140bb8f2e80b70ad4329402180b60084453814302ce19843b040218042016c0a18167097e0b3c2288188859f008402d8429073e02dc254849b05a60b3c1ae855105221b0a1cfc39f07b110a6010805b017e0b4c167835f08fa0d821cfc14302ce0e0c1c788da80b70084014849b004a004c02d80b70b7618743118163246a039437242d188b21c3202dc14302ce00c4010922905e900860a181670b1a00a4251849b00b600842dc850e8043050c0b3805b0952126c2a98557004202dc1fe843f00260a440b1861d0c4648d416282b30e160f9a010c013004202640188029116210a46f6864d1bde18646ef405b8952126c02d87730aa5016e1cf802905a20b3c7e58fe71f763f8c183877300b63dd21cfc39f005214842d9877908560f621cfc521005216e4290814302ce0e7c8d3861d0ec602dc38d47798fe2225c29488a68eef06b40d38f748eeb232c3a588148ee700a42dd473585ea059a397c30d064e361a38cc1732406486225ec18302ee06146af40298052059c206815e87f7000c0de42d59d8e3b540be8d48814b3c7c0bd8f54805300a416a813d00520fec22c80a5087e197438c87db097a1cb67a48478897b101425e4719805244cc16a43e788f21d3c3a890010d52468483b87b485ab00c4074c2d501d102961fd865d0cca02941f387192266231238cc029071212f601882d505e90fee1fd80a5005200c4465872d0e3216f4018801b002622c405b861d20a6248c03d807909791cb60148031014a232c1fd85ab0062006c00988b1071201ec1ec471986fe2392386c45711c90fee01485ad06f600c438680e9087e1a4438c80b707fa0fec22c86650e1220f21fdc8e507f6218a38cc8670cca22c2386c70d005216b4227917c8e1b00a401882f5016e0ff42d6837b014a12a4251857f0ee6)) (q (ReplayFast.packedGroup 6 0x1fc63a381208fb71f6c446866111051f762d681ea8e6b1d240e543d384fa110c08f436b81be1eea0f4c2b903d10bb60a8814b052608aa10bc2ed0816085c17684690022052c00f81cb0fc20964149836b053a202c0f7891f0cc6244436088c1013247840458de30db606a46e5436b8396085c3f0829304b20bb40f7836b0cbe20421b5c1cb042e1f84149825905da11a4008801f0cbe19a40f789170d82231c04c91e12115085e1b582ed07a6072c39a85ef042d1cd600c802307a2185607c87fb07ed0f4e1b582ed08d209f400c8023053a0f4c15f8203122204fc1ce80f9092745ec24143d383960bb41e7827d0df61bf480086a90bde21343f8436b85da181c30a8217123e124c176846906d5085e234821706d71b0425584a5093a12bc223873502c90d1e1b58346872f05440a590e485db1f742358859081a0bb482484ab094a05340a78447237e120a176c2b904b20af40e5840d08d6053c0a587e107a60e5c30c80c5018606f4176882c872f11ac1cb48598fba21561ce87e6846708cc310822a8c27186c30982308fe304fc3eb47dd894a12bc30781cb0046006407f814d0296215414987dd11e2247c2fe80f11d123a5c0bb8ea48fbb072c09f815102961fc432f88f70fba03c4230922f01ae17bc119485584fa215409f87f110b6197c40888590fb9216e40587d710b307f45d3485591e2197c47b484f88b641da3f4c1f3057d0d0e08a8342842b1fa40088023029604fc41787ff109e039441480df053e07cc0c88e4d17ca39a415f82152109214e0f986da83d315c40f4484d91e241dc802840f038d20de0ec81d51e4120be0a6814f056e21223f4c27904f61fa2402c61b1ff11ff632e88868fb719b433289168b2319ac332891e868718dc15d901485eb199c44142ed85da1f9440d8201105d0bb617687eb03f62012176c1f303ea220a09cc2ed048e04e412c813684733d6c74c82391e3d04be2b1809d025d0bb609c82b1056a0acc14d913305da202c48f885b0fae20cc0c886330502082433f86b517f90bb6176813905620ad414d863105ea116c1a1885f102220dc1428191041219fc35a90768687197417642f585da04e415a82b30cba1f72176d133039604e415882b505361ffc4858829109e24140c88209050a18cc37986a705a711143b642618d4e40045fe41398b2204e431a86370396098440588110cba1ffa130c139029a052c130852105a602fc0c482d105da05f46134261827216440e5826105ea18641a186350c6e052c3fe891f120a216c330864d02aa1f6c48847fd827216440e5826105ea18641a186370ffa217c485843d0b911ff625584a5093a12bc0a5865d0cb6193442788fd02aa1f6e61f85ab1885098609c82610589164609c82610b210d0e0a6814b192a311c0bb8c6e85eb05340a582c3190e30ac0bd8c4a858705340a5834305ea30ea09cc011029e00640a8801f02720a4413b802f005614848348098827320f43fe884d05860a3409c87db0fd104e6146814d029e0064011885510a602d409e87db03ce04e242ac14d029606b416a4853829a052c42981a905a9214e0a6814b1ba6345c0bc8dc8909b05340a781510296121c13b47fd805e1ff480a4849815e079a40bcecf02fe3c523fec011003201ec14682c3102e1f6e161828d0022008c09e80e50fb61ff2423c2d51083359c0bc8f1e8ffb006401180f90ff91f6e0a6814b05aa008c00880e5029a05540bb81830fb634b23feccbd0ff9205e0a5814d014a12ac24e885b0fd2050c4278817107a48c42a885b10b56197438c885f08ee194c30b8f52907b004400c807a902f052c0a680a5029e07c40ff881710aa079c0f480b90b5648c2416c14d0296310240fc14f02a20a3c8fc800104ed20562a6829723f1203e10b8493123d0e5e25584a50caa0e5c3284809910e220c32d888c900717f472a47fd829a052c16a8e5f02ee39623fdc4a5003241423fbc5fd0af91fc615082a30fb9124e3318910872f0ae42bc42178cbe19a448b41cb8926050c0e580df1076216c223840d042e072c42d883b08d60e5a3e9c39d0905124e0a1813f0046004407281cb09261f4c44387b70e0a1a9c800840d0fee478a3e9c13f0fe21f5c223840d0cbe1f742358483073a19a43e947f1827e006401187f1081a1fdc47880fb01de392c20188a88fef111c25584a5093a12bc23483a509060f141cc87348fe30a8425280190cbe111491686690fe212041ce9051122e23ac30387628fe31b7c47b87e788d61ec6223840d09051b7e234840b07a5124e0e5883b0f62216c223840d0e0a1a9c8009211109211a41cbc66909060e7442a42178cbe217a0e5c40d0395075e22586c1072e150c8ad41cb8896004401181cb090610942f390908397179c22584ab093a19048ac839d0732154a0a0c5e718f104de3f387e1026e050441d81cb202a18dc31a81d710bd072e0e581370fc2050441d82bb10be1eac0ebc65f10b5072e3f081370282008c00880e5029e00640a580f90f6203b47228e7d028a1034755810b1a7a02fc74c81bd1b8a069c3ed41418fc204dc01187e7029a053c00c8151028209dc15982b1027303e43d88139102d05060e5863510b618dc0a0885e8397006401180f90f6203b4606413981da05ac7464137829e1f9c0a8802300221f8407280df17d609dc0a68e590506) (q (ReplayFast.packedGroup 6 0xa8430e8921115e0e2c3a4814910c11876150846b0c3a22ac1c588df05920b2c2328373106a0ae48c081ef0ab623cc1b8904d1e25187622182a10c3a1b943878749059a206441f82b903de3fdc42585f901da100c34b470f85420522385c5f91ca9052622182c705961db436186ad0b3e0522372c2a103f60dcc361874910891b0e13e87470ed90dce04e83728c3b0e2c1c0889a8c2b021c5df88608c1703c443345eb9192198c45e45e18896120a2c8c48f0e720f722c6c725069d15f609f87b88a3f118c3e1437385920b2c2328373025912fe16682cb08321af409544b188ca119c47144af859a0b2407983dd0e821af478944ab8cc623b2254c2cd059203bc1ee4395872a205a252c40b0e1d128e0c98e20893b064c040848b016a181430081510385126e3b68c130af9123e16582cd0d3911b629b802285ff01a417f41b59bd606d2215c06321b510a62a3902087cf186432a43d587aa2bcc3338af887b3066404243d58cc2196c57843bd827e25c21cbc0af03d50046008889c8687004428f42f580222242176c0110c150b5600883e6858700443ba42c180221df204ac0110129004e008801284db00443ae4239802217aa115c0110e15088600886e4842f00442f0421580221b0a0f4c0110779072e00883d482a300442c6414f802212fa0a6c0110961052e00884a88273004425141378022126a08cc0110e99040e008842a804f0044214402380220f6200fc011004d000e0018162803305ec74f4011803e006445480110e6a0af42558145105e208a00fc0190022008c00f80b90e6a1f6a00fc2d50032008c4418011029a052c39a801f0fd607fc62088090c32123a011c0110c6a21a440f82c10231007e0088019029a053c0a58297102a06f442c80c30e31006641e80110ff604e439a8019004621f416a801f03e2206c4178144804700443fd8735003204e40a6814b03fa310416a861f003e46d410a8144803f052c0a68c410022188c00f84770e3216c4829401f829a052c8f44019829a052c3ff801918820b543f7862300f210146b7401982721fac3ff81f70cca1f940f488108023006409c828f020604dc00882c3003d004609c801100461f84072828f23f221a430f86231d9a0f22081c103003221a408cc0bf05a9040e00c814d107a062400fc2c1103d006611581030442085c081801f094a127400c84af02a2072c11c863703d20ae4441840d03fe046438d87ea8473007c0818217105e221c44682a90396129400c8023095e052c3db80f901da119c5fe922f0d6a035c354883b0a5e17bc80287eb034e21d43079126842f040c10b82218b2207a417a4103803e040c0fb88330cd620a2081c81b003e07c43f588870206164443e883b04921a9c14990010686213c3db4103829e052c0f887eb029a006401181cb052606f40b5813f017e1edc07c80ed1cf2060c69c401f829a052c458822b003e088400c80230c32188c30a401f8442007c3e388f1119a21d413f8465054e00b615f900320ed007e110801f01fa040c06b88ad029a052c43787b708ca0a9c0798e7b1d1605e463e401f85ea0884081814d0032052c00f90db0b221f340f480b104da00b411c866b10b508e6419809d11b90886110822b8022006403d82d48443040c110813f0b21088600880230686088407241038032008c11c81030b2208ac12c916884570064011834301f1040e11c814d029e0064011814b0396040c07c80ff08da45d420588090d82085c11583970526187c0de80bf188108ae255849d0022007c2ab809910821fac3eb8ddc8207072c11c814d0032008c0a8814b014a08ac11882ed04b2187430882171fee202445986c108da11a408148b38022007c04c88411ba908e60a5814d047222c641e8c408473053445886230c2e08e2458c14d029622c476e8f2302f220f46b748b1829a004400c814b1162393472b817900f634ba458c83d0ffb041c0858d3a8fb71ff43ed4869829e052c86e81388faf221c29588688f9b1edc3eb866b0f9922b639a821691530af4404c7db0e6a20223fec01900461ff40a248a784f220b23edc4ab094a127425787db10fa242c33188fc85eb12ac252849d095e0bd443e8a2d1209228e0458b970e952166441887d071a21a2420c7eb011621a23fed17504850bd63fe866b05e91ff6443866d1221164667085910ffa223216ac14d02960b5442c8840914342ac90547d38b7614542de470f88d21f4a0acc1590e1d227622785e720a614f429886450c4a096c285909307b1225e2208333083119f6007800b01fd00ce33e80329123045c24d82708ecf3a041b0451f8a3e179c3b347779cd604146bf41b58eee3762001c0030369108e08a8c028233108c08c421f8626087a0f2c31903c91da60fa8768911716ac8bc4141889e05023b1c4070ec5059622381648bc709942f148818006309a43cc003169d21ce0018c2a835f0a040d74825854a2092436c2a5173d095e140825690cf09e489f4863852e2e022f1c2730bc5182e237860b0ca9153614b854d223920a610b88288ff70a5c3fd485f812e2f523f0c28f048e1f8242dc81b013a21ba41dc445029e052c297876d010e403441d480f857209da404c80f101121660a6814b109b0b540bb81831aad207e40f8138905b0a845d3480b841244823fdc54523f107a60a6814f03d1) (ReplayFast.packedGroup 6 0x1dc420c847707ca1ee489987d888ef21dc89988f287cb052424884af1e260f9423b86b90bd61a1c2b28734883321c41c8d13311bd0bc60a4843f059a0b2c20c86bd07220bc2247c38308f10e4625a81ef0f7221c415c87ae85e3052421f82cb059a106435e83911e26052421f87bd01e20bc21c8d0770f910e2e1e88ff90d3607a43028067006a0c041c8838b027a21da1c5c149087e123c39590550ab63fe42fc838b08ee1cd43e14391858e0b246588cd909b231540bd8c32860340cc1808069048509560968149110a12d4476845504aa17e407883912266244a1f2c14908aa0b3416483e484ab05240968885096a23b422a82c905963fe402d87d50ab612bc78988d908ee1c6a096c29d029219b4332866b0259052e31a91b30d220a542f4841d083614f429887790396098c2e786510ada052a096c12d04aa052421f82c70596248448c844f20a646d491585090a42218446488132342022c2c686ac84ab052421f82cd059212a4479840108aa1c3c7fc85f907b60e2c078874104aa1bc411f44a982920b341648343236a23b442b8401095246843ea86a70a0e3fe2096c7c703de09643d5812d12251f1e49089190023414c20480110a7a14c43bac6090c06008a1bcc0d7028105263ba81490f8e21fc1bc890d0c660b34165865f0cc6241c47f87cd1172110c37a872102921f5c40087db889e14223ebc443058e0b2c045834f0f9f148482947cd82920de448687c710fe198c47f865f2456241a3e3c14906f2243431982cd0596235423187c71172110c3e647c782920de448688d508c618cc16682cb0f8e241c22287cd883204f435e8bfd0f9d1f1e0a4922911fe05241bc890d2266196c483477582920de43ba890c897f017485e437982920de4483834311fe44cc43f87ab052e2004100844f2366214425f88e70f8e229c3e747c782920de4483834311fe44cc43f87ab052e2004100826d11720a7436d46f787362eea25fc1490c0e11bc32a825906f21eac483441f8ad2107a1bcc14911aa12fc15d84730caa41242fc86070ab60de447344bf82921f3c46a81490dee21fc15084450c620b3416584650d3a12fc35a907510560ae40a481ef01e6239a37bc4450c62052416682cb096a239c37b87cf08c21a7435a8f128def052425a88e720aa3fe42ad85f911aa0de62228631059a0b24165845d0dee0e4434380e7171e0de21c8c4450c620b3416482cb07210536238814d02750f960798f1320da0f923bec6650ef91f0e20088ce8f830b3416587df225a41da3dec4010f911ede15d81ef119d1ebe83a881c8efb1984442477588c623523a6c8f3096a2222096c60708de052448382c9059646141b68ff911be20d43a6855b0fb2115c04e8379209a04b239ac2c90596115c1b8471d8ada0db2055c2c905960e1c1b840a78156029c00f457d870e21c2283c7370bf20f6a1bac16b04810cb60c88374829305240a1857d065a05240a1887708c2219420184ae87170b341648734865b102c0a482c90596050c196888f0a0e04fc3dc887108ca17ac40e91830ab60e2a38dd04d06e117ae15583728a0f050c0a4832d111e2194283886b00e222141c288708a0f050c0a4886506fa21c2196c32d06f61b7a196c143029217ac435863310ca0b1c16682c9059604fc3dc844308ce1a7438e8079065a141c442861d888e12922f5c44908d216461cc848289570cdc01142f1859a0b242c8414982920bc409f840d0bd6111c88f84ab119117ae0a48399073a187445e44ab87320bc409f88af0bd6100c25545eb8fbe12a4255c6df11f10bc632585eb029204fc17884ab0f8212a436f88b489571c6c178864b0bd61b7c254865f11e648ac255471b85e204fc3ba87c90cc61c6c915865f0e1d1dd609f84490ee90bc622382f08eeb129433187d485e3192c2f583fd05e2192c0a487750cbe1edc91587af0ef91ede479840311551ece2dc85db029d1ebe20184ab11f11df64528663115d1dd644a8403116917ae0a48399073a17aa3aec72906e11a5e80c851b08f918760a4861d0f810f0606b83d286970be417d849500160b9a0a4c44702920f04221834b08d6103416482cb09060dec09f88d90faa0a842328373106246042ad83710e561aa4247876d0c62215c8da89128c2b0b9c0b2451f80da41421e0c8550697103419f834b096205241e0839d12310f061e0834b081a0cfc258c447090610942f390531efe42cc1e343c1827e0dec319834b02920b34165839d0faa119c3d59053052e1484403844301163b221a5c13f058e0b341658443069622bc3ef892111c60a84258863106fa0dcc44b86f710721ac4392874b0eda14bc1a4861510250d2e3ae834b06fa197c46f434b8a3e1a5c39086a708860b1c16583490696148404383c08a3f119c28f43c18c660b34165869d0d6a0f0432f87d887830f0432f88df0e961db404e880d10ba3bfc41a46978c66110c16682cb0d2e18cc16682cb0fb21f0c22084630de91d7632f88aa8e9b0a7c15087ae8e8f07cc14f86c28e6b123c7a5471b827e12a43ea470f91e612a43ec469788ce1bd2254c461095241b4908438b86e2413483b414982920cfc30e4149827e19a43ec87bd07161d243d9829d0291187633486630c3a230c464846b0e92210c34b88b50dcb07bc12c87aa8d2f229c84a81fb0bf23fa4410461d8cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2612442c40512e121be2a08898906f21bc41b8e2303a6386a441c5f701c633aa43fc5250a5224ca43ec0bd1c3921de14885e90d222f9c2ec824704c632220bac17507e121d63a5893490e324e42ae894090df3ddc7a281d11c71207609e87088f5f19b43d7400389a6000a2d0c37f1039045e2d081168fdb0a0c3f6456d893e15b23fbc2a90fed21b617b906a89472f9c25147f781e21fda435c40d0f05219e0f986c28e1321ac38488670cca21b41c187c9160121b63e48adc90d71c24433838906fe19943e48ae490d3199433583d1164d219e384886590ca2aa41c18a9a90cb0e241bf8a9c90c3037c917485d86fe214242dc74b137921661bf838d1571215e42b8aaf06fe2ae242bc387071a2aa242ac84508f1214655e865d15751c2638486c8909706540cb833c90731d2c3b689a88e131c2441c86650cd6212c1e88a5090971c24335866510720f445898b270876115c332866b108a210c23c4845880a2be2421c27d053e1d6c345884183ee0afa41cc70907a2199433688390022293a41cc7090cda19941e88839107f004458848398e120f4421d866d0cca19dc41c829f13d207cc45186c30a421a44542483980221f3c4fd48359082286a384c8350e122aec1e8865d15791c2641a88430e1220fc22b847107a20e9420488390cba10844e3483986662b444e2874b0d4e1e6439488389087286c1e888418cba2872384c8350e1220fe1e887ea907b199c55747098e1210141e8883b954a197455347098666115c8e6847108f21d3c3cc872907a20e94204883915a2115c8e684790ea21c8c35487090fca17bc2978705010e035c1e482d722ae148470581c090730ab42b1864f06e217e48b04835802220d4557866107a22aca41ac01107a220d433b88390f9f1f3c3f14839938619844e348359572198455e48338cc22972418caaf0cc22aca417c9fb0a4a27f2415d205105330d42f68022904310245fc4609903605ca281c6090a051b6670586d9037d207e0b8914f09ea16d240ec4572269206e7a18f2102f63dca40cc2a70ec1205e2fc83f084df18dc13747c3898e3f6a2bcc41b21610fce85e87c30af105d60ba83f28a9f070c3f7854e902b1e941e34395872a3b74791817b1ef1204e81781c287ab11d41ea8af50cba2bda408cb230cba2c923fdc62d0ff618ba218c65d161d0eb621883ac901f38fc1f8480d83260a3c8a390208b3712546fc458fa132045c7f1858f1fcd045e2c4859b1fc9033e08b80ce901316ec3e9857e900f18642de48019282197449f47ff9456197451447fb89ae1dd2082ce751b4a041475d47ef8386134c0de43ad87560eb45dc80228fdb082406f821a8fd72ac432e8ab28fcb298432e8a5e8fc30ca418e8d888fbf10143b042f785ee19b4332866b16750bde17b865d0cc22b3217bcacf0cce2b42026c41d08361824026862505ee1b123ecc5bb0b721f5e28581508fab17b4286862e8f9b0e941f8806d215107165f981c48f9310241d2846f0c0e1fd43c2900907e11f1e204913d0efb1024304877c8f8b00f47fd47c3832e070a3e0c6370326203a3ded0ab1e811ee66be8f2b02fa3d42108c4950932125c108907e8f6f121482447af8cd62c3a3d2c41d1dd5089e31282270c5912b68c881e5095a3eb23bec3a504721dd41718b588e9b42ac7fa901a8e6b05ac11d471b92c619744b0470f8ae22d2237ac6cb132e199c4cc46cb8cba19844ca456d839615b402d46bd81be2f8a33dc5d122b119de14b87aa81a303440f345458922256a291c6dd137d128e14b85450946148a338c54b039519460e592268587152c1618d07042a181491345eb8c0208522c6c58d0cda1994598458d95821984562457da0ea2ad22b2c45b08ae25f20efc16b03be21b42ad85f900b502ae32f89f0801302ac0044531815619da284c0ab0cf5040605581008a0f197c52244d98cd2197c59844af8b76142c4eb44a9856e04ea248c2cd156911de333866b158110668d08a8887ff19743358ac487cb2b0c3328b3287b71984599438b87162cca1c8c46516290e2e3338b3086e7198432e8b2e86931ad435b867f0dd643ca166c46505990c0614b82c085e305ac0fb8f1e85db04e42de404f848e013a166c561013a41d482687c4859711641bf8333059341d404e856322350b1e365907681a3034412fc06b01fd095627b90bd0d21052627e8300825b11bc12c825f2092146c17640bb889e040c32040ab815604b412a8921017618c40a4843f0fbe116c3e040bb827a02ea12ac12d029202ec32e8149059a0b2c8cc86b5027a2ff43ec412da26602ee055812d029210fc16682cb111e18cc22c865d0efa1bd444486a7089e48ac284886b0e961fb2055c12d04aa02ac25a81ef07160a6c15c82c9103a0dcc43840ab82920954333812d058e02ac899874c815704b412a81490cce1004163814901560e1c1c840ab858e0bc40a4843f017611e42fc874f00b61ca42ad80ab08310b1e16382f110ee1ee4257887702920ffc43242c7829210fc16382cb027a2224164844f20a609b4431852110d61fb464d8348859315f40a440bb829210fc16682c901760f6a178c2f102910e2e25a83d10f710956096814904aa0bc622a845b08ae1edc3dc84b50f91095612a812d07160bc41f28631025a0f3c1a1874c87cb04b4325825507160bc431886710f4a) (ReplayFast.packedGroup 6 0x260c2b1914a8597485c21d8ac31666262c83b86b50d521db454581b714860b2c58c47ad850a197490b87df0802197421d87ad111a128c428889981de225e1bf8818911b10040db8897130a22344a94897880210ec077881906fe22623d6c4010cba10ec3d684a3143a214407782ab06fe1d823d6c40108760a3c3d6847906fe261451e889901de41dc15585d9048e1ad41318265112d1eb6147874f0ea240043549077116e176412382630f591f7e21d898d054e03b43ef8aec84bf0aec31b8193174602bc121825f03cd231e0f485410a1a16f4061886e918b0af436448c3938a199c4e148b1887620fa3bcc74f0ea2400435488b08e6b0a9439a454b852618dc2f486910a9614e43bc41378c6e0ae45d18193052602048a680a905ea04dc8e3870c918303c420084551ff217e41f191a114ae0bac529449d851e1272458c8bb20ea22c245fc76d129d22f606f8a0291771db453e48b98eda2a2a211c7e316350fee149819307f6108a45bc76d12a522d613c81fd02aa385c129821891671c4c50248b18eda252a453c37f163122261bf8ab4907f1d447a488a68a5b24940a7436588aa115c58d4285850a0d948c6852d0cca19ac336883f162514b61b2918d050a14b441880110fd521a6354875110ca11e241ec76d14a91ed641e8ab08a5b1ed414284b50a5a0fa689983e88f6b0d9438782850a5a1ed456e838316011ed61b282850a5a1c3c0db8a7b11121ed456e452d827a0d9414281b70cba44cc4bc80ed14f214b470843c38eda251a142c3c311620a141b2918d10b30e341bf88590cca2c92142c36511620f0c1bf828500221c3c43488508aa70f4443643c3850a0d9415b80af18ea03dc07a88b10aa611d48c6886d078640dc09b8297203202da458c13d0509215642a89c70cd627f242ac6650cba27122a9c28506ca04f43878553116222cc335801108762c9c22b874b0d521d4442a48b3957a1f8c290852b20a62b42458c0110cba1164332843b0e961aa43a887451549154e15b80af18ea03dc09e870f116222cc3358553002227f2459c70f0aa6271a458c2b7015e31d407b813d0cca19742a980111389154e0c98ca48a2f14a4566444f88ae116455e43c38c6a11c408a83a50812113c2f384370ab20f0c81584d10a2e154a457c8af138e19b44fd48af8cca19844e148ad926214ac4ca48a590ba11e2447d001109d05b60b681ea8e3707ac05e85ba8e2b02a4056801e850b0a1436446cb8d96199433689968d97257c330896289471c6c332866b13310a161b28285096a128c38a91330d96266238ad1330562176425a871516762a641c687b507a91c5622d85d90cc21c5454a44a389460d9414291330562176425a899912a2260c1bf888e89470d9414288ad08b60ac42ec84b5087622bc25188a4915f116c15885d9096a1c5454c48ada26610ec14283650562176422d8f4911560dfc23c840520ee1ad4354876d14d9229e35488a69157469454148a9903a11e2453c76d0e96249a44dc45b0e290a161b2865d096a226c14289350e4b14ac3f18984850b06dc25a865d1136254c8d086ab0dc61ab4392843b051e064c142824f130a1fb42e6833306fe18f40a990df06992296260889d8eda1d2c4db489b88b606dc25a843b1e9222641bf8479080a03b4153922f01be29ba44cca850e5b03b415388608dab1d0c36a41dd854a05ac0ee470983a2358a1b2c709096a0d94384872d146619748998a308e5b1c24899872c8fff1ffc5288667149d1ffe32e866114991cb61b287090ffe10ec5158389080a1cb409e88008fff1c241b2843b027a200415780ed0fbe1ffa396c45b0e590d9621f8364912b14ac59d43658e1244cc1b243e99622199c589436586ca0fa438484b516262224155845b20ee03b435a922f0d52037c2ea828d14f517568d0870514f6035c02741b18e96022c0d843658baa1c2425a83e906ca22540c88899048e04f44cc88750a560a2404586ad0f2e1b342e881b302a648d244cc4b5113204f44cc4899854a12d444a8191051218c43a586a70de6082409e8952912b04f449a4365896a0a3c09e8999054a0a1412385d904c626141bf87ad0d521d4444283648f5b35cc3824285827a0a3c25a8953050a082431891a10b9a1a9c35686ab02a61bcc39286e3031e1fb40de863d010e1eb44c245d58e120fa42ea48918a560a243a5808b0d5a1b348c545d588b622442ea907691230aac25a889101da1f7c57c48918556116c25a8895051e224412385d904c6099483b80ed0d6a225e354878f051648bc29780d7010e08bc86681c2912b03b43ef89d4912312d422d90770d6a1aa415580ed0fbe4684537488d86fe1c4a275c45b09d520761bf8b268e8b101423c43e98e1244cc384813d0cba1d144bc83e90cba2bfc1c18ada87d3116457f907515b6400420283e88fbf0e243ef47458e1244cc3a287090cc2197440e813d0d9520761658b228e8b1c24899881d0e891dae1c4837f15c51d16384865d0ed61164446898312660ccc1bf856301161d2c35386ad0d521ca4392875106e21d1423c830512dd223616589e704c21d2a3b5c28f081222344c1837f111e254412385ef0bb218a4132882104421dac8e1488f88b21c4c202896e911b0b2c5fe80ed0d6a1adc35486eb0eda2a0c12385ef0c5217e41ba4889827a25ea443c45708b2)) (q (ReplayFast.packedGroup 6 0x2c4c83b86b50d521752167c0ef059e197435b8a310dd617f41ba436b80ce001c1b5897b0786251c1bfc6a70dce1fda1b5c00700ce0dac2008285242e0dfc38b8a7a86ff0abc916913314a90dae077840106fe2c4c1b58a7a86ff0abc32e922d14f1019e1428007160e2aac32e91331609001e1428067000e1d94336866b0f5210641c491b5080211547fc85f90cda19ac21d80f10b4211e41bf8b228b4309f414e874f0ea61d6c37383ef0d160904088817d057d0e267fc85f90876168423a876b07123bd23b5c40108aa19dc3b545a1952a0a743d64419850a019c00387650f523fe42fc90550ab60aec336866b165e0a7420c854b23d627b220cc43b08322a24353849b0e52039c121809b0b422c5a3d4c8c500cd1d9615e858d057a11d4436866d0cca1d948da8a968ecb0af4200845510b21c4a1c6c279057d001e1c68343000d0fee12180bd0b790e361fd837f07120e3403343fb80ce1994142800707f6100421d845508f21d443548765236a10ec44e47658cee001a1fdc6650cee27c43e78b1a871b1994572425fa006071613d829f0fd1001e033866b050a097c4628ff90d3617e41c681e9000e100422a843b038a11e41bf8a3b13ce0a7442941c58e9e1d4437386a90e960fec4d340078a1a1504003840108aa10ec23c87130e9e1d4437386a907a647ec06b80870eca17b40ad829303891d9650583fb81e20dd21c6c69b1486229c14f838d10a627ba1c6cb1908ae231c54587a915d5097e3358665057a10ec59984550802231412f88550e961aa43a888a884bf19ac332881d04fa100422a866b0cca10ec23c87130e9e1d443a9875b15321b9c35483ef0d1647ec043829d01e20afc421811102fa294411d820707f5019e42d828504be2174033838d08761d9422a840108f21d44354883880cf217442d806708760a1456089c308aa100442b485d8cee097e42d806708760a1423b84550802097c46188578e961aa43a8885684bf06cc42d806708ea21b47fc85f9050a11dc2008455087621741c6866708f21d3c38980f10dce297c12f8375143521760d9885b00ce11d4436828508ee100456680f106d6297412f8a1908ea21b423b840101e23fe42fc84550876215c3a786e706e91f8e3f18b1690b704f40d9485790ae11e2408c6eb06e906ce23a81b30ef344cc0a24765937e1d9455a438ba08a257a0d9c06703660e2c364447788ee2b0a3b5c43b08f21d4435487130e9626ca1c5c2850716100422a843b0cf21dac3bc86a90ea211e41c689951156253a3bcc8bf0cce46844a8476b880210ec077881908aa41dc35a86a9071a0dfc21d876d15010e2e15a84210876176442790b9071510864c4866713150e2e20c8667117106ce142806703661de490b88110ed60e2c1c6842122662b3a210c42108760b3c35a86a9226620e68da8838871710ec42d84790ea21aa41c5887490b710ec210883f81de0abc3b0481180ce19dc0d946f981be1be23bcc4010ed744cc2c64421a2661b2a1c5c0ef103106ce14281b302390dce40886610cce2c9a0d9c6f501de100421d81b3112e20420d9c6610cce226208ec3730715019e08e8343023a06cc1428ff9027a019c073869b0bf210ec392842108aa10043b5847906fe284c55d889113791dae3a787510e6e1aa41f1885b05d61d2c4dc40679ff241542b481cb0a1a1a6c0338243017a16f426988650c11108655a89bf08422b0a392c8c710ca1c9422a840108f21d3c3a887370d522302392cab514b22a7c22b87a889d70a2c2958191036112761478c628367047423a81b30cf205120d9c11d08ea06cc0a242cb88b61cb20d9d133050a06cc200845508760b2c24e883f08f20e241bf876b01e20dac53242cb8802115421d82cb07120dfc275898311562522275c4eb117a1cea275c2ab245a2992165c40108aa10ec23c874f20020b2c07884010876115423c875307de1c4c088807912890b2e22a9076836710ec2b281b3093a122c45885f905960e243a242cb94ce0b1c4b441b388760b2c1bf843b059615940d9840512d213ac502872d148513ae275855b00b617e41638a6685972c6445d897d14fa28d4318828b0d4e03b410491a283671594459877908f104761658285023a04f40d991b50e4a0a14165811d027a464c200843b10d220e23efc7e315691c9614282cb023a04f44df874b0d521d448c98889087611e4211c405153d06ce8c9843b10aa22dc04582870802048435487511149047616586c922660a140d992170876108c39281b7048e1764131829b0fbe24d44cc89410a56022c0c887970ba204723efc401087603bc83b87610d6a0dfc354874b13d11c963ef89350e4a26623efc43b1e261ad4354889c88472ccc4f8852b084506ce32e92170fbe217208ec287051a48d4117815301ae047435686cd036521764f7898b0e96223c35342cb8cee232414282cb027a22dc8c9843b01e2100442e84790ea60fbc0888079154d232614282cb027a22dc8c984010876229432e874f0f32452c2ad80291436158c42848b787fe2b0a455c0f106d51eb6078849a85971f6c3d6828508ea0b2c0a28285242e22643efc40108761f7c0db88b70e9e11e41bf88ab130522de80086e7059e1fdc4a84899880210ec4cc8899164d1f7e200843b0fbe1d3c3b58478911b1aec3d0914a8fbf40043cc82cf127e) (ReplayFast.packedGroup 6 0x11c42f784090f8e0e943be862501ee1b141f84743857a21543358665164e1c0e22b843f0cca19ac42281c50e061d0c23c838315f11fae3358a4c8fd319943358a988dab1b5423c47e18cd62a523e7c5ef19551ed62448066869346cc2288112824f03b41a4812703a207348b847b39d5e453c74647678736025c2a3876710bd1eb68c4901c8f571114361478785564522266c209054a1332282c39b235106960d28ed50a0a1e6c83d8c388ef342f424a901c8303060470044ab86c2417417184aa8ce319c436dc6db0fc2175236dc31706460c946c646cf9b4e47741888d968ce338946d245db808e0b9a2aec155125d150e4978155129909565f382548a7b398c3fe8e43021234ba29cccf31541107e27b8022882f105c10181f7148d105e50b81f9158d0de600580e486831db4165c6ab0dc61fb2012c67700490a5e14b8635057611cc7fc86710a72065c2e580b5038500968da802484af11442a186410bb62f3412c9063083e072c62e802283c310ec8284025a26600920d0d0b91c21009601281a1138226c414e8011068648ac4f589f713b617f407881e0834300940d08a5b00220d0c91587ab20a62a1c5498a7504ba14843a588a30d4e281c80087992372452c3e7894c834306840128011068648ac55f8acb155a17f407882a903c3110c24d41a1828a00941a1922b0f56414c2f3829d04b6096412e853d0412037c2ba81f3034202bc0f385b302d2424c2fc823d0dd21aa476881e083430a7452586330341078614086e122ee19fa0d0c1a1068228ba0d8c4510a860e6c83187b30c81043e06f810f03620b3a06ac2ad03c1009606a802522662b1a06ac0250ef2035409e89c081ab1de409e80d48283050460f8a4a834705ac52540d58346122406a419d904e06720d1c779027a068a10dc3a50ab1068e0128a5b0ef2086c36d8aad01be085c56582b7015e2adc2ae81ff02aa068c012821715962adc2ae90a51dc6405c80c87ab20a609742d941a38346399c80b81608437009452d82810ef2285c0fa81910dba2ab42288209054a1fac869879d0fda174410d8acb0c66157c12b86f3157e1a9c1bc840f0c9e10241d285f90ab244f210dc4511ff2418c3208537039506c6165869e81ab009406a41a59eaa41f476a41a381be46ba0a0c55f2191035636d8aac804b06c406a8b09082e1b3c0a0898f056e02bc83187ab20a609742d990190049050606a86cf166e06c4584845113e6086c151863304f6082437c8b291f221bec37e86f30d52050406b811b034606922bac29d04f615d2367c0d503622c2410b8416846f118c2b186330f321b3c11b86f2882f03544f98a470fd20a7c13d81c50dfa1fac3d6421ba3662a3a06ac0d5082e035410d81b1042e276a10dc0d5082e03540d889db04da03544d187e904fa24bc14f82bf0f6a1bea06ac27d03620354841845123660a74100821b0dfa1fac5c940d58f0e09b406a4787853a080413e81b1236a1e1a3f9c29519451fae06f820903491e1e53a857581be0e3410481a50df90dde1c2837684370a740d7c201057d06b6233906e834b1b84354811f0236086410d8413035a06940d7439188c20e4210bc2b920c615d410b825b0fd608543c380228fd7176c3514575893e15d432841b183621efc4f941a184f6037c0d041b18362110c20b80d507a23fe44f585f9053a03c424d91b51361105e33189f684a31bec20b91c483630804294827b036209443d747e983f607cc4f942c988c60b223edc26b041e16ca3e7c55b00491efe14e91ea8f6b400464b425f84be41d21bcc379243d1b6e2f98ab68343110c045921d0d561b8c34482090432068436d42c385720b0c20d91810caa15cc33847af84021b6a3d6d1b5151d1ea604589c0865b158c04e832c85830a54160476b8ae2122c30289d685b71174199837d05b51d9622383c68eb7223478947258a1a15042de4717853e21022d0c5a105f112c620684b08df308244014647866602741be87f286830a7c1048341038917ce221852901161d2c873848c84ab41547fc81150be6191c12a46d1888647ea2eacfb91fba0c7c6d345cda40e0b643df45a189f20f340f580ad05f510ee27c8431a15607aa20cc60700350e2628680228227001c1428113049e0f0c200843f0712106433680f1059e46d453b4419887e100407882cf236a29521e1caab0cda2c0a1c4c7af0f69093e0338343050a0f0c0338ff90bf21a6c0898007071203c4127866b04fa0a7451883e983ee3c6c1ba424f800e044c21f82850712019c1e18ff901e217e434d8a11049e204436843c382261b221c4cb050cd62aaa089d133027a019c15a85d9050a001c0338113080210fc07882cf128e0a9c3b08a710706298a167c6f90ed9044e15a85d902250b2e208868c849f415434d87250ab628440ee89ba82272c144b982cb14e5019e003806702262c44127866d1565093e089800700ce0fa2089c067000e044c3328830822744cc00380670cc210c2033c43f00ce001c332866b1626044c8da8a7a82271f6c4ef815503fa173412786c280cf10fc0338007022604f48da87ea82270b3c2008067000e04f452a883d0d560fbc06f811300f22a6a1b5c199003d0b3e0338007050a04f45554067887e001c1b5806712ae25ec43b865d12f1019e1b591b506d6019c1429217000e1fac14681b7059e))) (q (q (ReplayFast.packedGroup 6 0x342c1e5436588b20d92381c25d0f8d16ce22682e501c6220c38187b507960e9c2d943db88120f6c0a647c796da14b41ea8b408f6b0b940718ca91c05115e1878fce829b02bc15b8c7501ee03d40a6809508ad1d3e0f581e709de178a381c26b04ba3852296d1ef16d900a615b811503261fe4149852d005100ee01d8f1c86d70dac652416d8ade05b2359c5a11f8d034613580d0816f02bc15b811503260a4c0148097124a02da307c1930526471a195c06d0655115e0cc911887b70e9470443d589321254307434982961ed412a8349038d0dce77785bc86930d24089839b07b619e41e785d904c6091c14685ef246a385422b90af1dde16ea1a4c67906921bd41b98401087e1acc1ea43db851a1764132912287170e0c4aa4287902219b41c5414b82960f6c14385d91052044a1b6c98b0cba2632143c3db06da052c14681c704aa124421f870308b60aac14382470bb203b43a2c2630ffd0a1e14689ef050e213c12385d90d6a098c3548d73023d1c760f891bc8e0712444c5865d0cf22632248d22902250f6e0a5836d09221b5438186d50cf20f6a36ac4df02250f6e33383da892309540e3814b06da12441a487030cce1b544f74703851a2cbc32e85f516611b563b4866716311246248800712e51246244842086db052c1b68491096a1b5414246b388b641d41c186b28dab11341d282470bde10246e387c70e0e48d2248c1c7096a124420291b507a9124622d91b506e641d480083d50e9e0e0c21f8478891f07c426e41b38366158c2b08996836706cc4c2436d8296071c12a836d050a122425a8247051a17641318829091e12441fe87d50bde2db22afc5b90b76128e28581388923197422c843f126625bc4c185630da9123e142843f133222144b884910d521d44443848f130912463f5870486db0a1424484b50de906ce2af898082970db4003825509220db425181b3029619ac582414b8296199458341b383662aaa251c36d05090f7e780817486db071c251845b06da12241ef866b163241d4800874f087e2bac21ec3830e890f7e24482ab158610f455a80ed07be1d841c18a9e86db128c24881c706da19943358bed0e3a1f1c593870313f91c76204880286db2fb4155836d10a21f1c04e907510aa1ae4369819103e245b21b6cc350e3a0db409c8569004614344004831a2de0772400c39b0b79128e248825517da128c4ad866b1315128e5f6880109451b561c186d503b920a613282592245200e61a86070e3a0db42b4882900461434312457f8afe13bc2de4491838e09542488803158219ac1a48b2e903b2ae41c18aa290230e2c3358994892319b4401847712b6122424883c290070a1432186370c0e11bc0f7836d04ce200a400c46f0c0e1fd420487cf0f9a40ea3fec95f070e25620e3c255038e24dc3fe8801141610f432e8a0d096a2814501840101de0a9c3b083831401200689987fd838e27fc33686650cd628245068a0b0fe7095c08941c78f6a091c14682550fe6116c0e3865d0cf21ff452280ef0bb2098c14d87ff9ae648ba3fec7f30226116c2ec829b01da48bc3f5c0d70f9d071e3da82550fd61fcc0898349048e0a3433c8a51038e290c1cd85d904c609943ad91230ab616e42f78c88838f294414680ed1c221ad435485d904ca10fc89189a7050e071c3e747f38692091c1468c6310011fae1a486790ffd1ed612a86c8852b0a1c0e3425584aa0a543da87eb027a27fa3f5c7f3027a1faa3f9c13d143212243338a1a8fd7001c50847b58ffa04f414a825513fe287403384890cba286a14ac13d05291dfe0038a76852b1dfc14a82550f6a29743f5866704da297a3dac255052a1ed43f5c00714a91ed63fb877f827a0a5412a8a61106604f414a825500ce48ac3f2477994ba19845304755952e197454a4753814a1e6c61c468d94de19745364659936a19744db4485950a197454144238c2e4092195c14921fa196214ac32b04aa0a521f9c36907c50a560898295118e0fca1efc4010845094e1298734852b04f414a811308e60aec08a84750ffa154c23b90551ff22d4421f845508021de42fc8605090a113428d83a107be2b3455d838701e21a3423c43df8802115421f80f107be1ce434286a90ea614bc23c808706f612aa053c2430316029a3a1c0c51aed1a36346874e8c870bdc228864288af189c7779204865709543da874308ae04f417b80670f8e21548f3832b0cba158c3aa838315491d5632e877f0eaa2b0a3bfc43f080211e43a7877d8f32452a195c13d05ee0e6c1958383154d0cae568832b07fe1d5623881150efa18ec19b877e8657115c21f840108f21d443aa86a90e3e487408f808701ae17bc55382eb18360b5c03c832a8e8704f442842b38566176225fc66d1a01095608984bf04da12fc12a866d0cd61fdc54a44bf80ce095433686650cd62a5c9158a9884ab044c12a84bf0e861fcc33687ea8e871fdc25f4643a3660bda25fc489097d17a60c580e101a643b225fc6650cd629421f9c09705263fe482a84f707e509563a1881104aa204414ac14b052a17a43219055194612fa408c7fd0cd60a7c13e88110cda3fe459785f901e20fa2408c2bd08ea154a401c77f08121f3477c90d08ffb044c3fbc39b03d2143429f85bc8e871ed415e874305ee044c3e3c2930a8e0e6c8918ad70b7a065c285857e8efb) (ReplayFast.packedGroup 6 0x2ad44df856103ea0b8426e895a8363004400c8ac10b1a051c1e181b1142a0b0c55a85f3137d06c629182970a89051e008801908ea21b40a3918d0362052c1a4866d0bd106c600884750032051c2a9889b050d051e23b866d0cd62cba008c011028e06c41274147828e006410f8285014e1d9c42a865106a50cae3e987fa8023051c19583510cca19ac1b2801114a10d960a3801902960cac1b28351053e07dc21f86c286a30cac0a38351002220d21a8c01902960cac0a3835106cb00441a94351828e16cc00c814b06560a143b3801110aa0a0c104819123421a9c37986330c622b42195c019028e0e2c10fc3ff07c9051e38187f30032052c10f87c9028d087e3e480190296001c10f866b14862c143b389ef04ab071427686fc843f001c55591a10d4e40041a887f712b5051e52c866b151500660a3821f0562176412a801908460bde899832a843f095400c82f70cda087c1aec5cd0225087e12a82f70cda198422a821e85ef095400c82f7014e044c1ae84df2342037c45786ad0d561b3437190530a4222d412a8019014e0d7422a836486bb12fc52e42558846051c15c835d0cce095409e85d922662544541840101de10fc1c3881884ab0d743368423028e006412a80a70bd10d760a38423057200641ae813d0bb22a044a7840101de10fc1538761070629aa1aec423028e00640538349042e1dfa1a4c7e114b9095610b8112828f051c899825486571d543338661153109b609e86f484ab108c0e382a504aa0d2400c843f080203c4136876106ba199c1c78a6c84db2544333894e828f11541a4826d0cda19840a38a61043f100410f8712828f0cac136866d00320f9c1a483890daa051a1c4c43f0712071a0a3c1471286295c3b489a8828f100421f84550e26051c3fe43e785c20caa136c349065600641f38665087e09b40898a4f097e137c14f8867115d09b6364826d02250f9e1a4801908aa29741b2c40106ca1c4a195c019087e0d24200832b07ce19b436d8a9487cf100421f86db0bd10cae200843f0cce19ac36d8a5c816f0a3c1cd9123012e151c2888197177616f416283e70afd0066053832b09220cac09e8019087e100422a84230c4219744a88a83109e03c42fe875b0afa02dc35b4621887e10044a98a8501de0a9c3b0838314dd108e21f838988021b6a00cc0190ece044a00cc7030e0e0f3c1958565027a03f408985050712100400c884e871305c4200843f0db603c40e3871d124d006635b86eb01e615941768171056a00643218c630ea6096c21142ed82720e2200cc171054e03cc32182ed0c46081c743823b02ee0062176c6210c461a8c17643898b7216f42b4838886570e2c19547078736044a1c5d22b02250cae1c580a706560d4e3f487e4865711541c584010e260d4c1954651865619441a9c38306a519461cd850524490e2e44f87f3071619ac38183490ca210fc08987670fee24fc3a3893287171fcc20087030692194422a81130fee25641c587128e070f6c08946db81e20b3a328c2550ca105260a48ff88ca3250c33589508c873a74742817703063a4c76d8d448c1f181462e45e994be199c52e45cd8c861de222cc72503d106ce0d9845912790d961b2881c8b670aa41528a1c8aff0e6c2a3857f15ad0d0e2a3885f0a0a025c77f42e186860b821bbc45d06ed15f6200883e837311940dc44b1a45612c22bcc0370e8515b61fe86da8a0b1d9c282415d8bee057222dc0930c1d06b622d81ac8723116c1c84565892a15b22a5c1c7140d0d2610983488297084c0a54007867e001a28bc1b502e511660d9887085bb0b746ed81ab1b090b7678b82dd1ef510f6295851687e7149c58943db873615c424586010abd0ec60fe8f6a86cb0e3c1c38a9c86bb29ac1c18a8086a315f450a43398ae227640cc84c70ca10b8682a88230a2a414a16cd10f0439088e41789de843f0e1c55e41998ae216e20b6c6490b69058e1dc821e81c3106c1e340ad8572152a048c63705722e8c1498097012209c43e040918526064c04b80910c1e070c3f780ad003d02de34283f2814f084c1a480a7036e1b22054c40920b502460cc80a90672024404240ad815a1f6a059c4550ac9029e0538213069202dc08940a7a36a084c1a480a70d3604f4033835307360f6c42a80af0bde0adc08a80e105c211640c580b306d605b41a8832b080a0e0c03c806f1b4903868da82130692029c34d813d00ce0d4c1ed8365073602bc2f782b70b6603841b5816d044604ec0b182d90abd058e2f785b3236a479c21f849902c608c406b811f0d521d4421e832b907619ac3328af885b317bc5ef813905b218a2111c0d10e0632ba053c213069204f405791b50bde0adc23a855305ee044c22c80a720aa2d4410a832b05c646d417b8ff9006a029c23a85530bde43bc1ae88050bd20f24886822323b208746208401139a07f454f435da1de00d48518c3886a721443358665164d0576071815d23ad038622683a901c217a410f83ca86a3186c31185bd1de204e2170c115056e17bc05783db08b20e6c0598caf04e6475c82c82e102da031c09a835304ea0d441da4275889a2d6491c827506b90d4e31183b106a616f216cc4270af248545f04275874e04e210fc707077608c210ed2070b9a0b6410f82748167113410e822300061c1c05983ca88b3113417280e30cfa)) (q (ReplayFast.packedGroup 6 0x2cf2294c49519690fce69e8eab02163912111c2230b4e14a41f945a7912a2c4229cc87f1256149c4bc44c5915a25da24cc20901be0862208c3ff0afa02742a5427784fa0a745d383e682b3132c26885bc81270a4c13b870d02b2024c17643c58b6619a42c842f782d6108208bc1170b1e16542d38ff285db096c61242958e0a0f4c31c427189320bb2137c78505f104b6262812d027e253a096c4c5081a131417b8a5d088e0a5454486df074a0e640618a77150211942088a9720ee1ad4354874b07a626cc06b8271078a0f1c13784d5109604b436c4411898a0a5454486df07320e94262844705ee297432f81b115290a56262844705ee2974150846101de1a5435a86b70d521a143238a970a7226cc3a58a770732120c540842514d6197c1758403152a0f742f38411052a43b2323c2f714ba0a8426286950d721a1c2358483073229ac53b8a8105b6191c2ad9183141114e633b865f1529001e00385388283001c0a04417800e105a0d1c00703451576003855c804b001c012466b800e1ea21a3c007068d199e0038cee8ccb001c62f4661800e2f2232ec0071205196600389a28ca3001c49d4643800e292231dc007166918e60038b0a8c67001c57d4621800e19ba300c0070ce917ae00386728bd3001c4f545e3800e2b9a2eac007130d17360038abe8b67001c5944591800e2caa2c6c0071659160e003896a8aff001c4ba457d800e25322b6c00712b91586003898e8a8b001c43d4543800e2b2229dc0071559148e0038aa08a23001c56344ed800e26c226ec00714e9135e0038a86898f001c52d44c5800e2a3a25fc007152112460038a92891f001c4fa4489800e24ba242c00713c511e600389da88ef001c4e04475800e27ca1c9c007072511560038b1e88a3001c58e444f800e2ada21fc007145d10c60038a3e8853001c5234423800e28da210c007142d10160038b088803001c4bf43ff800e29fa1f3c00713210f960038af087b7001c56543c3800e264a1c7c007166d0e2e0038b0c8713001c59c4387800e292a1c1c00713ed0db60038aee86cb001c579435d800e2b7a1a9c00714d10d460038a248693001c4e742f7800e050c547415795ea055c55142cb832643a480942918522001c2068ac88523001c5528ac905962b0c55d82eb052225841a48acd070a0bdc0778351073203141a980791b310d4e82182f90b3613e42798ebf1d82160c75e43519f8e410c75d4349800e0a444b08ac906922ac40388ad1055e0b2c5618abb08ba2a94175869505ee03bc35b86850bfa0f8a1a4c00715920e74148896105962b0c5528abb05d60df43238a1b0d660bde55283fd08060b2c56142e188921642165c00715921b7c0038ac9059605941d28447027e25842348399073a030c05e8ab115762b3416685f3143627140c982711e1a07040fa901309ae40dc0f3812d0d2d0b2e0038ac908d2111c1d284a5159a0b2c1cc80c31562382c55d85f3138a09c478681c08597001c36f8ac8852f053c2f181ec8523001c09f8ac8850f131c77642859586196c56042818c7218ec011426d84fe07dc827425795fa2aa43348afe84ab255c3348976849f05ac0798e8a846b086c10fc2b91fed086e2f5918283eb096473f41c79e3e42ac7a741c394562b741668ae48363179c85a90528307001c648414b8ce215b40a585d506363ef20a5c32723f9051e0039197138104760038542822708d421840b38b56204a053c007164101be04b842880cf025c0c9828f038614ec0de87ef01220ad40e58655101a3a0420d842700160d7c05e8ca4803309e467d401181720282003c0670022001c00c80a705ed017e1a2805e803301bc003829100320a1422886450ba20b2c8d0406fa3421a9c80080670022001c427826c80cf001c0538019050a48a400880670d1a01bc1c1848480df00440038019050a48a4053806700de1014346406f8032001c142839b014e141400892290ece019c32c840902e601bc7b881831b49019e00380a700320a143b3922900224684353900100ce04f442789350cba24ca033c43f0b91006600880070032019c899811c80cf004400380b32452019a059c0190022029c08991a10d4e4004059921720ee0db2089ca8d0cba2a2a059c13d000d004600391330032001c25a80b3014e00448d086a7200204f442784208167001c08982b5096a006412b8565073604f41ed843f0bb202cc17687670c0246a402d8c0b0ab6051c4d781c71296123c53e4147828e17244d04147898a27bc396892c80232a243338a8a800f00440d8814b000e029c25f4007836200440a5814703ea137c457845104f21994336800723421aa437e81c5149e086c36581fd209d086e8d086ab0dc610fc1098471056e02bc09d80e70fda0b3c2e883fd043507d61428006836300440a5835d08ea05140a3800702960044089843f23421aa43a881f50d4e137c457847103620adc057813b01ce0b3c2028aa283eb113c3308abd070e11e42028aa683630a045678a190c660ab40c891008297001c3728146800f051c00880190b1a001c0d8866d1512052c3488489015a14841e187e313d906c60038019002216340a38a5902961a4424480ad0a420f0c3ef89be800f0064008858d028e084c0d8866d000e0f0c10b84df148209544f641b1803200442c68147158206c410b84df142a) (q (ReplayFast.packedGroup 6 0x318c13182650c8619846fa838923de3a3478f90a103e2123c891812681b3012c012829101b2058c14e8025021a164434a86b720021bac37d81c503ee07f43218bc3091d0716076829d004a093415f864304961cd2086c0250e1e190c086845482c70094148829d07122ff480086fb02c609f415f4163804a0a440b1817d83fa123a0b1c02505220e24076829d004a07dc32187f908b60d0c093c46707ca0b9c03c8c7d0256035c1fe919c821b07dc0ed40d9804a0a4425f80d90c96037c31087a70ef6009425f8279041203b414e81270d421ba437e810d047605f48274127804a12fc13c82090dc2202c10c84c3024e1f242c84127a12a17ec2e940d9804a0a4425f8279041203b414e838908ce2ff435b90010dd61bec11d904f01be05f463e404b81b2049c2b080ed054e058c0254127827a049c336838e824f049c2148145015e0364288829d0096090c07384451756126a0b1c45108ca2182093c511024e15840b1843a824f012c13c829d04120064093863101b1058e288829d0096009406c85531ff216cc2fc80f1088a126a025c12d009606dc09e856102c610a40b581c50b6603f48db86b70dd60dd45fb85f9071e016c2ad82470f650716214816b027a15841538163051a036412384b5071e119c66b922f040e35ca0b1c0ed0ce1012e09682d9004a036428886730b6621b4078836d040e098c107820d009611d410a85ed02c6158407e8e551d6217e431e87ad1d59058e23a85b301e20a747fc85f9006a08fc0b186eb08521bfc0e24215853a08542148451038a097c37d84190ac1012e025836c841b4154329870b0ac1012e131802510da012c214841718162df2025c20d08b61c54025814486db0094436867505722d443418215175e0db2341c02510da10d682a814486db009406c86730b6621b433a82b916a203c410a85ed06da3fe43d680fd1d5a18f4758436d804a19cc43682b916a2085401a814502c717b431780af0292090c33e836d2146058c21a4675804a144433985b310da03c433a86fb20021cdc90885611ff217e4228836d08ba100c881467581b2144413f829d082e0afa16cc2d90b6619ce0128e530aa6158216cc0f1025a0364288827f004a21b41e7829d028a201482a82bb1ff22d442fc861907d210a405782150486012c0a4847523d6065c17182d906d919b633685108ce304f42b0466d8cbe036221dc02510d90e862e6845d0a46001c8814377889e117423185cd07a20f6a19dc43b1e210c9e19d8377064e0e846cc45f1850217c231dc88110e605f443c4615889600922f0c079025506862be84dd092206843a5448b891e11d432d8382849b1c3c24585910bf220b41258e5483b70a84321809d20ea1ae480086d30df6413c126866103b516a600483e6808f18540b280472009153e2a781071cca0c44730454f9d360c4474f45499f2e3a9c0848d7a8a8b151421082ad07b51516151829f070d14c6124843488db152423644ad830611da22bc4571f163e341918f8e88af115c7cf83191f49115e18e83171f4111360b5854a88331b9c5d5823e880b04c405c853c87bb11a420585e083bb07744aa43c58b522a7a116cea91afa04247cf41878526083c2ef822c830306046948e1f02f2383a0c0c1811a3e05ec68e4181830e06021d0c377061a36b21bbc33b064e0c8c1858d9a864f0c9c192845686771b3c8ee832906263f2219ac5a706d906c60d8819683cb00c48514195832a12b40f2872e82bf18a40af862e84ef113c334845483bb0b3454e41b18cd22b6a0cac4ad032a0c6c1818d9a832b36341878fb0811f0f143348276810b065404780850676153a0cbc405032e050c5574197832e10342024197880a0cd40ee8b1115fa10141bb8b03074a111c0d8819686ef2b64231840501de484417584030d6e197c3428b0f07ba112c1d081b0866b04fc4bb41dd880a0774198c46b0832181c3c441dd96061014078813f01fa2b6406e8afd05d6100c75b41af84fa1af20cbc65f161d043e23582650326065c3db8ff681bb0be488b84f900350366012863a813f043c20782ce811b17bc802404b84860aec0c98cae801319b415d84730c6e00942d381150b0241247fc85f909ee002422a813d0aa6150c2c8829d01e20bac201845d07c61d0434586f1202208fc25f820704961a0c0d7848e801319b433886691ff217e423982bb2092156c31b85a7024a045409e8545089e1734003838501e20bac22e83e30e721cf435486d30d0e0ddc16d8371013614ec198833504861c1429780d901ba113421b83a922ea012c29880090d1e1a6404681dd013d19c60128581027a154a337c3830cbe11da336c13d0c8f00942c0886c8b4f04fc01283e50cd204f42914559804a123a133c2310ab224c2118c5a713da11d4230823113860a84077921104ce1ad4096874913f218c4222922f088e17bc06b83c70742109434e84830732277419989e4846311d4133812d051a091c118829b058908c623a8267025a1d244fc824713da03bc2d38461024a48bc06b85ef01fa08c4317903107e5169e20684748ab304fc23a4267881a037c10985a713da099c4fd82af08ce03b4917878313f1099e1d28469088e181c20c81ef0fea1d8c27c82670ab2146c11c45a781be118439d840313a109461ce89c28257119c1578c2f02550066076801904a2) (ReplayFast.packedGroup 6 0x12c0ad85e307a21c3c2c1835d06a203b43c390010df609b20adc02507ca09fc09b83650cd2012c0ad835117861a6c1a4858303fa20b20adc0f102b6160c09b83651ff200941f285f904fe0a741f4415b804a0f9413f815a826f009409b40278e920774206802710d6085410d823b03ba08dc106423b90d610340138215046e2a7c37c8954846f1034013886b042a077411b813f043225b211bc40d004e21ac3318214843704b43318a528433198c32f8219009607741f24219855e192c331865f043209f415e915d02ae2bac1ce8695105a1ad40fb86a91452111c206834301c6082c56d85dd07820f1a10cc663043209ec0fe882d15d60774574421993a207744e9421595da085457c81dd15ee0d943a48a6f050644cc8ae8aa713aa080441683bc842b0d9410a8143154d085657683650cd22bdc1ce83bd088a0d94150846101de48b49178a6f01ae084e223840d04161afa107c40d079108362d38aa28417107489d420388d2124a0eec02509620e7401241db89c600920e2c2cd15c506c60fb8027038a09f414f846b057e1bf435487b10662031407e81b1078214f20e2c4490732447a0ddcae30cd22b820bec66912dd009e1db817d22ba0e6401382a50e9207140dd81fb0aea1b0c22189c8838b26ac4298a628377112c2f384e30c8a096432b8ff703de16b42fc8ae904ce07cc3054027804e112c0dd89b922a6137c4318aa303ba2a6a0ddc0270e92294c10482a50896064486987ed0ba2138c322825b04b2195c3518ff70b5a1814551846d0dba2a6a0bec02702fa283c3e882c3042e2a8c4dc8a9d0be62a6a0bec749076e009c1cc839d02fa08d410f80350bca0924317417d853a1d245008a1f144e110c3d783410cf6266a0adc1f71059046619981b881b7360c17340cb8232036c065907900d605a428084ff09f60c9c0ad847107e2107424185bb0669056e07380f901a60fc422984690b060d9415390770d6e1bac11d820906a6091c0128523026f197c1f241198196046445084710247428485141178b1e045c2d1859d1f01046603580892156032c74190d11f563b6c06d9079083a034c07c8119027a092208cc07b006e00f422d813d027e0d7c32380250c9216dc02540db81960f44237806b01f2034c8c683de81970f3407e80db0196169a075cf130b05036e83c806b07da02242dd804a819741e48878326815b135408c83bf066e0b9a049c0eb0416036c1d180ca812315040ad85f72215023e2c080d8810b0ffc0aa8484805b023c0a180ad012204dc0168257005a023c0a1845b0c6e0ae45d18715015a02441498137206e0b2c0438443010a0a4414e8b2304fa080c3f84085805a023c0a1845b0c6e0ae45d187150326079c0568091052604dc042809300d6090c81b82cb010e048c29786a70cd240044ac8f13231a2ad2091c9810a5e1a9c800918d1e262c5a016c0910c6e0ae40568293026e116c5d18715206e0b2c0438123005a1194260852e805b048c232808f028602b4048813705220a7413e817d161e080c016417d824602b404781430522119415c845b0c6e2e8c38a8091052604dc81b82cb010e13043684123811e050c22d863705722e8c38a819303ce02b40488293026e0214049806b048640dc165808702d2048c1488979132a110c10f85f90436056c0df8521000212343e08721040e1b9c11e4123811e050c22d863705722e8c38a819303ce02b40488293026e0214049806b0486095409b808f0286024414980ad0572116c31b8ba30e2a40dc16580870326079c042809300d6090c0b4855b02fa257c199828b088a18c40c982930426087c2fc821b0c0e056c4c481bf08ba148400087c1040e08f437486ed0d521c8c3c7869d0d0e048c1a7863f0b860b6c0dd417d888a149424687270d6214ba047c45b0c6e0ae45d187150326079c0568091052604dc042809300d6090c81b82cb010e05a42ad804b036e09dc047817d0cd215b2047c04b0a86080c8c6808e82fb012c222817d0cd214ea0bec63108ca012c2928381066600bc2468ec90cd21f04390918d040e1ca437385cd054e0dc407983d70489058e15380ed20ee1ad435b86a90dd614bc11d86390496110c090409385ea024a099c66b0a7504c613f828908ed049e0c980bd01861f740fa81e6821b0e9430185dd1029038e392814f0fb10366012809f821a150c06c83e70096038c2c880f1024e0e242fe8131097e027c20183e4826309f409885fd08be03c42ad83e5080604cc321856308a904ce05781eb08aa05a4175873f048104c614e914b0f3e1e8c375868b17ee0afc330802902f9049e13e859101e20a747fc869b0bf20fa432140e381b20f9c086854307a2049c09980f7026203d40b1836b194a038c0c9848e81c70a740fe91eb0aea18e425f80e30f9d058e07384550712150c13e829d0c8607dc38b86fb0dce094c11b412788e2049c05784a8824f0e242a1864308aa158c231827d053a1c5c37d87990812193c2fc913c821b0364012813d07cd036602580d9021a009425f820901da0a9c22a80df0506119463e90770d6a1adc37086eb093205e411d410d804a0a3408681270bea0e22093c02501da0a9c2338bfd0d6e1aec37587a1024e17e4123862d07fa17841f24127804a0dd4120864f0c8605a42ad871a821b091c012828d01da0a9c09282c52072))))) (q (q (q (ReplayFast.packedGroup 6 0xadc057813f0012012c09e800308e231d407b80f5000e0e6c1a18095029a031c01d833b0d0200f42bc80270a7e012c657825d04d6031c00f8c35192608cc14b814f019607aa00fc04b0492102488984570a160a5a003c027027e0024057800301b2111415b8c7501ee039c02583d108e200940f080070cbe027c014801e813f0a74248849b08120e9440b4007856e02bc09f8009027a000c63a80d9088a0f4407383db089e0ddc29d82a906660df400384c705a60b3c0f1849b0d4e0c4c326875c800f04fc00182b7015e0094004804b18ea03dc00380f5186a32bc1b5815d052d01ae1678341222a126a003c50b0ade40dc0b64003827e0024025869b027a04fc01280090096000c1cd85a1004e030c06280af056e03640039037005216bc2d681c11c1614c2003c28b088a007c01385cd07b6113c003813305d617f407881211b8603aa00fc29d0271000e057809f018e000c008c00f002e01ea001c0af056e01ac09d8427013e0f6409f8009009604f412180bb005203fc21280d10ade15ac063841b022a168400f800b00c2313c135801100060dca008c26b004e012c068856f026a031c012801116ea036414e815b052e173c30c861b072a206c18583230762060a0adc15906be04e632f818323d60e2a09ac5ed0bbe0a5a00fc01f007600e4603823923ad03fe21280d1089e0f6c2e6855b0bfa03c48a5879f0d0a0e8205dc13f015e01ac121813d004a02ec14885cd07b6131c1bf82d2817704fc00480af013e031c15b806b048604f406c8249180e064c3cd866f03fa10bc74c80f109ad027e15b80af027e002409e806b048602ec124809e81a701e4013409f804a021c04f82910b9a0f6c263837f0a5d027e012809f010e14bc32f86a7014e1634248872901a640dc04b855b07160b6c01340d3a13a10bc33740bb817e0adc057806b02761094121813f0012012c014804b01a202ec06c40d183da16ec135825d0a16143414b85df16e2186429640bb810e00942b780bb0a42222c3cb85d101a22dc40a7813902b2486c87e815681a3222c5ef84a706b6445c0ab40bb8b7a009c2d0850d052e177c5b888070c2e02ea04cc3d50c550226193802680d703441e6867d026a04fc004804b015e0adc08a8089206e07b4139819b0132034c013806b20be428c24a850b018e056c17340d3804e08e41dc850b21460c9a04cc19b004e01ac07f80d3019a19f441380990472142c851819481331a4c04c80c71e1216ea044c0d100d60222068c67d056e04fc004804b015e03444138135022a0e5c424856b0ade09cc0c98027208608e485180c70132056c286874f074e40941ac861704e9056e193819507760ebc8704157832a009a09bc21d004d03ae1f1841507c102ee2a4822d06160c3c6bf4027817603ac291815b154e009c54f80f3880e0cc2013c0eb01762a7407580bb026e255478986b50f1e05f40138aa505160a9c0ab8aa3191a1744292846101e648bc06b8723088a148c1c0915705ae083a0bec0bb01d62a6c291815b02fa2a9a0adc0eb017604dc4aa815b153e0aa40138aa50cb6055c551415b817603ac2918447004e2a9432d84a51545009e05d80eb004e148a0abc3cf088a02ec0758523073a0f1491680d70426294a09bc0bb01d604fc29140eb828604dc1a9802507ca0b4c353900102ae12d42f1813d01d5055e01283e506ca04dc1a982d30d4e40045fe8156826f04dc2c0828d027a03642c180ed054e19e41b28467048e1d142ec4157827a160a09bc02507ca012c09b865b06c904de19a8583054e00941f28445056a07bc2f1922d0bb20d4a081c3a51e1902ee0ad81370206169c05d8669145225bc0e28ada826f04dc0ab817d88d60e643d841578206055c05d8a2b03f6169c4b8858115ca10cc0e1866909c212dc57c89d5031e1532081c157026e040c10a861d15ed040e09b840d088e02ec88f839d027e06c451340e38a6a15a42dc40bb842e083415c81370fa205f415080e3073202ec56981bb15c2110c16082010d86299205dc219042e04dc0718399035e022c56d820d057204dc23590490ae6195427b82170732038c3e88197040205f413d819f0176040c3c08165105a2b520d7c137042e0e6410c820d05721f440be82a101c6086c221819715b6080416081af14c5086e09b82170732086410682b902fa0a84071921d0d521bf410d82010be62b6c160838d14c5086e0718137042e0e6410687d10f7e065a10cc21706f604dc10687d101c619a42228399032e2b84295874b011643aa10bc1370fce08360718217041a055c57b8add0be62b92106c1570419085e09b8157042e2be410a839907b9085e0ab866915ee083609b861d042905f60ab817d077a04da0bec137027e04dc3e880e312da259c334896f042e17cc4b240e382ae05f44ea813702ae0854234820d15f219a42058af7073a038c10584a10c06444c28f83f4841b457409b417d841a04dc23587d1057219542fc817d0432274433489d30e9246344d590951399086615c813708d619542fc87d1043219a4016918d14d642545744219826e0ae4180846b0caa17e40168a6d231a4254575417d826e24a44b6830102f9083609f813682af055c0ee8137041a18740ab420d843204dc09f865f12dd055e325815702b708dc09b4157857a198c0ab4137804a0f9409b83650cd2) (ReplayFast.packedGroup 6 0x3fec11bc2370476056c03a8dae8477367408a8fd0846f36dc7f5815d1fa908ce7ec815d1b7508c61188daf1b1e05ec6db423184623efc08a8fc2846305f40138fea845f065c591852b13c908961128d9d1b5e04d46c74225844a3efc0ae8fb2844b009c09d8fd0843b125c171833c830701fc86b818283df07bc7b08f7102f235ba10dc06b084207c423b421983ee190a075c067007603aa0d5c441089e0ccc0d5421788861d2c87381aa831318ec1688188842b3dbc31e8f6c84270aec004804b03d2183c1cd8270840307c410042119ade04ec7b0420f82ba04d46b4420d84b2433a100c155020107fe0ae81151c6507ee71b817b1c5107e680291ff0ec907d632f838683df07bc0af808d1ad107be6b680271ebd077e33b859a83b307646b6815d1ecd07660a0815f1ad5040676a81df1a8e076476e81151dbe18640ec81f51cf61e2c77381df1a8e3b7408a8edf004e3b5c26581ef1db213cc0af817319d2267430f83f91dc63b84772826f03ba139428984bb0c7a1704326891d020107be0ef81ef1a8d07d60fa8edf03be351c0ec8edd02ba38fc76c41f583be351c0ec81151db9077e0ec8edd03ea3b640a081de83eb077c0ec8edd021e0d9c76f41ef83b2057476e41e184160d520ecc1e103b231040ec8edf03c2351c03a90ab1db107860ec8edf018a05cc0b1814b1dae451476c41df818a05ca0ecc6231da9070e2bf8003087d06fe0b580d31a7106ee31383d516d906a60d481bb03aa074474a41bb9bf6074c6ff41a99d163a8c0ec8dfc825b1afc09640f583520a1433180f483532ccc26c8ac4830f1f3482840d582b2405a064c1910f0e45bc06a40c1851e091c0db85d9056609940a1808f037e0304064881f03ea02fc0e140c9a2461b6406985ef079218a406b82210cce305a060c247036e17641478265037e077c29a814304c62ebc14d849d0566030403980c501920546317862d035216ea064c0ed0a1605442ef87cb045e035c63e40c1a2461b640dd80c9037a3e1c31785b11bea0302064c0c90186061c3eb807e83bf311440f81f5008202fc06180c18f72034c06081c5811a35fa0e1c65101a6303a0dfc3fd051e17640a1808f04c6091c15985ef081208bc33380d70f7506ee11780af0bbe03f41108c3702a106ce0788b4c836300942d480d8835f11dc29d84eb084106ae045852b069906a62e2841e80a3111c028419f8a2e0b740a0801e832b3dac79f81771e09060e1ca8609021e023479c8f6302ee3bf2013c31f004d05f6190802682f70c7401341798636009a0b1c319004d057e192802682bb0c4c013415b8622009a0a6c30f004d052e186802682830c2c013413b8612009a09cc307004d04d6182802682370c0c01341158652009a087c323004d03fe23280fe816f094423b406f80de02da086c409021903763e480dc820b16ac14340ff855a0cb207bc2b90ed503d626c8b2e81e7141c52140d18996176a00bc01706f1032e0088f18803326243e480191581023618b802680f31194396406b83fa07dc32c402da1520e944074019809611ac1538019231a087c11a85f9006a01ac096802d04621ec41cc91eb032d01ae07682a700d5006602580ed003228e4206846520ee0cc401386b7148201e41f78cfe8033012c235808d03ee006420687b1025a012c08782930bde0e64061815f239e06f2035c06b081e0b1a046c04b011a07cc0798266811b09f400c904f105a04b437d86fd20021aa483b9075081e047c06b804b011a2c5a000c001009502ee29c84c481631c540f540af87e61ddc08381091a61024e0828093020e042c6a14095836603bc0b3401d803a005c05840939cea39240848d3680ff052c01340779d3a3aec2ca8ec080eb0c540134001800200240a24001804a000405784bf012a0a0c00483e708aa119432e864b057a12d42f585910cce1e9c06f82a7041241dc63e922d0d6a01d403b84130d5219fc049850900fe046a057c6790129000600080948077100c01340018cf2160425a8009004a00042be84d7072203bc01d80fd054e41dc91786b90d6e035c369871f0dd602bc06584110a9607e40ef40af801215f426b80ef07fe00942c084ed03fe149c3b48e8b1d42152c29491731cf6009c2d0889302f205ec1c2854f065d00ee2c08009000215f425a84d701de0ffc1e6803b09da07fc07e8e9b00cf0bac013403b82d212d41c882b5004a302c0338163010e00ea000c581096a0ad431b8009004a02bc306866701fa0344855905f2256267c00b800b01760a3c0c98067206e20340618001208206fc7408156800300041088eec8177002490080bb0aba12240ff8e7a81a3160425a8009015e03f43338025019602ec2ae848903fe037c73d90a51c85032e1798067016a00ea057c4b5056a002433380fd181602bc32880bb87221cb2057c1f92379027e1558860812b027c1238025001202541c483c30922037c15380ed0f9648ba04fc581012a027c112838703f215ec0a08f58813f16040128095013e122a04ac009004a196c04a83e70c86469415885d9097d027e0ff8009004a0e241e1852701da111474c8f570b92428436b84910bde48d204ac009004a196c41283e68077064c158828f20420b2c2cd89d6805310e4222844309b618e200fc2fd003e37340d48de6803f069c0d58f06800f1db406f8c528007)) (q (ReplayFast.packedGroup 6 0x2ff42be409983e2093a039c1f11e3d016e01284bf04021562026c1d91ade05347b4404b9ada3dc408a81d924463dca004c1450007000c067800907fa04f4025842107b605ac20485cd17ee03c437780d30d49012e09281b1051600241fe80cf0006197c1c384090e2e034c0d9858c801304f402d80cf014e00240258029024a06c4001811f00e60f6c2f780990f3a1e7c35486eb0e0a2fdc06b85cd08e231e402688090c3200b204cc0cf00e6029c2f7837707b6000c2a282712296193c2e685f908e200b43124073819e047c09281b10516000c32f838703ee1c5c37e87010d521b1c382852f01ae021c2028009009600a400180c700e63b6c0c68f23021e3c8202dc121019e029c004804b005204a404c805a825304840018009009600a4094832b014904a67808edb01110486004804b000637d409e80cf0052047c7968f2b0282057c79483671aad047e09281b10006068c32f82f681ff02fc25540cf824a06c4053800900960a2c09e8029000600942f784590f9207a41098ff9029200d40ac85bd02ae086c81681af053a0afc37e86a9052a035c30983c8814f029c09e80030012012c01484590a8a1d9c067812503621114145863101fe108426383db0d5e08240e78cc10b9a208409281b1088a029c09e800900961d9c00180cf0a8a03fc263859902a61084318828b0d5e073417b82491c3202e442640ff804a07dc10c854a819f002402580a7005204940d88003027a092422c854504da037c3d58e5f05ee005c62440a7800604f410d8009009600a41248f51034a029c0e38bd1068e2e6a053c003043604940d88445028e0a74361844c808b04547b5403f819e0394022803f05d902060af808d1a9605dc6ac407982be05040468d8680d70b9c10e83b480b71f4c0a8404f866607c407f402981020e74027812f004a0e6c014837b00f20e741cd812f088a00a402781310c620dec2c0864b00b61f24035844f08ee14ec0998601084217342b683330a5606ac3d3819108ba07a43c98ec90e421dec86c84b30b86175a035c06b073a013c0a2804f073a009401482990f92016c31b8ff920aa11cc15d85af0b5a15a405e83fb033a172a035c39d00b6013c14e812f088a00a409880a700d6047a053c39d00b6013c14e8029025e111409880a7024201ae35486fd00d60afa053c39d0bde0e6c01480250f9205b402d812f010e029c82a80c503d216bc2d6825904a608546148805021601d47bc40a78912022c2bf4081873a013c7294079895a020432f807881030e2c10b8333014d01e622781190a75013e09d8129010204bc1ce839b06f60a9403c81250f9603b4396922f0342035c146804e80f305bc08c807882df04f4200413b82520204097839d07360dec09d816f0232070a0b7c4230006100209dc7cb02de04ec1998423036e1cb41ff416f842e04ee21f81b70e5a1372094c081025e0e741cd802906f611e424283830666118c09382c90cb206dc39684ec81030e7402d812f073600a41bd80810cb2108c21f81198666085a040c39b073a00a41bd813b02de11e42428333013a0464076855b025241c4040416f82760e7415a805b025e0e6c60580bd112218cc04e81f1144504ee1ce812f073600a409e857f11221222097c39d011d049e09e84888103019c2f44079827a15fa02dc57105720e740018029004a0e6c05e80c5010207ac0cd90ab00b6155c2d884cf09a2412c8248653026e109420d83cb0eb2186c3338ea704ae04ec69e405b873a02f4040825d0ae204bc631805b0c3216d2014c39d0052049c097881f00f1049e014839d024e04be0018144824f16c41cd80c500f242ac1ce80290a4216b42a0843501a6160406c816f00160b9c11d8255081207d422782710b9a019c6cf4029818201e41cd839d018602f4062813d005240842d690968053023c145863100520a3c8558df5229e40fc0b78fc5103e016c00581bd0a4202440c7823b054a04bc357857c80f3031403c40918a960e1c09e91a50ca101e603c816b073a02442c0807901b20a2c222863101a6355405e8d1f039a1aba048c091018202441ce812700f2034c0b5813d082202f468f4091873a01e4048824905e2131a048c39d024e034c03c81450b02036406180bd10de02440fb8d5503d2197c0d140918b02036406982f71a3e35540ea8d630bde16b46b2863d1ac101e60488127073a152c21180250c8609d403c865084eb049c1ce854b004a0e6c09e842104920a7461c82190b5e4152048c0c10121044623280ed185e41da048c39d024e009432180d30842197c1c387c9086200ec07887bb0222035c34f8091200207a490886508327064c3a681e684e30f6c2278563084109be7288386825f1f2c25c80df08120ffc248812f09ad086606f82950d521bf41c6821903eb07dc0fa426d8922197c263416d85f243dc911816c81ef03dc28c833884bf031409b425b9ec20d2c7b4425990de01aa12bcd791f1201d47c742559ad235ac09c8d7084a73d3c6b380751ea9094622485fe848713bc28790f9006a090a126cf8b1f3e009c6be424b957202744af41d38b12144c0e984e90acd09161228fb71b1205747d64245848a009c09d8fc6848b365c09a8da4842308447b442438036087c5c24241a156357211fc141011a361c6998e3f020e34fa11eceb71d7605346a2423b826e) (ReplayFast.packedGroup 6 0x382c06291ed011d01ce00d8111005b293c32f8a4c803300a400c84f309e213d400380a5018a02f400d81eb00e6387401d81eb01a600b469587091ae900b6016816680e728e401a80d31a4e36c41b78d98806b00ec0768a40803300d482a801b0c32185c3e4806f005203f400c80f1009f00ec75540358052030c05980730122143c26587c3006a13240ed804f000e0294062808b005a488a045c14f032d013e03780b30052065c1bd805b12be2ae45678a19009e02da039c08b00e600a405981970186024428784cb0f8613240ed8007018a053e11282230546197c8f589f8811702f4014807303d643d4014806f157202cc0cb80c30122143c0e084c9016e076c045801f087a37cc1b78dc080db03240a78c87190a35c47bc815d00da3daa0a7c0c905ae053c5ab8d6f16aa056c6b5806da0a20d2c03680d907d642a20a7c0c9022a01d46408c8304b63da406c83eb030d05360a686690cc62c9a0a6c2910cb62af20a5cef90b7505267bc8d6f00ea3da2047c08f1ec63de40138d7081271d7c049413d80760d1409e4147810a0d2a09ec03b00ce3f1a098c147026104ce09e813280f3091403c82450292362c08d8d98829309140a681791f5d051e0a4810f028d05260a48141011a3ec20a4cfb9026a3f220a3c13102b605ec7d6408183de1c640408f7c82070364081413f81b204fa0a2c3a50241050e126814302f207120a1cd7902be3e3209fc09f0151040e064810282733f5c0ae8db8813304e409f8141013104fe7c581351f2904f609e8141011a3d7209ecf67026a3d7a09dc13b027a3f840ad8fcc827b043c0a58fd282773fb47eb81411fc904e67cb8f9f02363e32099cf691ee2046c7b0413182623edc7d7814b1f7904c60988fc702723f72098c11b02c63f3a097c17302363c0a000c251000104ae121800082530b840004127a4660002092c1e100010146028800082430b7c000411f83f2000208ec20b0001036e06d8000808f011c00041138406000206ec0dd000104464358000821b08d40004101843e000200dc01b000103de88f800080e301c400040ed8ec60002075c1d70001039e0b2800081c70edc00040e19efe000206fc6c1000103662348000819f103400040c9888e0002060c46b000102ce1cc80008153120c00040a788fe0002052c47b0001027e2248000813302347c4409180ba224a047c08f1ec205f46b7408f822a05ec6b4405d83be0172042c6df000101ce279811280df050c000405b827e000201fc1e703da405c23e4025a0e62f7a003c4810001000e1088007041e3d72000c003000100264268846800f084410780271ad5000e004802500060ad42ec85650c6e00a4071806f051e1c9411c81cb00461a8c3ab83a704d600fc20d86d90795000e2c0802501b20a2c31882b50bb2000c2b2800702e21f2407e805b0ca215f4093811d01be0644266405b87221cb42a584d7013213b2012c029014a16ec07b80a5005216e405380d300e6001c0018025011e1f64110809100b6078c2be405b83c612440b58cd7040e4092012c073000e0094054805b0c860e1c2a582af08ce218202dc029014a16ec2868161015201cc0428029014a16ec286816100b602a4039838309da119c04f408583e20804080849101920212039c029014a16ec00380a701ce37d42dc800301da19440b58073015201bc3ec8221075610242ee87a5216902a6001857d000e194401480a50b7614340b08201024d01ce00380030ca203041238073024d029e05280a70076001c0018667015219441c380d3025502a601480a50b76001c6fa800301fa199c053803b02d63a343118e92814f00a42dd8007000610c433380fd1bea06fc05c81a8814b001c2c080030ab6029c06c8667014a091c0488665016602a42ea91a509ad02a60b580a88167000c1e18491035a2182054cc212295029605380a501820a342ec826301d617bc0dd40a5800e453c01480a9051e0b1413280b3014a16f2054c007229e156c0888752814f156c08685ab014e08ac07082470151029e0868515004a029c06082470bb2155c32484d31055029e086855b019e45cc05340a5814a407c61c40cf821a08842d580cf08121892067c58101b20a2c222810d0a42174431f878d0f2a400434480ce821b156c01485bd0a1a142c0868111051e204c13582650a3a0eb4162877523aa008a088d07d014d043601485bd01ef0304123828d0bb2098c075c5ef0a590386282806f014f001c05381270706469427640a781c2152c41880a681c3000c100815504de1942003c007036e0022003c0f70052066406980eb0b7216f4286814f075615ac3ba8003000e15f41ff8491022244dc1fe80d7005a1774070400781ee00a42c080d901a616e42de850d029e15ac0758775088a001c0f183fd01ce04341fb8017235903ae01480f70332160400180d90012199c0db80eb01a6078a07bc02901ee002408f800301fa199c2c080d9088a06dc07582cf03c616840af815d1d6903ae001866707fe124426b80a70bfa1adc34280ea823f00a408f81210c3e16ec3e9856f0471048608f802900120ac4290802f024212bc2dd826b04ba14342858619204a17c2090c409005200240db85150b5618943ba81590792032c03f411f80520024158903904ba12bc28a856f0b5608e4204862e819f0b4c053c0030922))) (q (q (ReplayFast.packedGroup 6 0x3dc40bf8fdc802f000c042800300fe488c03c400b800e000c005807f002a057c11f800300fe05a40a18ec301010056001807f00f2005c00a822c802f13cc042920e8017006400b801f0042000c73781071d66016c005401f86ce007a010c1350032005c00f802100b6041c00183671d6a002e00581e48043000c1b38e70803f000c00dc13100c6001c0b48182802f000c01c801b06ce000c00b401ba28604c200cc00702d2000c00c813100c6060a00cc141011a001400381690136000c00c84f309de13c409981eb1f6a07442ca8034803300148308141011a001c0018367026605dc77b40078006006400d801f004202340a08f3300c610ac72d8107000e3a3a010c003003e3cd409a8f3b00c600842158e5c8043000c0838e91000f016c003401f803e3cd40138d5a803f02340af8d588037000c00d8f09215604c200dc00300fe01e41e6801b0285006600180190f7a006400f8163004242ac7a340218032007c0bc83670481007e00c90ab1e6d006e83c8619022500660028003026201e4099801b1e6e43d427a90f10a1e224c03780370f860d84010819f0031006e00d800300f204cc098800502363cf487a84f521e2143c449806f006e1f0c1b08021003e006200dc00300f204cc09880051f6e3d0487a84f521e204bc287889300de00dc0da87c306c2008400cc0e9137500367158e31023638d2003c01101f100160068005000d005e04c80158c3e0382006c00300f2047406485bf01c217bc090801700f5002e03c8123024900160058003017e001403c40078006002c00680c7000e4492006c00b000602e403c800705fd002e001813100fe018c0a540078006002c30c80068017000c1b38142800f38fc08940058006021491140038166001c052800b00060e7c362922301ce18443e640038016016c06280070166001400180d10f22428429e4005801600a400380050166003400a80910b3e164c7f74015801600a4095400d801600a409580c5000a00342cf85930465003600580b300520242005c0c5000e00140058057002a167c2d28593046e003409c8fec802b01140a4400d89a2006a005c0c5014a001c06480b32156003487b80591df20e9400a800b00a2419400b843723be121a006c0a5000e032400280b30052003400c802f00ba414417c801502060e948b38635086d006601f800d003100fe01f800d1f0100fe00685931fe5006e05980291dda19dc86140198b4a162c7c2400d8b0a167c2cb8f82800b029c05e80a5000a006406180b30052006c26a83b305ce0034005906500560efc28d85c70c6e09a4139803f0af5006e01480070166001470580530032065c061837b03b6006c3e49017008d006e0e0826705ba00ec58b8119165d0016003801900520014095825e800b0064014800501ba15ea002c029003202cc02d90f71e1642ac7fa82e900a6006c2ad806f01860dec1068005202601ac095823080d7065c11780bb066611941b8872b0d520f4c06b814480a70064059802900ba42f482382b90202014c38885550f02185416a825d000e097c7fa8f3080a702cc014801900ba42f482382b90cee041477684d100a6015e003825e80a742ac0c9401b803601bc0148ab90166065c19980190ab60dec02d895f0372286402b810d09a2014a02bc019016600a4029805d208d014e059801b1c1600a4037819715720ccc061837b0382414c05b82170521006e0148019018a001c00d812b026d006e0378029157202cc0cb83330032156c1bd805b12be06e450c80bd08ca030c17490ab09f203741b8820d208e1cac80986a90e9602da00cc00700a602cc705801b0032031409b82f920a205140738229002d014e01480bd00b60314003801b003201bc05980c300a604dc04790ab05f207ac0458073090e19dc08181c080a700a405e80c5014a001c00d801900de030c059806b00a605240698d51030a36b2029c0bd00a607ac0e480290166030c03780190036001c05280c500d6016c01d804500da015c0ad81851a99015e09c8d9b1a3634a402b84e706de01f2036c15d0216042408a8e731ffe3ae2022c06d02ba0112036cd6b02b635c2029c0290166030c03780190036001c05280c5017a01ac02d80cd00a601d401d80db00da10b40ba809d03fe348206dc0db022a056c6cf81d51a49036e09c81d503fe34a203ac14901b6044403a8e3b03aa3fb204ecb17013a2622088cd2703aa36c206dcfd303aa38c2029c029016601bc00c8007018a02f4061801b014a01ac06680d31712014c8a0803b148103360698c411efa12f46a6815b1aa5022e8ed824b030101ae85582f920a207ac00a800b05ce3fec06d821d00da070403991cb031201aa039ca1903fa269200dc007005202cc02e849f092a006403780c300e642ac27f80a5018a029c00d8137046e0b9c70580ed001a002c0e0833d0056022c07a822f00ce007c133408b8c6a0efc3204073818a00a400c80730166017424f849500de030c052805b017a029c43e803b011604dc04784fd2396006c08880cd20a603d2066c1452152033411380e4822304dc006800b067a0bec1d28189086d022e2ed82e71c16003400581c1067a00ac045804703120efa045c03113da2b040f9853c80e702f4014801903d6022c520850303d600a400c808b148201bc50c84fd00e5022e059803b072a) (ReplayFast.packedGroup 5 0xec0698d988017156c3be4009800a000c00080c71d9a414c06480f7001a021c02d806f00122b14148895b04c214ba004c00d0012488c00780030002031c00280430f22025c7669053019203dc0fe800a802b03cc50a4013a38207cc005400f80060134025400b815627ba004c003000a000406380c901ee0034766805b00de02240a390f70b42025c08b85b702ce099c5208b17131213845604001800a000c0008147027e1dca000c003000a016c0008013001e01bc064800b001219dc2a3801a8013016c00a801d0002000c0098005001e005c17280c900120e9c77880e50bba0f1a004c003000a016c0008013001e01bc044800b0032007c265802309ea002400284cb094615448da8248803f002c037805b0002000c0098005001e03242998537003700ec07b80f48033001417286d68017016c00180050002004c00780b50192002a00ac06f00b600040018013000a003c07e82e50e2a062c1248014802f016c00980fd000600040448619002b08b40a08548801f022426582e701a2003c018809302be050469a81071a81004e00280030112132c05a805b01da049c2788065050200ac85080d901920e9421b808300ca02b4009811e80030004006c0030109000600180150112000400280d100b6132c1738031015e032408e861f078d000600180150112034c6b78da5016a016c0378005001a36c42ca8d99000636946d88369013e026c0008017162e26043b780ef0d6e35141f78065213603ec2c383a90259005e6b78d1900e203ac2a38007034e354402486d6800f26f44f3865f13d1000619f80030002001a006c003001a16ac5dd80de801b13bc04f80050996000c00680f706c60cdc2bb401581a635bc03490ab0d8a47b2006c00309de145478780230182038c09490a680172eec0544007800636946b78daf1b62366428984e706d20e4c398877103a6159c6ae81c906ad00160058007000a000c00b80b906ce0032005c00b002a001c1b3800b000a000c03c80b91c5e04d4714400b800e0014001808d02be002c03c80551a45002e0a0808d000e001405c83671c4d001e002800300fe001c005808d021e02e4716400b800e000c03f8005017207ea003c00300fe0014177800300fe001405c8e3b02c638aa002c0170006006c00b8367000a0064830800b000e000c099801f02ee3bea00fc0030266001400c90610016001c0bb812e80330064005800702d2026c002800309e613bc09981eb1c3a0d1451c85951fa6046c7e040198016001c0b4809b000a000c7b881d10032007c27984ef1f8e07ac0518fe0803f0064001800b1ee20014003906123750066003800b0006)) (q (ReplayFast.packedGroup 4 0x16c00680090e66001c005800f03d64494001803b027a28e449c80ef00ed003e05c80008017000405c8001000e000c0028e0d013e03dc0068009007a43c470e803b002201bc07a91b51e31001e00180050002383404f80f7001a0024892803d21e201bc05c81dd15ae157c0658ef10c32001c70e8837028200ec0098f4e800f001400080031c1a16e456b902d017e02e40ee806f013e03dc0008005007a43c40f5800d224a000c003800b00760052003c007027a2682005c00300be0812004c005000238340018009084a43b4005800f0bba128c2dc400f800200147068009084a43b4005800f01820034892803d21e2000c03780b90bce03d401d813d1c3a053451c400f800a000401e90f1017207aa005c009000a0004706800b0b5602fc37b400b89de00140008e0d00120304213809f0006411c7694009800a00040948e0c8003003400480012446000c02d80fd007603c411e40018016002400280030002031c7669053019203dc0068089215643dc2d081170b6e00ec70e802c8017002400280030002031c766800d00de002c01d800f011242ac87b85a11c3a045c50c400f801200142658003000200ec06380410a1e13d47be400b800a000c00080c71d9a414c03782910012032407b800d010e16f42dc92230a5e1a9c0058abd00ce) (q (ReplayFast.packedGroup 3 0x16f405480c101aa0022005c0010006001401e80b9001a02fc0948bbb09a210940058033014243c4894800f0022001c000800d2252004c0a081948027000c30440118006056c08781851ecd003e00383948017016c09480c1000a000401e800d000e004403d910f00c2002c012862c801700040069129000e001401e8003027616ec0588167012a013a004c001001a44a40038003022e07040cf8266800f000400384ef000a38340048003013e03dc823901901fd002604f80030b5602a405f8bba800f00140008e0d001a027c01e90f1000603dc003800b001e07ac0048a4100de29143318a1480130004002803d21e2) (ReplayFast.packedGroup 0 0x33c0018005000200f4003800b1c160b9c3e280c9017e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31807 : (runProg 6 (evenMask 217) (s31807,get4 s31807 0) p31807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h27 h64 h72 h76 h80 h88 h100 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u27 (R u20 (R u12 Z1421 12) 20) 27)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31807 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4351,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1216,(R Z5511 u100 100),Z1216,Z1216⟩,⟨(R u12 Z2249 12),Z6238,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3026 124),Z7082,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1505 29),(R Z5628 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2479 80),(R Z6466 u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3326,Z7311,Z3326,Z3326⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4696,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R Z1817 u103 103),(R Z5795 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6638,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3617,Z7531,Z3617,Z3617⟩⟩,⟨⟨(R u20 Z999 20),(R Z5288 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2033,Z6030,Z2033,Z2033⟩,⟨Z2840,(R Z6833 u28 28),Z2840,Z2840⟩,⟨Z3852,(R Z7673 u88 88),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4387,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1345,(R (R Z5543 u100 100) u103 103),Z1345,Z1345⟩,⟨(R u109 Z2316 109),Z6278,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3094 124),(R (R Z7107 u28 28) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4568 u100 100),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1556 29),(R Z5712 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z6504 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,(R Z7338 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4731,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1834,(R Z5831 u103 103),Z1834,Z1834⟩,⟨Z2734,(R Z6736 u88 88),Z2734,Z2734⟩,⟨Z3671,(R Z7570 u88 88),Z3671,Z3671⟩⟩,⟨⟨Z1096,Z5425,Z1096,Z1096⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z2856,Z6853,Z2856,Z2856⟩,⟨Z3885,(R Z7706 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4432 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u27 Z1384 27) u28 28),Z5573,(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,⟨(R u45 Z2337 45),Z6386,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3205 u128 128),Z7175,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u72 Z392 72),Z4614,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u80 Z1638 80),Z5739,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),Z6550,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,Z7379,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z813 80),Z5234,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1936,Z5958,Z1936,Z1936⟩,⟨Z2773,Z6770,Z2773,Z2773⟩,⟨Z3724,Z7605,Z3724,Z3724⟩⟩,⟨⟨(R Z1144 u88 88),Z5459,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2180 106),(R Z6124 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2895 49),Z6896,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4219,Z7750,Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1488 93),Z5607,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3272 64),(R Z7229 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4644 u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1737 u42 42),(R (R Z5764 u100 100) u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),Z6586,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,(R Z7507 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R Z931 u84 84),Z5266,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1973,Z5994,Z1973,Z1973⟩,⟨Z2797,Z6813,Z2797,Z2797⟩,⟨Z3793,(R Z7645 u88 88),Z3793,Z3793⟩⟩,⟨⟨Z1172,(R Z5482 u103 103),Z1172,Z1172⟩,⟨Z2213,Z6182,Z2213,Z2213⟩,⟨(R u106 Z2978 106),(R Z6985 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z4252,Z7799,Z4252,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4356,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5517,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6248 u88 88),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3033 124),Z7086,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u14 Z255 14),Z4547,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1509 29),Z5639,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),(R Z6474 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3337,Z7318,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z574 12),Z4704,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨(R Z2649 u60 60),Z6660,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3632,Z7537,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z1008 20),Z5299,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2041,Z6038,Z2041,Z2041⟩,⟨Z2844,Z6840,Z2844,Z2844⟩,⟨Z3866,(R Z7688 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,Z4402,Z35,Z35⟩,⟨Z1353,(R Z5549 u100 100),Z1353,Z1353⟩,⟨(R u109 Z2320 109),(R Z6354 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7129,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4582 u100 100),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 (R u27 Z1566 27) 29),(R Z5717 u103 103),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u113 Z2516 113),(R Z6514 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3452,(R Z7345 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5212 u100 100),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1838,Z5853,Z1838,Z1838⟩,⟨Z2750,Z6742,Z2750,Z2750⟩,⟨Z3680,(R Z7579 u28 28),Z3680,Z3680⟩⟩,⟨⟨Z1108,Z5432,Z1108,Z1108⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6080,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u64 Z2860 64),Z6858,(R u64 Z2860 64),(R u64 Z2860 64)⟩,⟨Z3958,(R Z7715 u28 28),Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4446,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z5579,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨(R u109 Z2357 109),(R Z6402 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,Z7180,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z408 1),Z4619,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5745,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6560,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3514,Z7491,Z3514,Z3514⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5239 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨Z2777,(R Z6795 u28 28),Z2777,Z2777⟩,⟨Z3738,Z7614,Z3738,Z3738⟩⟩,⟨⟨Z1148,(R Z5464 u100 100),Z1148,Z1148⟩,⟨(R u106 Z2186 106),Z6134,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2933 113),(R Z6947 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4231,Z7770,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4518,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1492 93),(R Z5612 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6436,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3279 64),(R Z7235 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4676,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1765,(R Z5775 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6604,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,(R Z7512 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z936,(R Z5271 u100 100),Z936,Z936⟩,⟨Z1983,Z6002,Z1983,Z1983⟩,⟨Z2815,(R Z6819 u88 88),Z2815,Z2815⟩,⟨Z3810,(R Z7653 u88 88),Z3810,Z3810⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5487 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2225,(R Z6191 u28 28),Z2225,Z2225⟩,⟨(R u124 Z2985 124),Z7009,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4318,Z7810,Z4318,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1304 u91 91),Z5533,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2298 45),Z6256,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3080 124),Z7091,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4552,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1530 93),Z5645,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2500 49),(R Z6482 u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3373,Z7324,Z3373,Z3373⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4714,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1826,Z5813,Z1826,Z1826⟩,⟨Z2681,Z6674,Z2681,Z2681⟩,⟨Z3639,Z7543,Z3639,Z3639⟩⟩,⟨⟨(R u29 Z1044 29),Z5305,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2053 u8 8),Z6052,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z2848 64),Z6844,(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z3875,(R Z7692 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4407,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,Z5557,Z1357,Z1357⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7138,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4588 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1581 93),Z5723,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6535,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3458,(R Z7350 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z755 80),Z5218,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨Z2762,(R Z6753 u28 28),Z2762,Z2762⟩,⟨Z3689,(R Z7583 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z1119,Z5438,Z1119,Z1119⟩,⟨(R u106 Z2166 106),Z6088,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2878,Z6865,Z2878,Z2878⟩,⟨Z4202,Z7735,Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4451,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1474 29),Z5586,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6412,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3258 u128 128),Z7205,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4628 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6572,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3539,Z7495,Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5245,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨Z2782,Z6799,Z2782,Z2782⟩,⟨Z3759,(R (R Z7635 u28 28) u88 88),Z3759,Z3759⟩⟩,⟨⟨Z1154,(R Z5469 u100 100),Z1154,Z1154⟩,⟨Z2197,Z6146,Z2197,Z2197⟩,⟨Z2946,Z6953,Z2946,Z2946⟩,⟨Z4236,Z7777,Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z139,(R Z4523 u103 103),Z139,Z139⟩,⟨(R u93 Z1496 93),(R Z5617 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7257,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4686,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨Z1788,(R Z5781 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3579,(R Z7516 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z5276 u100 100),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1998,Z6010,Z1998,Z1998⟩,⟨Z2822,(R Z6823 u88 88),Z2822,Z2822⟩,⟨Z3818,(R Z7660 u88 88),Z3818,Z3818⟩⟩,⟨⟨(R u20 Z1202 20),Z5498,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2236,Z6200,Z2236,Z2236⟩,⟨(R u106 Z2989 106),Z7017,(R u106 Z2989 106),(R u106 Z2989 106)⟩,⟨(R Z4332 u100 100),Z7825,(R Z4332 u100 100),(R Z4332 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4371,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1328 u28 28),Z5538,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6264,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u124 Z3087 124),(R Z7096 u28 28),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4558 u100 100) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1552 u78 78),Z5652,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2508 113),(R Z6496 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,(R (R Z7332 u28 28) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4719,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1830,(R Z5826 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6724,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3645,Z7550,Z3645,Z3645⟩⟩,⟨⟨(R u93 Z1082 93),Z5312,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u72 Z2071 72),(R Z6060 u28 28),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2852,Z6849,Z2852,Z2852⟩,⟨Z3880,(R Z7699 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4419,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1380 27),(R Z5562 u103 103),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2329,Z6378,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7148,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4603,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1594 93),(R Z5728 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6542,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3464,Z7364,Z3464,Z3464⟩⟩,⟨⟨(R u80 Z760 80),(R Z5227 u103 103),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u109 Z1906 109),Z5868,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z6766,Z2769,Z2769⟩,⟨Z3718,Z7591,Z3718,Z3718⟩⟩,⟨⟨Z1139,(R Z5454 u100 100),Z1139,Z1139⟩,⟨(R u106 Z2176 106),Z6114,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6870,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨Z4211,Z7742,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4456,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1484 93),Z5602,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z6418,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,(R Z7216 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4635 u103 103),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1733 u42 42),(R Z5757 u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2558 113),Z6579,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3546,(R Z7503 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z926,(R Z5260 u103 103),Z926,Z926⟩,⟨Z1968,(R Z5986 u28 28),Z1968,Z1968⟩,⟨Z2786,Z6808,Z2786,Z2786⟩,⟨Z3763,(R (R Z7639 u28 28) u88 88),Z3763,Z3763⟩⟩,⟨⟨Z1167,Z5475,Z1167,Z1167⟩,⟨Z2209,Z6154,Z2209,Z2209⟩,⟨(R (R Z2972 u42 42) u60 60),(R Z6974 u88 88),(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩,⟨Z4247,Z7787,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4532,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u29 Z1501 29),Z5623,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),(R Z6458 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,Z7307,Z3318,Z3318⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4691,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5788 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z6624,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3596,Z7523,Z3596,Z3596⟩⟩,⟨⟨(R u20 Z992 20),Z5283,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2003,Z6018,Z2003,Z2003⟩,⟨(R Z2836 u103 103),(R Z6829 u28 28),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3830,(R Z7667 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u20 Z1208 20),Z5504,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2240,Z6214,Z2240,Z2240⟩,⟨Z2999,Z7054,Z2999,Z2999⟩,⟨(R Z4338 u103 103),Z7846,(R Z4338 u103 103),(R Z4338 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1219 20),(R Z5513 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u12 Z2251 12),Z6242,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3028 124),(R Z7083 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4538,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5630 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2482 u128 128),(R Z6468 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3328,Z7312,Z3328,Z3328⟩⟩,⟨⟨(R Z564 u91 91),Z4701,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1819,Z5803,Z1819,Z1819⟩,⟨Z2626,Z6654,Z2626,Z2626⟩,⟨Z3618,Z7532,Z3618,Z3618⟩⟩,⟨⟨(R u20 Z1001 20),(R Z5290 u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2035,Z6032,Z2035,Z2035⟩,⟨Z2841,(R Z6834 u28 28),Z2841,Z2841⟩,⟨Z3854,(R Z7674 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1347,(R Z5545 u100 100),Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z6280,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3098 124),(R Z7110 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4572 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1557 29),(R Z5713 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z6506 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,(R Z7339 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4732,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1835,(R Z5833 u103 103),Z1835,Z1835⟩,⟨Z2742,Z6738,Z2742,Z2742⟩,⟨Z3672,(R Z7571 u88 88),Z3672,Z3672⟩⟩,⟨⟨Z1098,Z5426,Z1098,Z1098⟩,⟨(R u45 Z2096 45),Z6070,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u64 Z2857 64),Z6854,(R u64 Z2857 64),(R u64 Z2857 64)⟩,⟨Z3886,(R Z7707 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4435,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u27 Z1385 27) u28 28),Z5575,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6388,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3206 u128 128),(R Z7176 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4615,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u80 Z1644 80),Z5741,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3495,Z7390,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5236,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨Z2774,Z6771,Z2774,Z2774⟩,⟨Z3733,Z7606,Z3733,Z3733⟩⟩,⟨⟨(R Z1145 u88 88),Z5460,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 Z2183 106),(R Z6126 u28 28),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2901 49),Z6918,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨(R Z4223 u103 103),Z7754,(R Z4223 u103 103),(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4468,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1489 93),(R Z5608 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2396 45),Z6430,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3273 64),(R Z7231 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4647 u103 103),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u106 Z1755 106),(R (R Z5766 u100 100) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,(R Z7508 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z932 u84 84),Z5267,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1974,Z5996,Z1974,Z1974⟩,⟨Z2807,Z6814,Z2807,Z2807⟩,⟨Z3794,(R Z7646 u88 88),Z3794,Z3794⟩⟩,⟨⟨Z1173,(R Z5483 u103 103),Z1173,Z1173⟩,⟨Z2214,(R Z6186 u88 88),Z2214,Z2214⟩,⟨Z2979,(R Z6987 u28 28),Z2979,Z2979⟩,⟨Z4313,Z7803,Z4313,Z4313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4362,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1260 29),Z5519,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u124 Z2274 124),(R Z6250 u28 28),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3037,Z7087,Z3037,Z3037⟩⟩,⟨⟨(R u14 Z267 14),Z4548,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5641,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2494 49),(R Z6476 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3339,(R Z7320 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z580 12),Z4706,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1823,Z5809,Z1823,Z1823⟩,⟨(R u124 Z2659 124),Z6662,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3633,Z7539,Z3633,Z3633⟩⟩,⟨⟨(R (R u20 Z1013 20) u28 28),Z5301,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z2042,Z6046,Z2042,Z2042⟩,⟨(R u64 Z2845 64),Z6841,(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3868,(R Z7689 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4403,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,(R Z5550 u100 100),Z1354,Z1354⟩,⟨(R u109 Z2321 109),(R Z6356 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3102 124),Z7130,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4583 u100 100),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1567 29),Z5719,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R Z6518 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3454,(R Z7346 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5213,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1840,Z5855,Z1840,Z1840⟩,⟨Z2754,Z6744,Z2754,Z2754⟩,⟨Z3682,(R Z7580 u28 28),Z3682,Z3682⟩⟩,⟨⟨Z1111,(R Z5433 u100 100),Z1111,Z1111⟩,⟨(R u109 Z2121 109),Z6082,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z6860,Z2867,Z2867⟩,⟨Z4194,(R Z7725 u28 28),Z4194,Z4194⟩⟩⟩,⟨⟨⟨Z88,Z4447,Z88,Z88⟩,⟨(R u29 Z1469 29),Z5580,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),(R Z6404 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z7181,Z3211,Z3211⟩⟩,⟨⟨(R Z429 u13 13),Z4620,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6562,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,Z7492,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5241,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1946,Z5968,Z1946,Z1946⟩,⟨Z2778,Z6796,Z2778,Z2778⟩,⟨Z3741,Z7625,Z3741,Z3741⟩⟩,⟨⟨Z1149,(R (R Z5465 u100 100) u103 103),Z1149,Z1149⟩,⟨(R u106 Z2187 106),Z6136,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2934 113),(R Z6948 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4232,Z7771,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4519,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1493 93),(R Z5613 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6440,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3280 64),(R Z7241 u28 28),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u12 Z516 12),Z4678,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1770,(R Z5777 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3575,(R Z7513 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R Z5272 u100 100),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1984,Z6004,Z1984,Z1984⟩,⟨Z2817,(R Z6820 u88 88),Z2817,Z2817⟩,⟨Z3813,(R Z7654 u88 88),Z3813,Z3813⟩⟩,⟨⟨(R Z1197 u88 88),Z5494,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2229,(R Z6192 u28 28),Z2229,Z2229⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7011,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩,⟨Z4326,Z7818,Z4326,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4367,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,(R Z5534 u103 103),Z1307,Z1307⟩,⟨(R u45 Z2300 45),Z6258,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3081 124),Z7092,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4553 u100 100),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1531 93),Z5646,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6486 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7325,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4715,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1827,Z5816,Z1827,Z1827⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3641,Z7544,Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1070 93),Z5306,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2054 u8 8),(R Z6054 u88 88),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u64 Z2849 64),Z6845,(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3877,(R Z7694 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4414,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,Z5558,Z1358,Z1358⟩,⟨(R u109 Z2325 109),Z6367,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7139,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4592 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1582 93),Z5724,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6536,Z2522,Z2522⟩,⟨Z3460,Z7354,Z3460,Z3460⟩⟩,⟨⟨(R u80 Z756 80),Z5220,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u45 Z1873 45),Z5862,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,Z6754,Z2763,Z2763⟩,⟨Z3690,Z7588,Z3690,Z3690⟩⟩,⟨⟨Z1120,Z5439,Z1120,Z1120⟩,⟨(R u106 Z2170 106),Z6092,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2887 u128 128),Z6866,(R Z2887 u128 128),(R Z2887 u128 128)⟩,⟨Z4203,Z7736,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4452,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1477 29),(R Z5598 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6414,Z2382,Z2382⟩,⟨(R Z3259 u128 128),Z7206,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4630 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5753 u100 100) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6574,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3540,Z7496,Z3540,Z3540⟩⟩,⟨⟨Z883,Z5246,Z883,Z883⟩,⟨Z1960,Z5980,Z1960,Z1960⟩,⟨Z2783,Z6800,Z2783,Z2783⟩,⟨Z3760,(R (R Z7636 u28 28) u88 88),Z3760,Z3760⟩⟩,⟨⟨Z1155,(R Z5471 u100 100),Z1155,Z1155⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z6959 u88 88),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩,⟨Z4238,Z7778,Z4238,Z4238⟩⟩⟩,⟨⟨⟨Z141,(R Z4524 u103 103),Z141,Z141⟩,⟨(R u93 Z1497 93),Z5619,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z7259,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨(R u27 Z531 27),Z4687,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1789,(R Z5782 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6614,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R Z7517 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5279,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1999,Z6012,Z1999,Z1999⟩,⟨Z2828,(R Z6824 u88 88),Z2828,Z2828⟩,⟨Z3821,(R Z7661 u88 88),Z3821,Z3821⟩⟩,⟨⟨Z1203,Z5499,Z1203,Z1203⟩,⟨Z2237,Z6202,Z2237,Z2237⟩,⟨Z2990,Z7027,Z2990,Z2990⟩,⟨Z4333,Z7833,Z4333,Z4333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4378,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1330 u28 28),Z5540,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2313 109),Z6270,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3088 124),Z7099,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z300,(R (R Z4559 u100 100) u103 103),Z300,Z300⟩,⟨Z1553,(R Z5708 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z6498 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,(R Z7334 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4720,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1831,(R Z5827 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2719 113),Z6725,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3649,Z7555,Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5421 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u72 Z2072 72),Z6062,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2853,Z6850,Z2853,Z2853⟩,⟨Z3881,(R Z7700 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4426,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u27 Z1381 27) u28 28),(R Z5564 u103 103),(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨(R u45 Z2331 45),Z6380,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7152,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z386 72),Z4604,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1595 93),(R Z5730 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),Z6544,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,Z7370,Z3465,Z3465⟩⟩,⟨⟨Z776,Z5230,Z776,Z776⟩,⟨(R u109 Z1917 109),Z5871,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R Z6767 u88 88),Z2770,Z2770⟩,⟨Z3719,Z7597,Z3719,Z3719⟩⟩,⟨⟨Z1140,Z5455,Z1140,Z1140⟩,⟨(R u106 Z2177 106),Z6118,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6874,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨Z4212,Z7743,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4462,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1485 93),Z5603,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z6420,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3266 64),Z7217,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4636 u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1734 u42 42),(R Z5759 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2575,Z6580,Z2575,Z2575⟩,⟨Z3547,(R Z7504 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z927,Z5262,Z927,Z927⟩,⟨Z1969,(R Z5988 u28 28),Z1969,Z1969⟩,⟨Z2787,Z6810,Z2787,Z2787⟩,⟨Z3764,(R (R Z7641 u28 28) u88 88),Z3764,Z3764⟩⟩,⟨⟨Z1169,Z5476,Z1169,Z1169⟩,⟨Z2210,Z6156,Z2210,Z2210⟩,⟨(R u124 Z2973 124),(R Z6975 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4248,Z7789,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4533,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u29 Z1502 29),Z5624,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2470 80),(R Z6460 u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,(R Z7308 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z560 u76 76),Z4692,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5791 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z6630,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3614,Z7524,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z993 20),Z5284,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2030,Z6020,Z2030,Z2030⟩,⟨(R Z2837 u103 103),(R Z6830 u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3843,(R Z7668 u88 88),Z3843,Z3843⟩⟩,⟨⟨Z1210,Z5505,Z1210,Z1210⟩,⟨Z2241,Z6216,Z2241,Z2241⟩,⟨(R u27 Z3015 27),Z7055,(R u27 Z3015 27),(R u27 Z3015 27)⟩,(R Z4340 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4354,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1225 u8 8),Z5515,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u12 Z2260 12),Z6244,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3030 124),(R Z7084 u28 28),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z244,Z4539,Z244,Z244⟩,⟨(R u29 Z1507 29),(R Z5631 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R Z6470 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7313,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z567 12),Z4702,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1820,Z5805,Z1820,Z1820⟩,⟨Z2628,Z6656,Z2628,Z2628⟩,⟨Z3619,Z7533,Z3619,Z3619⟩⟩,⟨⟨(R u20 Z1002 20),(R Z5291 u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2036,Z6034,Z2036,Z2036⟩,⟨(R u64 Z2842 64),(R Z6836 u28 28),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3856,(R Z7678 u88 88),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4390 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1348,(R Z5546 u100 100),Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7111 u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4575 u100 100),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 (R u27 Z1564 27) 29),(R Z5715 u100 100),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u113 Z2514 113),(R Z6510 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3437,(R Z7341 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z724,Z5208,Z724,Z724⟩,⟨Z1836,(R Z5834 u103 103),Z1836,Z1836⟩,⟨Z2748,Z6739,Z2748,Z2748⟩,⟨Z3675,(R Z7572 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1101,Z5427,Z1101,Z1101⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6072,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u64 Z2858 64),Z6856,(R u64 Z2858 64),(R u64 Z2858 64)⟩,⟨Z3887,(R Z7712 u28 28),Z3887,Z3887⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4439 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1386 27),Z5576,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6394,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3207 u128 128),(R Z7177 u28 28),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4616,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5742,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2532 49),Z6554,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3496,(R Z7489 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5237 u100 100),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1940,Z5962,Z1940,Z1940⟩,⟨Z2775,Z6772,Z2775,Z2775⟩,⟨Z3735,Z7608,Z3735,Z3735⟩⟩,⟨⟨Z1146,Z5462,Z1146,Z1146⟩,⟨(R u106 Z2184 106),Z6130,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2921 113),(R Z6921 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4224 u103 103),Z7761,(R Z4224 u103 103),(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4515 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1490 93),(R (R Z5609 u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z6432,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3274 64),(R Z7232 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4648 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u106 Z1756 106),(R (R Z5767 u100 100) u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2586 49),Z6592,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3569,(R Z7509 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R Z933 u84 84),(R Z5268 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1975,Z5998,Z1975,Z1975⟩,⟨Z2809,Z6815,Z2809,Z2809⟩,⟨Z3795,(R Z7647 u88 88),Z3795,Z3795⟩⟩,⟨⟨Z1193,(R Z5484 u103 103),Z1193,Z1193⟩,⟨Z2215,(R Z6187 u88 88),Z2215,Z2215⟩,⟨(R u124 Z2983 124),Z6994,(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4314,Z7804,Z4314,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4363,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1286 93),Z5520,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z6252 u28 28),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3042,Z7088,Z3042,Z3042⟩⟩,⟨⟨(R Z270 u8 8),Z4550,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1527 93),Z5642,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),(R Z6478 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3341,(R Z7321 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4707,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1824,Z5810,Z1824,Z1824⟩,⟨(R u124 Z2665 124),Z6664,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3635,Z7540,Z3635,Z3635⟩⟩,⟨⟨(R (R u20 Z1014 20) u28 28),Z5302,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨Z2846,Z6842,Z2846,Z2846⟩,⟨Z3873,(R Z7690 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4404,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,(R Z5551 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2322 109),(R Z6358 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7131,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4584 u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1568 29),Z5720,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R Z6520 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,(R Z7348 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5216,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1841,Z5856,Z1841,Z1841⟩,⟨Z2757,Z6751,Z2757,Z2757⟩,⟨Z3684,(R Z7581 u28 28),Z3684,Z3684⟩⟩,⟨⟨Z1114,Z5434,Z1114,Z1114⟩,⟨(R u109 Z2122 109),Z6084,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,Z6863,Z2869,Z2869⟩,⟨Z4196,Z7733,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4448,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1470 29),Z5582,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6406 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u64 Z3216 64),(R Z7203 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4626 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5748,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6564,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,Z7493,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5242,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1948,Z5974,Z1948,Z1948⟩,⟨Z2780,Z6797,Z2780,Z2780⟩,⟨Z3756,(R (R Z7633 u28 28) u88 88),Z3756,Z3756⟩⟩,⟨⟨Z1151,(R Z5467 u100 100),Z1151,Z1151⟩,⟨(R u106 Z2188 106),Z6138,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2939 113),Z6950,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4234,Z7772,Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4520,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1494 93),(R Z5615 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6442,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3284 64),(R Z7246 u28 28),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4679,(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,⟨Z1786,(R Z5778 u100 100),Z1786,Z1786⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3577,(R Z7514 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z981,(R Z5273 u100 100),Z981,Z981⟩,⟨Z1987,Z6006,Z1987,Z1987⟩,⟨Z2818,(R Z6821 u88 88),Z2818,Z2818⟩,⟨Z3816,(R Z7655 u88 88),Z3816,Z3816⟩⟩,⟨⟨(R Z1198 u88 88),Z5495,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2232,Z6194,Z2232,Z2232⟩,⟨(R u124 Z2987 124),Z7012,(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨Z4327,Z7819,Z4327,Z4327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4368,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1316,Z5536,Z1316,Z1316⟩,⟨(R u45 Z2302 45),Z6260,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3082 124),Z7093,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4555 u100 100),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1533 93),Z5648,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z6488 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z7328,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4716,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1828,(R Z5823 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6692,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3642,Z7546,Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1076 93),Z5308,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2055 u8 8),(R Z6056 u88 88),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2850,Z6846,Z2850,Z2850⟩,⟨Z3878,(R Z7697 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4415,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1359,(R Z5560 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2326 109),Z6368,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7145,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4599,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1583 93),(R Z5726 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6538,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,Z7362,Z3462,Z3462⟩⟩,⟨⟨(R u80 Z757 80),Z5221,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u45 Z1886 45),Z5864,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2764,Z6755,Z2764,Z2764⟩,⟨Z3691,Z7589,Z3691,Z3691⟩⟩,⟨⟨Z1128,Z5441,Z1128,Z1128⟩,⟨(R u106 Z2171 106),Z6096,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6867,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z4204,Z7737,Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4454,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1479 29),Z5599,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2383 45),Z6415,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3260 u128 128),Z7209,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z455,(R Z4631 u103 103),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5755 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6576,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3542,(R (R Z7501 u28 28) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z894 20),(R Z5258 u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1962,(R Z5982 u88 88),Z1962,Z1962⟩,⟨Z2784,(R Z6806 u88 88),Z2784,Z2784⟩,⟨Z3761,(R (R Z7637 u28 28) u88 88),Z3761,Z3761⟩⟩,⟨⟨Z1158,(R Z5472 u100 100),Z1158,Z1158⟩,⟨Z2199,Z6150,Z2199,Z2199⟩,⟨(R (R Z2969 u42 42) u60 60),(R (R Z6971 u28 28) u88 88),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩,⟨Z4239,Z7782,Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4530,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u93 Z1498 93),Z5620,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R Z6454 u88 88),Z2435,Z2435⟩,⟨(R u64 (R Z3289 u60 60) 64),Z7265,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨Z551,Z4688,Z551,Z551⟩,⟨Z1791,(R Z5784 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,(R Z7519 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z988 u91 91),Z5280,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2001,Z6014,Z2001,Z2001⟩,⟨Z2831,(R Z6825 u88 88),Z2831,Z2831⟩,⟨Z3823,(R Z7662 u88 88),Z3823,Z3823⟩⟩,⟨⟨Z1205,Z5501,Z1205,Z1205⟩,⟨Z2238,Z6204,Z2238,Z2238⟩,⟨(R u106 Z2991 106),Z7029,(R u106 Z2991 106),(R u106 Z2991 106)⟩,⟨Z4334,Z7835,Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4379,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1335,Z5541,Z1335,Z1335⟩,⟨(R u109 Z2314 109),Z6272,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3092 124),Z7100,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z320,(R (R Z4560 u100 100) u103 103),Z320,Z320⟩,⟨(R u29 (R u27 Z1554 27) 29),(R (R Z5709 u100 100) u103 103),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u113 Z2510 113),(R Z6500 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3403,(R Z7336 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4729,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1832,(R Z5828 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z6734,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3653,Z7559,Z3653,Z3653⟩⟩,⟨⟨Z1091,Z5422,Z1091,Z1091⟩,⟨(R u72 Z2076 72),Z6064,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u64 Z2854 64),Z6851,(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z3882,(R Z7702 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4428,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u27 Z1382 27) u28 28),(R Z5565 u103 103),(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u45 Z2332 45),Z6382,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3169 64),Z7154,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4607,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1606,(R Z5731 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6546,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,Z7377,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5231,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1920 u103 103),Z5954,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,(R Z6768 u28 28),Z2771,Z2771⟩,⟨Z3721,Z7598,Z3721,Z3721⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5456 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2178 106),Z6120,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6876,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,⟨(R Z4215 u100 100),Z7748,(R Z4215 u100 100),(R Z4215 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1486 93),Z5604,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),Z6422,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3267 64),Z7219,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4642 u103 103),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1735,(R Z5760 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z6582,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3550,(R Z7505 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z929,Z5263,Z929,Z929⟩,⟨Z1971,Z5990,Z1971,Z1971⟩,⟨Z2795,Z6811,Z2795,Z2795⟩,⟨Z3765,(R Z7643 u88 88),Z3765,Z3765⟩⟩,⟨⟨Z1170,Z5477,Z1170,Z1170⟩,⟨Z2211,Z6164,Z2211,Z2211⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z6977 u88 88),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩,⟨Z4250,Z7797,Z4250,Z4250⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4534,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5626 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2474 80),(R Z6462 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,(R Z7309 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4694,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5792 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z6632,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3615,Z7525,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z995 20),(R Z5286 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2031,Z6022,Z2031,Z2031⟩,⟨(R Z2838 u103 103),(R Z6831 u28 28),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3847,(R Z7669 u88 88),Z3847,Z3847⟩⟩,⟨⟨(R u20 Z1212 20),Z5508,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨(R u27 Z3018 27),(R Z7056 u88 88),(R u27 Z3018 27),(R u27 Z3018 27)⟩,Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4355,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1254,Z5516,Z1254,Z1254⟩,⟨(R u106 Z2269 106),(R Z6246 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 Z3031 124),Z7085,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5638,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2491 49),(R Z6472 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3335,Z7314,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z569 12),Z4703,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1821,Z5806,Z1821,Z1821⟩,⟨(R u20 Z2647 20),Z6658,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3620,Z7534,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z1005 20),Z5298,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2038,Z6036,Z2038,Z2038⟩,⟨Z2843,Z6839,Z2843,Z2843⟩,⟨Z3861,(R Z7680 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4392 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1349,(R Z5547 u100 100),Z1349,Z1349⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7128,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4576 u100 100),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 (R u27 Z1565 27) 29),(R Z5716 u100 100),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u113 Z2515 113),(R Z6512 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R Z7344 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5209,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1837,(R Z5837 u103 103),Z1837,Z1837⟩,⟨Z2749,Z6741,Z2749,Z2749⟩,⟨Z3679,(R Z7578 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z1107,Z5429,Z1107,Z1107⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6078,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2859,Z6857,Z2859,Z2859⟩,⟨Z3888,(R Z7713 u28 28),Z3888,Z3888⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4440 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u124 Z1452 124),Z5577,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6396,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3208 u128 128),Z7179,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4618,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5743,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6556,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3512,(R Z7490 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5238,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,Z5964,Z1943,Z1943⟩,⟨Z2776,(R Z6794 u88 88),Z2776,Z2776⟩,⟨Z3737,Z7612,Z3737,Z3737⟩⟩,⟨⟨(R Z1147 u88 88),Z5463,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 Z2185 106),Z6132,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2927 113),Z6946,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4230,Z7769,Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4516 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1491 93),(R Z5611 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z6434,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3278 64),(R Z7234 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z512,Z4675,Z512,Z512⟩,⟨(R Z1761 u100 100),(R Z5774 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3572,(R Z7510 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z934,(R (R Z5269 u100 100) u103 103),Z934,Z934⟩,⟨Z1976,Z6000,Z1976,Z1976⟩,⟨Z2810,(R (R Z6818 u28 28) u88 88),Z2810,Z2810⟩,⟨Z3799,(R Z7652 u88 88),Z3799,Z3799⟩⟩,⟨⟨(R Z1195 u88 88),(R Z5486 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2223,(R Z6190 u28 28),Z2223,Z2223⟩,⟨(R u124 (R u106 Z2984 106) 124),Z7004,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩,⟨Z4316,Z7808,Z4316,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1287 93),(R Z5532 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),Z6254,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3051 u91 91),Z7089,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u72 Z276 72),Z4551,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1528 93),Z5643,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),(R Z6480 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3372,Z7322,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4708,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1825,Z5812,Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u100 100),Z6668,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3637,Z7542,Z3637,Z3637⟩⟩,⟨⟨Z1042,Z5303,Z1042,Z1042⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨Z2847,Z6843,Z2847,Z2847⟩,⟨Z3874,(R Z7691 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4406,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,Z5554,Z1356,Z1356⟩,⟨(R u109 Z2323 109),Z6362,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7137,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4587 u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1569 29),Z5721,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z6534,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3456,(R Z7349 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z750 u13 13),Z5217,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1843,Z5858,Z1843,Z1843⟩,⟨Z2760,(R Z6752 u88 88),Z2760,Z2760⟩,⟨Z3688,(R Z7582 u28 28),Z3688,Z3688⟩⟩,⟨⟨Z1117,Z5437,Z1117,Z1117⟩,⟨(R u106 Z2164 106),Z6086,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2872,Z6864,Z2872,Z2872⟩,⟨Z4199,Z7734,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4450,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1473 29),Z5583,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6410,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3237,(R Z7204 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z440 65),(R Z4627 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5749,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6570,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,Z7494,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5243,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1949,Z5976,Z1949,Z1949⟩,⟨Z2781,Z6798,Z2781,Z2781⟩,⟨Z3758,(R (R Z7634 u28 28) u88 88),Z3758,Z3758⟩⟩,⟨⟨Z1152,(R Z5468 u100 100),Z1152,Z1152⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨Z2942,Z6952,Z2942,Z2942⟩,⟨Z4235,Z7776,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4522 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1495 93),(R Z5616 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6444,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z7249,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨(R u12 Z519 12),Z4680,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1787,(R Z5779 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2602 113),Z6610,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,(R Z7515 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5275 u100 100),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1996,Z6008,Z1996,Z1996⟩,⟨Z2820,(R Z6822 u88 88),Z2820,Z2820⟩,⟨Z3817,(R Z7657 u88 88),Z3817,Z3817⟩⟩,⟨⟨(R Z1199 u88 88),Z5497,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7014,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩,⟨(R Z4330 u100 100),Z7823,(R Z4330 u100 100),(R Z4330 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4370,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨(R u45 Z2304 45),Z6262,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3086 124),(R Z7095 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4556 u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1535 93),Z5649,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z6494 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,Z7330,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4718,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1829,(R Z5824 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z6719 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3644,Z7547,Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1077 93),Z5309,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2070,(R Z6058 u28 28),Z2070,Z2070⟩,⟨(R u64 Z2851 64),Z6848,(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3879,(R Z7698 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1375 27),(R Z5561 u103 103),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u109 Z2328 109),Z6374,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7146,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z383 72),Z4600,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1593 93),(R Z5727 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z7363,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z758 80),Z5222,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u109 Z1905 109),Z5865,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z6756,Z2768,Z2768⟩,⟨Z3716,Z7590,Z3716,Z3716⟩⟩,⟨⟨Z1131,Z5442,Z1131,Z1131⟩,⟨(R u106 Z2175 106),Z6108,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2889 u88 88),Z6869,(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z4210,Z7741,Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4455,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5600 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2384 45),Z6416,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3261 u128 128),(R Z7215 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z459,(R Z4632 u103 103),Z459,Z459⟩,⟨Z1712,(R Z5756 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6578,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3543,(R Z7502 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z908,Z5259,Z908,Z908⟩,⟨Z1963,(R Z5984 u88 88),Z1963,Z1963⟩,⟨Z2785,(R Z6807 u28 28),Z2785,Z2785⟩,⟨Z3762,(R (R Z7638 u28 28) u88 88),Z3762,Z3762⟩⟩,⟨⟨Z1160,(R Z5473 u103 103),Z1160,Z1160⟩,⟨Z2203,Z6152,Z2203,Z2203⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z6973 u88 88),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩,⟨Z4246,Z7783,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4531,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u93 Z1499 93),Z5621,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u64 Z2452 64),(R Z6456 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩,⟨⟨Z556,Z4690,Z556,Z556⟩,⟨Z1811,(R Z5785 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z6620,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3595,Z7522,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z990 20),Z5281,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2002,Z6016,Z2002,Z2002⟩,⟨(R Z2834 u103 103),(R Z6826 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3824,(R Z7663 u88 88),Z3824,Z3824⟩⟩,⟨⟨(R u20 Z1206 20),Z5502,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2239,Z6210,Z2239,Z2239⟩,⟨(R u106 Z2992 106),(R Z7042 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩,⟨Z4336,Z7844,Z4336,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4380,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1344,(R Z5542 u100 100),Z1344,Z1344⟩,⟨(R u109 Z2315 109),Z6274,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3093 124),Z7101,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4565 u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1555 29),(R Z5711 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z6502 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,(R Z7337 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4730,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1833,(R Z5830 u103 103),Z1833,Z1833⟩,⟨Z2731,Z6735,Z2731,Z2731⟩,⟨Z3656,(R (R Z7567 u28 28) u88 88),Z3656,Z3656⟩⟩,⟨⟨Z1095,(R Z5423 u103 103),Z1095,Z1095⟩,⟨(R (R Z2077 u100 100) u103 103),Z6066,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u64 Z2855 64),Z6852,(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨Z3883,(R Z7705 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4431 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u27 Z1383 27) u28 28),Z5572,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6384,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3183,Z7165,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4608,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5738,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2529 49),Z6548,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,Z7378,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5233,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1924,Z5956,Z1924,Z1924⟩,⟨Z2772,Z6769,Z2772,Z2772⟩,⟨Z3722,Z7599,Z3722,Z3722⟩⟩,⟨⟨(R Z1143 u88 88),Z5458,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2179 106),(R Z6122 u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2893,Z6887,Z2893,Z2893⟩,⟨(R Z4216 u100 100),Z7749,(R Z4216 u100 100),(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4466,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1487 93),Z5606,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6426,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3268 64),(R (R Z7227 u28 28) u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4643 u103 103),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R Z1736 u42 42),(R (R Z5763 u100 100) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),Z6584,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3563,(R Z7506 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R Z930 u84 84),Z5264,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1972,Z5992,Z1972,Z1972⟩,⟨Z2796,Z6812,Z2796,Z2796⟩,⟨Z3767,(R Z7644 u88 88),Z3767,Z3767⟩⟩,⟨⟨Z1171,Z5480,Z1171,Z1171⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨(R u124 Z2976 124),(R Z6984 u28 28),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4251,Z7798,Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4535,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1504 29),(R Z5627 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2476 80),(R Z6464 u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3321,Z7310,Z3321,Z3321⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4695,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R Z1815 u100 100),(R Z5794 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2616 113),Z6634,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3616,Z7528,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z996 20),(R Z5287 u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2032,Z6024,Z2032,Z2032⟩,⟨(R Z2839 u103 103),(R Z6832 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3848,(R Z7670 u88 88),Z3848,Z3848⟩⟩,⟨⟨(R u20 Z1214 20),Z5510,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2247,Z6220,Z2247,Z2247⟩,⟨(R Z3020 u60 60),Z7064,(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4350⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31807 ok31807)
