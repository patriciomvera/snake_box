import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s38824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023657) (lf 8781442889593360089100) (lf 57349)) (node (lf 13745439023113) (lf 85766739353628) (lf 8781587024572645507120) (lf 13745439023113)) (node (lf 134702322458773) (lf 783709902878392344) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 129752774959212) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 13355901063) (lf 3424537) (lf 9002686729286012026900) (lf 13355901063)) (node (lf 35736342732817) (lf 918841538044854318) (lf 35736342732817) (lf 35736342732817)) (node (lf 1515673) (lf 8264961085922410414108) (lf 1515673) (lf 1515673)) (node (lf 1827019) (lf 1071941933398343700) (lf 1827019) (lf 1827019))) (node (node (lf 7526974222789667537028) (lf 3342661) (lf 8781478923887937257494) (lf 7526974222789667537028)) (node (lf 15637815433) (lf 963886881576763476) (lf 15637815433) (lf 15637815433)) (node (lf 581699) (lf 963886874261880862) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1044931878828441648) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 3383707) (lf 1071971067906097184) (lf 10134659219)) (node (lf 131403519221927) (lf 783705508321542160) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082885) (lf 8265006135112823734324) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307833036972) (lf 7674521149379438624776) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 1597575) (lf 16510730462) (lf 7305586271203111387150) (lf 1597575)) (node (lf 12416393367) (lf 107214061027358) (lf 8560226100085774745656) (lf 12416393367)) (node (lf 65424633258007) (lf 7822284261949826400280) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295802005) (lf 1062934733338279944) (lf 14295802005) (lf 14295802005))) (node (node (lf 9731907717) (lf 3178789) (lf 7674638249566820237332) (lf 9731907717)) (node (lf 1466531) (lf 963877534721294388) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 954848891231698972) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 1107970730551590934) (lf 8389369885) (lf 8389369885))) (node (node (lf 783705509597364358) (lf 3391829) (lf 9003056025554968707094) (lf 783705509597364358)) (node (lf 11745452171) (lf 6641512492847125954576) (lf 11745452171) (lf 11745452171)) (node (lf 1026932878448541828) (lf 810742499248603180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 1044942876092203076) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801187861) (lf 819734301515366416) (lf 7674728330355460833316) (lf 46732801187861)) (node (lf 35737416622097) (lf 7527136352371890192400) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 7822284278442500816950) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893033) (lf 7305703361494888349704) (lf 893033) (lf 893033)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7305649321597894688782) (lf 4630683653)) (node (lf 85835946946058649289785356) (lf 117660831105054) (lf 9076734940747651481668) (lf 85835946946058649289785356)) (node (lf 9076626847213796245654) (lf 819740897712521244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650899) (lf 936833944040112140) (lf 16577650899) (lf 16577650899))) (node (node (lf 15944059559947) (lf 3522861) (lf 8707800032884510294036) (lf 15944059559947)) (node (lf 30239724199943) (lf 918839882200670272) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559197) (lf 918829986595848222) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 130852286480416) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398543) (lf 3375457) (lf 1071947978161569824) (lf 44533509398543)) (node (lf 90673421238059478307602444) (lf 7526974222785304559632) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 7822338316140471222316) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1098992666072973339) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 878287699444989976) (lf 9076861023945032040484) (lf 117110136348821)) (node (lf 106114751766673) (lf 6346382606463792283672) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920488879407054862) (lf 954868679756546112) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880275) (lf 8707754990291166740488) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 8707800029585975410702) (lf 2617319431)) (node (lf 86441664369572614550798358) (lf 918841537910636588) (lf 8781713137456840015942) (lf 86441664369572614550798358)) (node (lf 12416639157) (lf 774704906136551452) (lf 12416639157) (lf 12416639157)) (node (lf 1843413) (lf 891797947900542990) (lf 1843413) (lf 1843413))) (node (node (lf 86321394720907) (lf 3359035) (lf 7231862349700968775702) (lf 86321394720907)) (node (lf 11208532105) (lf 112163272884296) (lf 11208532105) (lf 11208532105)) (node (lf 1564847) (lf 1008906378532012062) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1071946881670430756) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015053) (lf 3277173) (lf 1062950674377408544) (lf 97316511015053)) (node (lf 8707709974640019669132) (lf 6641602564839673528336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 864786790799114286) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 639585916024897544) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517438318590189256710) (lf 918841536568459288) (lf 7674674293757002055728) (lf 84023517438318590189256710)) (node (lf 31339638579221) (lf 83567715794968) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448785) (lf 116556554731592) (lf 5436448785) (lf 5436448785)) (node (lf 65428660084791) (lf 8707529812508821061644) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 286727) (lf 16443580601) (lf 8707800028486463782924) (lf 286727)) (node (lf 31337759301641) (lf 954870333855924252) (lf 9076843016143592292400) (lf 31337759301641)) (node (lf 9002839869819446395028) (lf 6715425574329711493144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158293) (lf 698136016694919176) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 13745036271623) (lf 3440925) (lf 882786895388737556) (lf 13745036271623)) (node (lf 53328528744465) (lf 95668451377198) (lf 53328528744465) (lf 53328528744465)) (node (lf 516139) (lf 7822284264148849655836) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 792718756635082774) (lf 1663131) (lf 1663131))) (node (node (lf 7527046286980976582788) (lf 3342663) (lf 8707745990788493377558) (lf 7527046286980976582788)) (node (lf 1044931881714614408) (lf 116561319788628) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630403) (lf 117656066375710) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1107982275759226928) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161207443) (lf 734172510832263184) (lf 1108013059601661984) (lf 14161207443)) (node (lf 131403384938639) (lf 7822230214356251344912) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 963869282075738164) (lf 112713566560397) (lf 112713566560397)) (node (lf 909359) (lf 792708304429383688) (lf 909359) (lf 909359)))) (node (node (node (lf 1335443) (lf 135255903944894) (lf 792711602964267022) (lf 1335443)) (node (lf 12416393353) (lf 100060054863902) (lf 8707908139066776682552) (lf 12416393353)) (node (lf 93696104730989123407855638) (lf 954846689523990552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 1107970729612066824) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1138699) (lf 3309861) (lf 7305739396888977145876) (lf 1138699)) (node (lf 10773348927598900822020) (lf 864791188510081078) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575925) (lf 783720896249823262) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 96767425511456) (lf 14832803997) (lf 14832803997))) (node (node (lf 95667176464518) (lf 3359063) (lf 747687700647411744) (lf 95667176464518)) (node (lf 24741897609229) (lf 7526956208386795044880) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839069255) (lf 8264961094718503436332) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371454885892) (lf 89619861930000) (lf 8560181053094384680996) (lf 83418980840616371454885892)) (node (lf 4362477613) (lf 864770301614358544) (lf 4362477613) (lf 4362477613)) (node (lf 5436432455) (lf 963870381587365942) (lf 5436432455) (lf 5436432455)) (node (lf 892977) (lf 8781442887394336833544) (lf 892977) (lf 892977)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 9002749776382260445198) (lf 11074084997)) (node (lf 85837127663780156267462668) (lf 10939760670) (lf 9076843027138708570180) (lf 85837127663780156267462668)) (node (lf 35737953558581) (lf 954848888546902044) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650887) (lf 1098955282677194764) (lf 16577650887) (lf 16577650887))) (node (node (lf 42333143932939) (lf 3506479) (lf 9076861015148939018260) (lf 42333143932939)) (node (lf 10847144912192639614982) (lf 954870336271843392) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564735) (lf 95665833492510) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 135250333057056) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 26940249612301) (lf 3195235) (lf 882802288551657504) (lf 26940249612301)) (node (lf 130303739125925) (lf 702640715028725776) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 7896161321232462676012) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1071984265065775208) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 774708756306296856) (lf 7231952430489609371686) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 7084252369413516525592) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 7896125303430559924288) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 8707908115977032499214) (lf 4764852231)) (node (lf 18144022470673) (lf 1008900880973979692) (lf 9003056057440805912656) (lf 18144022470673)) (node (lf 12416639129) (lf 7895990175650529263644) (lf 12416639129) (lf 12416639129)) (node (lf 123159665344664) (lf 1071941932995690510) (lf 123159665344664) (lf 123159665344664))) (node (node (lf 112710479093899) (lf 3522875) (lf 8707610882799672016918) (lf 112710479093899)) (node (lf 15637815463) (lf 117660831105096) (lf 15637815463) (lf 15637815463)) (node (lf 35737953509409) (lf 954868679756480542) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 891803996086911014) (lf 1925351) (lf 1925351))) (node (node (lf 114910844559503) (lf 3309943) (lf 891820483057057824) (lf 114910844559503)) (node (lf 34637904994343) (lf 7527046280379342618640) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 864786794288775214) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 666607513789169672) (lf 1941613) (lf 1941613))) (node (node (lf 100615582834835) (lf 1008889885857701912) (lf 7674728336952530599984) (lf 100615582834835)) (node (lf 33538930286613) (lf 1008889885857398808) (lf 33538930286613) (lf 33538930286613)) (node (lf 15034097868) (lf 7896161338824648720460) (lf 15034097868) (lf 15034097868)) (node (lf 1684411688424226870) (lf 828739301008474124) (lf 1684411688424226870) (lf 1684411688424226870))))) (node (node (node (node (lf 1106053) (lf 1024123) (lf 8781713105571002810380) (lf 1106053)) (node (lf 31338296188937) (lf 1008892084880957468) (lf 7674728341350577111096) (lf 31338296188937)) (node (lf 31339772796967) (lf 810731504132325400) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 738675560167014408) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 1062930883167911956) (lf 79791760533807327459983364)) (node (lf 87046200935750735069642768) (lf 864790095440904244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1564861) (lf 918820090991411228) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 828744803063103510) (lf 6510321741) (lf 6510321741))) (node (node (lf 3154255887) (lf 3457357) (lf 8707754997987748134934) (lf 3154255887)) (node (lf 1400875) (lf 117660831416406) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 783720897994670124) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 936849887965347896) (lf 7852564517) (lf 7852564517))) (node (node (lf 29138736029715) (lf 107212047630352) (lf 1108019656671526944) (lf 29138736029715)) (node (lf 8781442908838841073806) (lf 7084369458605781860368) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 8265060178308352278580) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 936823494652723208) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 872488965) (lf 794689) (lf 1062927584633028622) (lf 872488965)) (node (lf 253979) (lf 107215269134366) (lf 8707755023276515573828) (lf 253979)) (node (lf 101717107859607) (lf 7896125281440327368728) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 85221546655756) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 80396297311661228071944203) (lf 3227943) (lf 7674728321559367811092) (lf 80396297311661228071944203)) (node (lf 15369347237) (lf 954863182198366262) (lf 15369347237) (lf 15369347237)) (node (lf 4094074925) (lf 918828887084204062) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 107762541953056) (lf 794719) (lf 794719))) (node (node (lf 18143082831885) (lf 3539287) (lf 936838887815544864) (lf 18143082831885)) (node (lf 59926672416805) (lf 684626316519211024) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821732469624815622) (lf 7896071249239915102252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1062958374113345606) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235091) (lf 963877532305375248) (lf 8560226089090658467876) (lf 117108257235091)) (node (lf 11879702701) (lf 79173159288848) (lf 11879702701) (lf 11879702701)) (node (lf 7449747471) (lf 8265060179407863906358) (lf 7449747471) (lf 7449747471)) (node (lf 7047094321) (lf 8560117987306438590472) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 13221601413) (lf 3260681) (lf 8707655914397899292686) (lf 13221601413)) (node (lf 990895282651873428) (lf 878297596391964716) (lf 8560226107782356140102) (lf 990895282651873428)) (node (lf 11511056563710617616408) (lf 6641602571436743295004) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116066455) (lf 85221680873486) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 42333143965709) (lf 3309873) (lf 882787994900365334) (lf 42333143965709)) (node (lf 12282290311) (lf 1008911876090232867) (lf 12282290311) (lf 12282290311)) (node (lf 4228309039) (lf 963869282075574302) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 828752501791981604) (lf 843877) (lf 843877))) (node (node (lf 44532435656713) (lf 3260777) (lf 1062946276330831904) (lf 44532435656713)) (node (lf 103915460010125) (lf 864770297587548176) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532526851584983048) (lf 1008900882853265452) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 1099008061853302892) (lf 1908841) (lf 1908841))) (node (node (lf 30238650343447) (lf 810737553325326360) (lf 9076689888258703278118) (lf 30238650343447)) (node (lf 12148170899) (lf 7895909108658213191704) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 8265096213702441074752) (lf 663625) (lf 663625)) (node (lf 13724904574675183108148) (lf 9076842994153359736840) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9003074035555431710734) (lf 9597689991)) (node (lf 35736342749209) (lf 810743601377476654) (lf 9076897076931306881104) (lf 35736342749209)) (node (lf 106115288703129) (lf 810733699665920028) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 85222083526676) (lf 1007711) (lf 1007711))) (node (node (lf 95118293082253) (lf 3440961) (lf 7674638250666331865110) (lf 95118293082253)) (node (lf 12416589989) (lf 954875276826345539) (lf 12416589989) (lf 12416589989)) (node (lf 96716463925156082222497824) (lf 112155286896670) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559497) (lf 3219847) (lf 1107993268392067104) (lf 114910844559497)) (node (lf 25841409253391) (lf 774698309066784784) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 8265060175009817395246) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 7674512142180183867400) (lf 8389500973) (lf 8389500973))) (node (node (lf 819738705199775878) (lf 107212852936732) (lf 9076680886557006659632) (lf 819738705199775878)) (node (lf 64324987297813) (lf 6715389545532692463640) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734800) (lf 963886876812034132) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023639) (lf 1098955282677235724) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1597573) (lf 8389566557) (lf 675618011578810382) (lf 1597573)) (node (lf 84122774184073) (lf 107212853706780) (lf 7674737348549831868472) (lf 84122774184073)) (node (lf 31339772698647) (lf 8264961083723387158552) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 882790748243132424) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 9740205143287027277828) (lf 3490079) (lf 7305649324896429572116) (lf 9740205143287027277828)) (node (lf 352291) (lf 918833285130903604) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 85770229055516) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1044920335768289302) (lf 8389369941) (lf 8389369941))) (node (node (lf 3154370575) (lf 3408207) (lf 8781587010278994346006) (lf 3154370575)) (node (lf 7181000715) (lf 5756068777307456864272) (lf 7181000715) (lf 7181000715)) (node (lf 97926681115943859833552900) (lf 7084360466799689891884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 891820483057057819) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004497941) (lf 783715955024183312) (lf 7674638258362913259556) (lf 29139004497941)) (node (lf 1450033) (lf 7896026197850478526480) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 963869284625989684) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 1107960283042938888) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 6125057700878335901710) (lf 1409392645)) (node (lf 1286173) (lf 112163272884254) (lf 8560226106682844512324) (lf 1286173)) (node (lf 135801968320663) (lf 963853891463200792) (lf 135801968320663) (lf 135801968320663)) (node (lf 12617996332616565440534) (lf 792718755963994124) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 13624270987) (lf 3375405) (lf 8560181044298291658772) (lf 13624270987)) (node (lf 99517413499013) (lf 100063880175670) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 94566321848350) (lf 8389107757) (lf 8389107757)) (node (lf 778271) (lf 114359611818016) (lf 778271) (lf 778271))) (node (node (lf 26939175854089) (lf 3473755) (lf 792724797103849504) (lf 26939175854089)) (node (lf 90671650296583557193433100) (lf 6641530507245635469328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 954857684640268332) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1107994370387132486) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525703317) (lf 89619862355984) (lf 9076734923155465437220) (lf 117108525703317)) (node (lf 11879702673) (lf 8265105194513416765456) (lf 11879702673) (lf 11879702673)) (node (lf 6375923727) (lf 8265105215404137693238) (lf 6375923727) (lf 6375923727)) (node (lf 111830139851395719213236274) (lf 8707745983091911983112) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7231862348606289805445) (lf 3490059) (lf 7674737325460087685134) (lf 7231862348606289805445)) (node (lf 34636831121431) (lf 878307491996762156) (lf 8707908146763358076998) (lf 34636831121431)) (node (lf 1405158271937314840) (lf 7527046286976412385308) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14430150809) (lf 747682759824424974) (lf 14430150809) (lf 14430150809))) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 1062931982679539734) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 105564056027200) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 100060390408222) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 936838892849070116) (lf 942183) (lf 942183))) (node (node (lf 82209907429036952849072140) (lf 3457393) (lf 882806686598234144) (lf 82209907429036952849072140)) (node (lf 6936768500368374268044) (lf 963849490866094096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996939) (lf 819750794525327406) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 1099009161364930670) (lf 1925227) (lf 1925227))) (node (node (lf 47830836371475) (lf 878307490654584856) (lf 9076843010646034153510) (lf 47830836371475)) (node (lf 16308920467) (lf 783709901133430808) (lf 16308920467) (lf 16308920467)) (node (lf 663569) (lf 1008911877969543232) (lf 663569) (lf 663569)) (node (lf 16443547829) (lf 6051171644292049518604) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10134610055) (lf 3277079) (lf 7231799298206673846292) (lf 10134610055)) (node (lf 53330676293663) (lf 95662343831587) (lf 9076870070726705397868) (lf 53330676293663)) (node (lf 12416622745) (lf 8264952078723155656732) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 891797948303196180) (lf 1810643) (lf 1810643))) (node (node (lf 112710479093893) (lf 3195205) (lf 7231952421693516349462) (lf 112710479093893)) (node (lf 15637880997) (lf 112161125793868) (lf 15637880997) (lf 15637880997)) (node (lf 106115624304816) (lf 8322088990) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 882802294390292528) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256136) (lf 3441021) (lf 1071965570347876384) (lf 936845489248256136)) (node (lf 91277957880799342247591950) (lf 7527055287578597376016) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 819754096549871668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 6493929528659879837704) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870386017198214) (lf 878297595318222876) (lf 8781541988576371720240) (lf 963870386017198214)) (node (lf 103916265447573) (lf 7895981166252251250712) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 90170356359204) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 155653) (lf 16577798329) (lf 8707745985290935238668) (lf 155653)) (node (lf 31337759301653) (lf 107212853280796) (lf 9076734929752535203888) (lf 31337759301653)) (node (lf 6936804533563976614036) (lf 7895990173451506008088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 130852286586990) (lf 1744981) (lf 1744981))) (node (node (lf 13356032135) (lf 3522841) (lf 747678904554356756) (lf 13356032135)) (node (lf 53328528777233) (lf 963877534318641198) (lf 53328528777233) (lf 53328528777233)) (node (lf 516157) (lf 819740902410338332) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 85222217744406) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 7305793441184017317910) (lf 7527046280383705464964)) (node (lf 15637880969) (lf 1008922871206674499) (lf 15637880969) (lf 15637880969)) (node (lf 614467) (lf 1008922871206674462) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1062946279485440048) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013707411) (lf 734170311808974864) (lf 1107999865461932064) (lf 12013707411)) (node (lf 105015240155279) (lf 6715425569931664982032) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323595) (lf 864790092823658548) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 8559964864919107715080) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1204363) (lf 16510730430) (lf 7674521152677973508110) (lf 1204363)) (node (lf 101715094446217) (lf 98966985670686) (lf 8707800052675719594040) (lf 101715094446217)) (node (lf 34638307581975) (lf 7896071238244798824472) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416725) (lf 1071941932593037320) (lf 16443416725) (lf 16443416725))) (node (node (lf 10268778629) (lf 3195173) (lf 8560081965106489327636) (lf 10268778629)) (node (lf 1351717) (lf 1008905279020490804) (lf 1351717) (lf 1351717)) (node (lf 1400987) (lf 8265105201110486532124) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 90170355646496) (lf 15101305045) (lf 15101305045))) (node (node (lf 79174434898054) (lf 3424597) (lf 9076843001849941131286) (lf 79174434898054)) (node (lf 15772016811) (lf 6715299469142098378768) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276495052932) (lf 7084369473998944649260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 83417800140907063963435012) (lf 864780748316999696) (lf 8560172045895129923620) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 7822284257551779889168) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 7896071254737473241142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 7674638242969750470664) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 7674584203072756809742) (lf 4630814725)) (node (lf 85837127537679366701088780) (lf 123156241842206) (lf 8707908145663846449220) (lf 85837127537679366701088780)) (node (lf 9076653869361651826838) (lf 864776894657314844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 1044920335097200652) (lf 14430134423) (lf 14430134423))) (node (node (lf 24740152582155) (lf 3359023) (lf 9076734914359372414996) (lf 24740152582155)) (node (lf 56628540203047) (lf 918841539252813888) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058221) (lf 954858784151683102) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 134148203479067) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 18143082815497) (lf 3408225) (lf 1098969576328445984) (lf 18143082815497)) (node (lf 97318390292645) (lf 7822122127965194256400) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 7896125292435443646508) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1098992668690514000) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 89620398456856) (lf 7674638259462424887334) (lf 6641530511650192507012)) (node (lf 12953460881) (lf 6420169582758764707864) (lf 12953460881) (lf 12953460881)) (node (lf 12322920488879407022094) (lf 963875879145504832) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764803079) (lf 3260685) (lf 8781587005880947834894) (lf 4764803079)) (node (lf 86441664369572614550798350) (lf 963864889196724268) (lf 9076861042636729712710) (lf 86441664369572614550798350)) (node (lf 12953526455) (lf 6641611578635998052380) (lf 12953526455) (lf 12953526455)) (node (lf 15101239449) (lf 936833944174329870) (lf 15101239449) (lf 15101239449))) (node (node (lf 95117487743115) (lf 3391803) (lf 7305649325995941199894) (lf 95117487743115)) (node (lf 15637733541) (lf 116559171977288) (lf 15637733541) (lf 15637733541)) (node (lf 1581121) (lf 100063880069150) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 792724804284579878) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059469) (lf 3162487) (lf 1071957873766367264) (lf 114908697059469)) (node (lf 8707709976289488437388) (lf 6715389541134645952528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 7527136368864564609070) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 6051171642093026263048) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546408279848181778) (lf 954852741401444376) (lf 8707691961886615994416) (lf 84023517546408279848181778)) (node (lf 29140480991253) (lf 918817891967811608) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 1008923970718318664) (lf 5436416017) (lf 5436416017)) (node (lf 1684411689229664310) (lf 8707538819708075819020) (lf 1684411689229664310) (lf 1684411689229664310))))) (node (node (node (node (lf 548871) (lf 2007225) (lf 9076734909961325903884) (lf 548871)) (node (lf 18143619751945) (lf 963856087936163868) (lf 8781713125362212110384) (lf 18143619751945)) (node (lf 9002857884217955877012) (lf 7084360455804573614104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 698139315229851656) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 40133315338247) (lf 3473693) (lf 891794094777696276) (lf 40133315338247)) (node (lf 53330676293657) (lf 95665833664558) (lf 53330676293657) (lf 53330676293657)) (node (lf 1007679) (lf 7896071240443822080028) (lf 1007679) (lf 1007679)) (node (lf 999920077649821850) (lf 792716006044074006) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1171471) (lf 3457353) (lf 9076680872263355498518) (lf 1171471)) (node (lf 1044936279761125512) (lf 1008923970718318659) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663171) (lf 123153624596510) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 882806686598234139) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161436819) (lf 878287698908119056) (lf 1099008059235991584) (lf 14161436819)) (node (lf 131404458745999) (lf 7896017190651223769104) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871693) (lf 1008905279020531764) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 828737101985218568) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597587) (lf 1024097) (lf 828740400520101902) (lf 1597587)) (node (lf 828746454143238280) (lf 107214597963806) (lf 9076843020541638803512) (lf 828746454143238280)) (node (lf 93696104730988573316399126) (lf 963853888912949272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 698136016963354636) (lf 1761367) (lf 1761367))) (node (node (lf 1006739467) (lf 3326245) (lf 7674674278363839266836) (lf 1006739467)) (node (lf 88255274414894044026257412) (lf 878307492667850806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 810742494416699422) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 96765278027808) (lf 14832738461) (lf 14832738461))) (node (node (lf 95667109314694) (lf 3408215) (lf 792723697592205344) (lf 95667109314694)) (node (lf 59926403964965) (lf 7822104113566684741648) (lf 59926403964965) (lf 59926403964965)) (node (lf 4899528711) (lf 819749698503360556) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 1107993270875504708) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840616371656237060) (lf 79169669586960) (lf 8707755005684329529380) (lf 83418980840616371656237060)) (node (lf 3288702993) (lf 918813493921644560) (lf 3288702993) (lf 3288702993)) (node (lf 6376005703) (lf 1008906378532159542) (lf 6376005703) (lf 6376005703)) (node (lf 7315529777) (lf 7231952413996934955016) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 7674593210272011567118) (lf 13221568645)) (node (lf 103914386137229) (lf 8322048030) (lf 8781713136357328388164) (lf 103914386137229)) (node (lf 31339772813337) (lf 963856087935860764) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430036119) (lf 1107970729880502284) (lf 14430036119) (lf 14430036119))) (node (node (lf 15944059559941) (lf 3522863) (lf 747680004065984534) (lf 15944059559941)) (node (lf 12282355879) (lf 963875884313002048) (lf 12282355879) (lf 12282355879)) (node (lf 4362592311) (lf 864790088797028382) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 135248185573408) (lf 15101321425) (lf 15101321425))) (node (node (lf 44532435656717) (lf 3309923) (lf 891809487940616224) (lf 44532435656717)) (node (lf 97318390243469) (lf 774698303697960976) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 954857687324721196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1099005862830047336) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 878296495538143256) (lf 7305739406784581795878) (lf 7822230220957683957892)) (node (lf 3691405331) (lf 702645109585575960) (lf 3691405331) (lf 3691405331)) (node (lf 663629) (lf 8265060184905422045248) (lf 663629) (lf 663629)) (node (lf 68727329415221) (lf 9076734907762302648328) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 2617434119) (lf 3375377) (lf 8781695092272004923406) (lf 2617434119)) (node (lf 35736342749213) (lf 94568939749420) (lf 9076843033735778336848) (lf 35736342749213)) (node (lf 1515703) (lf 8264925057125391384604) (lf 1515703) (lf 1515703)) (node (lf 761939) (lf 1098963530759962638) (lf 761939) (lf 761939))) (node (node (lf 86321394720901) (lf 3350935) (lf 6789194535126662774806) (lf 86321394720901)) (node (lf 12416508041) (lf 10939760712) (lf 12416508041) (lf 12416508041)) (node (lf 4362543153) (lf 963875879145439262) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 936839992360697894) (lf 1990887) (lf 1990887))) (node (node (lf 97316510998665) (lf 3342711) (lf 936856480001851424) (lf 97316510998665)) (node (lf 26941189316623) (lf 7822194185559232315408) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710733) (lf 963865983540854830) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564993069) (lf 6789068426640514777096) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 100615582834823) (lf 89620399226904) (lf 8560172052492199690288) (lf 100615582834823)) (node (lf 31339638464533) (lf 83571205455896) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027423888) (lf 954875279510765644) (lf 14027423888) (lf 14027423888)) (node (lf 2023667) (lf 891789696731185164) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1138821) (lf 1007731) (lf 9076861010750892507148) (lf 1138821)) (node (lf 10330428900450345598996) (lf 1008913529384468508) (lf 8560172056890246201400) (lf 10330428900450345598996)) (node (lf 65424767508531) (lf 7084369463003828371480) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544308438262509879316) (lf 747682759421771784) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 9740205138888510980100) (lf 3408159) (lf 1071938082556870676) (lf 9740205138888510980100)) (node (lf 87046201075363972919787536) (lf 864790088998453300) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1548467) (lf 954848888547246108) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 882790749182656534) (lf 8389402717) (lf 8389402717))) (node (node (lf 25840603750411) (lf 3490125) (lf 9076689879462610255894) (lf 25840603750411)) (node (lf 3154485291) (lf 123156242071648) (lf 3154485291) (lf 3154485291)) (node (lf 97926090784102505085681668) (lf 7895990184446622285868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 1044936279022436408) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465171) (lf 774708755769425936) (lf 7305658340891777351716) (lf 29139004465171)) (node (lf 8781505959783715651726) (lf 819734301850910736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 918833288352202804) (lf 130306960662733) (lf 130306960662733)) (node (lf 909421) (lf 1044909887320227848) (lf 909421) (lf 909421)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 1071934784021987342) (lf 1409359877)) (node (lf 1286299) (lf 4832387102) (lf 8781541999571487998020) (lf 1286299)) (node (lf 135802102669463) (lf 918817895189413912) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 76974068596748) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 9597722763) (lf 3260711) (lf 8560172037099036901396) (lf 9597722763)) (node (lf 12148056197) (lf 954870335600754742) (lf 12148056197) (lf 12148056197)) (node (lf 4094074909) (lf 954857684640038942) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 107760394469408) (lf 6510338079) (lf 6510338079))) (node (node (lf 26939175854093) (lf 3359067) (lf 1062939679260966944) (lf 26939175854093)) (node (lf 59926672416781) (lf 702640708720492560) (lf 59926672416781) (lf 59926672416781)) (node (lf 126458200121538) (lf 8265006130714777223212) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927751) (lf 1071965573368102982) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339626131) (lf 1008895936393117712) (lf 8707800041680603316260) (lf 99516339626131)) (node (lf 106114751783085) (lf 918813497142902800) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449698375) (lf 918834387863830582) (lf 7449698375) (lf 7449698375)) (node (lf 663601) (lf 8707691939896383438856) (lf 663601) (lf 663601)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 7674674275065304383502) (lf 11074183301)) (node (lf 990895282651873420) (lf 810742501865848876) (lf 8707800060372300988486) (lf 990895282651873420)) (node (lf 1405158271937331252) (lf 6715389547731715719196) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798001593970114710) (lf 738668406630473742) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217707533) (lf 3424565) (lf 891795194289324054) (lf 42334217707533)) (node (lf 15503646887) (lf 1008911880586788928) (lf 15503646887) (lf 15503646887)) (node (lf 4228309023) (lf 1008905279020367902) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 882795697320525860) (lf 942181) (lf 942181))) (node (node (lf 44533509398537) (lf 3309929) (lf 1071953475719790624) (lf 44533509398537)) (node (lf 130304812884133) (lf 79169669283856) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101532530700077006856) (lf 8264952088618760306734) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1621353597059760200) (lf 1108015258624950299) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47830836387863) (lf 819744752580083736) (lf 8707800042780114944038) (lf 47830836387863)) (node (lf 16308936883) (lf 8264843990133075312664) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 954868682440998976) (lf 5436416017) (lf 5436416017)) (node (lf 16443662549) (lf 8781713103371979554824) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134560903) (lf 3195157) (lf 9076861011850404134926) (lf 10134560903)) (node (lf 53328528793625) (lf 878301994572759086) (lf 8781713156148537688168) (lf 53328528793625)) (node (lf 12953526453) (lf 7527082315773431414812) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 738675560972320788) (lf 680011) (lf 680011))) (node (node (lf 112710479126669) (lf 3473729) (lf 8560081966206000955414) (lf 112710479126669)) (node (lf 11879620745) (lf 954875284275494988) (lf 11879620745) (lf 11879620745)) (node (lf 869299194305118384) (lf 116553870278686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 1107976778201088038) (lf 1925315) (lf 1925315))) (node (node (lf 792713258540826760) (lf 3375485) (lf 936857579513495584) (lf 792713258540826760)) (node (lf 34637770711055) (lf 6715398548333900709904) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 8265105211006091182126) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 8559955857719852957704) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 774708756574732316) (lf 7674737344151785357360) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 7084324427007554584600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1008922873085821012) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 1107962482066194444) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 6051207674188580175886) (lf 1138823)) (node (lf 101715094462613) (lf 94568939094046) (lf 8560181064089500958776) (lf 101715094462613)) (node (lf 65424767508519) (lf 819738703387082776) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804037) (lf 891797947497889800) (lf 14832804037) (lf 14832804037))) (node (node (lf 9731907719) (lf 3522847) (lf 7674584206371291693076) (lf 9731907719)) (node (lf 1351843) (lf 954862087988478004) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 7822338307344378200092) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 1062934734277804054) (lf 6241820701) (lf 6241820701))) (node (node (lf 81604190059559036492267526) (lf 3457359) (lf 9076734915458884042774) (lf 81604190059559036492267526)) (node (lf 11745468587) (lf 684626310210977808) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 7527082324569524437036) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 891820488761327684) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190542357) (lf 783705504496336912) (lf 7305739405685070168100) (lf 46731190542357)) (node (lf 35737416622125) (lf 8264961079325340647440) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 1008905280899776564) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449944113) (lf 6493992579054663139336) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 6493992582353198022670) (lf 2483134469)) (node (lf 18143888187405) (lf 116553870237726) (lf 8707800059272789360708) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 1008889887736987672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 828747552983023628) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 13624500363) (lf 3391789) (lf 8707754996888236507156) (lf 13624500363)) (node (lf 125906229502117) (lf 107214598537270) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107741) (lf 810743593928343582) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 127553751547936) (lf 15101321431) (lf 15101321431))) (node (node (lf 44531361898505) (lf 3490139) (lf 828753594659684384) (lf 44531361898505)) (node (lf 90673421238059478307651620) (lf 6715317483540607893520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 963864884029227052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 1044949473161969744) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 79173159247888) (lf 8707908128071660404772) (lf 117108257235077)) (node (lf 106114751783057) (lf 963849493416689680) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449665551) (lf 963870384137617462) (lf 7449665551) (lf 7449665551)) (node (lf 16577896691) (lf 9076680864566774104072) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1105927) (lf 3522827) (lf 8707754993589701623822) (lf 1105927)) (node (lf 34636831121423) (lf 94568939323436) (lf 8781695123058330501190) (lf 34636831121423)) (node (lf 106115288719541) (lf 7822194192156302082076) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843415) (lf 792718756098211854) (lf 1843415) (lf 1843415))) (node (node (lf 81000833945388945089052676) (lf 3178809) (lf 1071939182068498454) (lf 81000833945388945089052676)) (node (lf 8486322024707295297670) (lf 105561438314560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581247) (lf 918834384642424862) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 936838890701586468) (lf 843843) (lf 843843))) (node (node (lf 82209907429036952849072136) (lf 3482023) (lf 891813885987192864) (lf 82209907429036952849072136)) (node (lf 8707709976289488486564) (lf 1008885487810887696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 614411) (lf 7896026214343152943150) (lf 614411) (lf 614411)) (node (lf 7449976939) (lf 1108016360619688046) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832446984211) (lf 89620398800920) (lf 8781713119864653971494) (lf 47832446984211)) (node (lf 8929043885775664726162) (lf 810731499300306968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 1008918473160097864) (lf 5436448841) (lf 5436448841)) (node (lf 16443416757) (lf 6493893502061884063756) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208351879) (lf 3326231) (lf 7305586274501646270484) (lf 11208351879)) (node (lf 18143888220177) (lf 95668450951214) (lf 9076897092324469669996) (lf 18143888220177)) (node (lf 12953526425) (lf 810733703155580956) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 936833944576983060) (lf 1810635) (lf 1810635))) (node (node (lf 112711552835717) (lf 3227973) (lf 7305739397988488773654) (lf 112711552835717)) (node (lf 15637717129) (lf 112158508154947) (lf 15637717129) (lf 15637717129)) (node (lf 106115624272048) (lf 963882476215304222) (lf 106115624272048) (lf 106115624272048)) (node (lf 1597603) (lf 891809493645049904) (lf 1597603) (lf 1597603))) (node (node (lf 936845489248239752) (lf 3473789) (lf 1107994367903711264) (lf 936845489248239752)) (node (lf 91277957943850287122169870) (lf 7822203192758487072784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 864790089333997620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833233612) (lf 6789077433839769534472) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 963870385950048390) (lf 878301993364799516) (lf 9076689893756261417008) (lf 963870385950048390)) (node (lf 101716973625493) (lf 774702707113295896) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 96767426125872) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 6789194529629104635916) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 90119) (lf 2023609) (lf 8707754992490189996044) (lf 90119)) (node (lf 18143619768329) (lf 918841536836894748) (lf 8707908134668730171440) (lf 18143619768329)) (node (lf 9002857885867424759972) (lf 8264925054926368129048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 135250333098102) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 7305658333200028598407) (lf 3375389) (lf 792714901499150356) (lf 7305658333200028598407)) (node (lf 53330676293661) (lf 1008901980485607470) (lf 53330676293661) (lf 53330676293661)) (node (lf 499763) (lf 864776895194464284) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 738675561106538518) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980976582794) (lf 3211591) (lf 7674728322658879438870) (lf 7527046286980976582794)) (node (lf 828759099600830600) (lf 116559172304980) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 680003) (lf 116556554731550) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1071953478740197424) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 684626312694005776) (lf 1062977062656868384) (lf 14161191059)) (node (lf 131403519221903) (lf 7084360451406527102992) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 918833285130944564) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307430383788) (lf 8707538817509052563464) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 1335435) (lf 16510599358) (lf 738668406630514702) (lf 1335435)) (node (lf 10268876937) (lf 98960543219742) (lf 8781587028970692018232) (lf 10268876937)) (node (lf 65424633159703) (lf 8265006119719660945432) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 1098953083653939208) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 10268844169) (lf 3227941) (lf 8707655917696434176020) (lf 10268844169)) (node (lf 10773132750418740527108) (lf 98966986260532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 855787295240175770) (lf 963856090486456348) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101305037) (lf 90168208162848) (lf 15101305037) (lf 15101305037))) (node (node (lf 783705509597364358) (lf 3473749) (lf 8781713111068560949270) (lf 783705509597364358)) (node (lf 1417261) (lf 7084234350616960499728) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 819749695013699628) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1071964473856475204) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980732527781374738436) (lf 864770297789153296) (lf 8707745998485074772004) (lf 83418980732527781374738436)) (node (lf 3288719377) (lf 7896071233846752313360) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315726385) (lf 8560081958509419560968) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 8560027918612425900046) (lf 9463472261)) (node (lf 85837127663781805736280084) (lf 123151745310750) (lf 8781695121958818873412) (lf 85837127663781805736280084)) (node (lf 9076653868811560468630) (lf 85766739050524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038151) (lf 1062934733606715404) (lf 14967038151) (lf 14967038151))) (node (node (lf 42332338626571) (lf 3408175) (lf 8707908119275567382548) (lf 42332338626571)) (node (lf 10846928735012479320070) (lf 954868685058244672) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12685058205) (lf 963865983540641822) (lf 12685058205) (lf 12685058205)) (node (lf 53332555735073) (lf 134150821412896) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 26939175837705) (lf 3514795) (lf 1107976775717404704) (lf 26939175837705)) (node (lf 97318390292621) (lf 7895909104260166680592) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1107999867945271376) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822122132367603810436) (lf 83567380250648) (lf 8560081975002093977638) (lf 7822122132367603810436)) (node (lf 864788446912544912) (lf 6641530511643681980440) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 1008911876090298432) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 9076689871766028861448) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1543626759) (lf 3293453) (lf 9002947934765865107470) (lf 1543626759)) (node (lf 86441664369572064459407374) (lf 1008900880973791267) (lf 9076897071433748742214) (lf 86441664369572064459407374)) (node (lf 106115288719513) (lf 7084333436405832597532) (lf 106115288719513) (lf 106115288719513)) (node (lf 1745049) (lf 1044920335231418382) (lf 1745049) (lf 1745049))) (node (node (lf 112709673787531) (lf 3473723) (lf 7674584207470803320854) (lf 112709673787531)) (node (lf 12416589991) (lf 116561319460936) (lf 12416589991) (lf 12416589991)) (node (lf 35738356228129) (lf 105557948629022) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876163) (lf 882796790993436699) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015049) (lf 3252619) (lf 1098979471933243424) (lf 97316511015049)) (node (lf 1433647) (lf 7084324422609508073488) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 7674485120582419595272) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517546404981246148614) (lf 954846689523949592) (lf 8781478938181588418608) (lf 84023517546404981246148614)) (node (lf 64324987412517) (lf 954846689523646488) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223377) (lf 117656066375752) (lf 6510223377) (lf 6510223377)) (node (lf 1684411689229533238) (lf 738667307118886924) (lf 1684411689229533238) (lf 1684411689229533238))))) (node (node (node (node (lf 548883) (lf 1908921) (lf 8707908114877520871436) (lf 548883)) (node (lf 31338296188949) (lf 963877533110681628) (lf 9076861030542101807152) (lf 31338296188949)) (node (lf 9002857885867424645268) (lf 810731500642664472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 698140414741495816) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 40133852274697) (lf 3490077) (lf 936830091722489876) (lf 40133852274697)) (node (lf 53330676293649) (lf 819754099167117364) (lf 53330676293649) (lf 53330676293649)) (node (lf 417835) (lf 8265006121918684200988) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 828744798566572054) (lf 1810525) (lf 1810525))) (node (node (lf 25840603766799) (lf 3375437) (lf 7674737329858134196246) (lf 25840603766799)) (node (lf 1044936280432230536) (lf 117658683932758) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1728707) (lf 6715398563727063498796) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 882806692436803640) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 89619861585936) (lf 1108015258624950304) (lf 1220629)) (node (lf 7010555477762724118670) (lf 8264952072126085890064) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510062301381) (lf 98964368588852) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 882780298318970888) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7158066364012550996100) (lf 1024065) (lf 891790796242812942) (lf 7158066364012550996100)) (node (lf 1269787) (lf 105564055535646) (lf 9076861034940148318264) (lf 1269787)) (node (lf 135802102669491) (lf 1008889885857742872) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 698139315498287116) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 2885787659) (lf 3162407) (lf 8707691946493453205524) (lf 2885787659)) (node (lf 12148121765) (lf 100066497462326) (lf 12148121765) (lf 12148121765)) (node (lf 4362575901) (lf 864785690750451742) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 101165472088096) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 3424599) (lf 828752495148040224) (lf 1187857)) (node (lf 33538393350181) (lf 7895891089861657165840) (lf 33538393350181) (lf 33538393350181)) (node (lf 6912925767) (lf 864785691287486508) (lf 6912925767) (lf 6912925767)) (node (lf 7986815079) (lf 936857584546742342) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321931657363) (lf 107212047974416) (lf 9002902910864219226148) (lf 86321931657363)) (node (lf 4362477585) (lf 954842291477479440) (lf 4362477585) (lf 4362477585)) (node (lf 7449747527) (lf 100063880216630) (lf 7449747527) (lf 7449747527)) (node (lf 860241) (lf 7305739390291907379208) (lf 860241) (lf 860241)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 7674638246268285353998) (lf 10000375941)) (node (lf 846763051944411276) (lf 13087244318) (lf 9003074065242245660740) (lf 846763051944411276)) (node (lf 35737953558553) (lf 1008892084880654364) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650839) (lf 698139315632504846) (lf 16577650839) (lf 16577650839))) (node (node (lf 24740152582149) (lf 3211569) (lf 792716001010778134) (lf 24740152582149)) (node (lf 11745419399) (lf 963875879145463872) (lf 11745419399) (lf 11745419399)) (node (lf 4362592303) (lf 98960878764062) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 747687708499165220) (lf 15101305041) (lf 15101305041))) (node (node (lf 44533509398541) (lf 3178857) (lf 936845484885409824) (lf 44533509398541)) (node (lf 103915728511117) (lf 783705503086919696) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 8265105209906579554348) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1108013062084804712) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309060) (lf 783709901133471768) (lf 8707745999584586399782) (lf 7822230220957885309060)) (node (lf 7717969971) (lf 7526974227183351070744) (lf 7717969971) (lf 7717969971)) (node (lf 5436448785) (lf 918839885421969472) (lf 5436448785) (lf 5436448785)) (node (lf 68727329300533) (lf 8707908112678497615880) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 9076842997451894620174) (lf 4764917767)) (node (lf 53328528793629) (lf 94566322036780) (lf 8781713142954398154832) (lf 53328528793629)) (node (lf 12416639129) (lf 783712105391308828) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 1107970730014720014) (lf 761931) (lf 761931))) (node (node (lf 95117487743109) (lf 3375425) (lf 7231916392896497319958) (lf 95117487743109)) (node (lf 15637880999) (lf 8322089027) (lf 15637880999) (lf 15637880999)) (node (lf 4362543137) (lf 1008911876090232862) (lf 4362543137) (lf 4362543137)) (node (lf 1892547) (lf 1044926383417786406) (lf 1892547) (lf 1892547))) (node (node (lf 114908697043081) (lf 3449251) (lf 1044942872669356064) (lf 114908697043081)) (node (lf 61026184060967) (lf 7895981161854204739600) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132727140421) (lf 1008901980485648430) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501029) (lf 7231790284410349322248) (lf 8389501029) (lf 8389501029))) (node (node (lf 118209782161559) (lf 83571205759000) (lf 8707746005082144538672) (lf 118209782161559)) (node (lf 64325255864357) (lf 6420241640352802766872) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734800) (lf 963882478765523020) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880247) (lf 936825693675978764) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1204357) (lf 1007723) (lf 666610812324053006) (lf 1204357)) (node (lf 10330428900450345598984) (lf 89620667662364) (lf 8707746009480191049784) (lf 10330428900450345598984)) (node (lf 34638441930791) (lf 819738699897421848) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916741) (lf 792718755695558664) (lf 14295916741) (lf 14295916741))) (node (node (lf 9740205143286557491204) (lf 3440927) (lf 1098959680723746836) (lf 9740205143286557491204)) (node (lf 303139) (lf 98966985834548) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 963856087936204828) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 891797948437413910) (lf 6510321693) (lf 6510321693))) (node (node (lf 2080497675) (lf 3539277) (lf 8560226081394077073430) (lf 2080497675)) (node (lf 3154468875) (lf 123153624596547) (lf 3154468875) (lf 3154468875)) (node (lf 97926681079912863791333380) (lf 8264925065921484406828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1062950677531951160) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190509587) (lf 774698305241579536) (lf 7674593222366639472676) (lf 46731190509587)) (node (lf 8781505959783715618958) (lf 7527091316375616405520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 7896161325630509187124) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976881) (lf 1062924286098145288) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1098956382188863502) (lf 2483101701)) (node (lf 1269907) (lf 13086818334) (lf 9002902928456405270596) (lf 1269907)) (node (lf 135801968418967) (lf 954846692208443416) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 738675560435449868) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13624254603) (lf 3309863) (lf 9076680871163843870740) (lf 13624254603)) (node (lf 15369412773) (lf 1008906378532118582) (lf 15369412773) (lf 15369412773)) (node (lf 8389107765) (lf 963864884028997662) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 108862053597216) (lf 778327) (lf 778327))) (node (node (lf 44531361898509) (lf 3391835) (lf 1098968476816801824) (lf 44531361898509)) (node (lf 33538124849165) (lf 6346382602065745772560) (lf 33538124849165) (lf 33538124849165)) (node (lf 117661100425350) (lf 864785694777147436) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449927719) (lf 1098987168514752539) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657349) (lf 1008885487811190800) (lf 8781587017975575740452) (lf 86321931657349)) (node (lf 97318524526737) (lf 7896161305839299887120) (lf 97318524526737) (lf 97318524526737)) (node (lf 5033746447) (lf 7896161326730020814902) (lf 5033746447) (lf 5033746447)) (node (lf 13577299093589848621104) (lf 7305793433487435923464) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 7674728318260832927758) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 864785697394393132) (lf 9002947965552190685254) (lf 8117414155484147122316)) (node (lf 1405154423445291032) (lf 7084324429206577840156) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101255893) (lf 738675560569667598) (lf 15101255893) (lf 15101255893))) (node (node (lf 42333143932933) (lf 3522869) (lf 936831191234117654) (lf 42333143932933)) (node (lf 15503515783) (lf 1008911876090257472) (lf 15503515783) (lf 15503515783)) (node (lf 4228243487) (lf 98964368424990) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 891802896575283236) (lf 827459) (lf 827459))) (node (node (lf 44533509529617) (lf 3342697) (lf 1098975073886666784) (lf 44533509529617)) (node (lf 130303739076749) (lf 918813493921300496) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 810743598760230958) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 1108015261108060268) (lf 1908967) (lf 1908967))) (node (node (lf 47832447000599) (lf 864780748853870616) (lf 9076734924254977064998) (lf 47832447000599)) (node (lf 12282388627) (lf 702645113075236888) (lf 12282388627) (lf 12282388627)) (node (lf 794705) (lf 8265105220901695832128) (lf 794705) (lf 794705)) (node (lf 16443662517) (lf 9076861008551869251592) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 675621310113693716) (lf 11208302727)) (node (lf 35736342749201) (lf 864786796906020910) (lf 9076861061328427384936) (lf 35736342749201)) (node (lf 12416622745) (lf 7822230220953321111580) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 792718756500865044) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112711552868493) (lf 3547567) (lf 8707655918795945803798) (lf 112711552868493)) (node (lf 15637815461) (lf 963882476215304259) (lf 15637815461) (lf 15637815461)) (node (lf 869299194305118384) (lf 117653516124190) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 828759098861748272) (lf 1925283) (lf 1925283))) (node (node (lf 936828446616682632) (lf 3391869) (lf 1044943972181000224) (lf 936828446616682632)) (node (lf 61026049777679) (lf 7084333429808762830864) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458639373) (lf 963865986091106350) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792233005) (lf 8707529810309797806088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386017198226) (lf 878296495806578716) (lf 8560181059691454447664) (lf 963870386017198226)) (node (lf 93091568025196665124454420) (lf 774702703623634968) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1008923972597448790) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7305649320498383061004) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204359) (lf 16577847519) (lf 6493929531958414721038) (lf 1204359)) (node (lf 10268893333) (lf 107213926793246) (lf 8707755016679445807160) (lf 10268893333)) (node (lf 65424767508503) (lf 864774696171208728) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832803989) (lf 936833943771676680) (lf 14832803989) (lf 14832803989))) (node (node (lf 10268778631) (lf 3244321) (lf 8560027921910960783380) (lf 10268778631)) (node (lf 1368227) (lf 954870335466537012) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 918820094212669468) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1071941933532561430) (lf 8389369933) (lf 8389369933))) (node (node (lf 96216999387275) (lf 3539279) (lf 8707908120375079010326) (lf 96216999387275)) (node (lf 11611234443) (lf 6346364587667236257808) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276964839618) (lf 7822230229749414133804) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443613413) (lf 936856485035114564) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 878297594512916496) (lf 7674674287159932289060) (lf 46732801155093)) (node (lf 26941189365777) (lf 819734305340571664) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 864791188845625398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909361) (lf 7674584199774221926408) (lf 909361) (lf 909361)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 6789140487533087719438) (lf 4630618117)) (node (lf 33537319477261) (lf 116561319460894) (lf 8781587035567761784900) (lf 33537319477261)) (node (lf 9076653869361651925158) (lf 774704900767727644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 882790748511567884) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 9076689878363098628116) (lf 7453250302387237781643)) (node (lf 8412526040113556504708) (lf 107215269199936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 864786790262095902) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 129752774836256) (lf 1843423) (lf 1843423))) (node (node (lf 26940249612303) (lf 3539291) (lf 882796790993436704) (lf 26940249612303)) (node (lf 90673421184014633310388236) (lf 7084252365015470014480) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 1008900880974020652) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1062963871671484496) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 107212048400400) (lf 9076843009546522525732) (lf 117110136316053)) (node (lf 12953460909) (lf 1008885489690476560) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879407054918) (lf 1008906380411404342) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662547) (lf 7674737322161552801800) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 9076689875064563744782) (lf 1006706695)) (node (lf 86440483642843358226989070) (lf 107213927022636) (lf 9003056051943247773766) (lf 86440483642843358226989070)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 15101255833) (lf 828747553117241358) (lf 15101255833) (lf 15101255833))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 1107967979624333334) (lf 81000834017446539126980612)) (node (lf 11879637157) (lf 107215269625920) (lf 11879637157) (lf 11879637157)) (node (lf 12819292335) (lf 954863182198259742) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 82209907429036952849055752) (lf 3506547) (lf 936849882931986464) (lf 82209907429036952849055752)) (node (lf 8707655931444491223180) (lf 79173158944784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 8264961095818015064110) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 630578716770140168) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 107212584845336) (lf 9076861025044543668262) (lf 47832447049751)) (node (lf 1482805) (lf 819738698689265688) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 112158508154952) (lf 6510223437) (lf 6510223437)) (node (lf 1103514964915290292) (lf 7674485122781442850828) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 7674521155976508391444) (lf 13355835527)) (node (lf 35736342732825) (lf 95662344003630) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581241) (lf 819740898920677404) (lf 1581241) (lf 1581241)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587))) (node (node (lf 112711552966797) (lf 3260741) (lf 7674674279463350894614) (lf 112711552966797)) (node (lf 12416589961) (lf 112163273277516) (lf 12416589961) (lf 12416589961)) (node (lf 106115490054320) (lf 1008918473160097822) (lf 106115490054320) (lf 106115490054320)) (node (lf 8929278100447367282850) (lf 936845489918836784) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1204243) (lf 3506557) (lf 1044949469739221024) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 7895990169053459496976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 7822284277342989189172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233580) (lf 7231799291609604079624) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1253401) (lf 864780749122306076) (lf 8560226095687728234544) (lf 1253401)) (node (lf 134702591025317) (lf 6715398552731947221016) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 107762542403652) (lf 14430134419) (lf 14430134419)) (node (lf 16577896681) (lf 7674638245168773726220) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 155655) (lf 2007273) (lf 9076689873965052117004) (lf 155655)) (node (lf 31338296188951) (lf 954848888547205148) (lf 8781695110963702595632) (lf 31338296188951)) (node (lf 9002857885867424759956) (lf 783709906368053272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 698134917183275016) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 1122313) (lf 3391773) (lf 828743699054985236) (lf 1122313)) (node (lf 35736342700049) (lf 1008913530592428078) (lf 35736342700049) (lf 35736342700049)) (node (lf 499755) (lf 7527136358968959959068) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 747682760361295894) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980775231620) (lf 3293511) (lf 8560172038198548529174) (lf 7527046286980775231620)) (node (lf 1044936280432230564) (lf 116556554731587) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1614019) (lf 1008923970718318622) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1098975076504469552) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 878285499884830736) (lf 1071984262045827104) (lf 12013723795)) (node (lf 131404458746023) (lf 7527082309176361648144) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 954862082686779444) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 738665108095631368) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597579) (lf 15973728446) (lf 747675606019473422) (lf 1597579)) (node (lf 12416393365) (lf 107214463729694) (lf 9076734934150581715000) (lf 12416393365)) (node (lf 93694038668630720082395158) (lf 864774699660869656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 1098963530357309448) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 684626317392527492) (lf 3260709) (lf 7231952420594004721684) (lf 684626317392527492)) (node (lf 10773348923200854310916) (lf 864791194952532022) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1548349) (lf 1008892086760243228) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 91269867290656) (lf 15101304989) (lf 15101304989))) (node (node (lf 95667176464522) (lf 3539285) (lf 9076861016248450646038) (lf 95667176464522)) (node (lf 26941055131685) (lf 684626313029550096) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1098986069003108379) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840614172431630340) (lf 878307490117713936) (lf 7674737337554715590692) (lf 83418980840614172431630340)) (node (lf 35737416605713) (lf 8265006115321614434320) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898083468) (lf 864791192335286326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893009) (lf 8707655911099364409352) (lf 893009) (lf 893009)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 8781388847497343172622) (lf 10000343173)) (node (lf 85837127663781805736280076) (lf 123158389325854) (lf 9003056050843736145988) (lf 85837127663781805736280076)) (node (lf 1515577) (lf 918820090991067164) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 1071941932861472780) (lf 14967038103) (lf 14967038103))) (node (node (lf 24740957888523) (lf 3457327) (lf 9076843000750429503508) (lf 24740957888523)) (node (lf 10847144907794593103878) (lf 954868679756505152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12684992669) (lf 1008901980485435422) (lf 12684992669) (lf 12684992669)) (node (lf 6510223393) (lf 135247849324571) (lf 6510223393) (lf 6510223393))) (node (node (lf 44531361882121) (lf 3162467) (lf 828759092217905184) (lf 44531361882121)) (node (lf 95119232770189) (lf 8264843985735028801552) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 918828890305691692) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1062977065811017832) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309074) (lf 107212584501272) (lf 8707655927592038826022) (lf 7822230220957885309074)) (node (lf 1466419) (lf 6715317487938654404632) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 105561438355520) (lf 5436448841) (lf 5436448841)) (node (lf 1108019665060905138) (lf 8560226073697495678984) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 2617368583) (lf 3162383) (lf 9076734911060837531662) (lf 2617368583)) (node (lf 18144022470681) (lf 1008900885470511148) (lf 8707908152260916215888) (lf 18144022470681)) (node (lf 12953526455) (lf 7822203199355556839452) (lf 12953526455) (lf 12953526455)) (node (lf 1843353) (lf 1062934733740933134) (lf 1843353) (lf 1843353))) (node (node (lf 95118293049483) (lf 3506491) (lf 8707601875600417259542) (lf 95118293049483)) (node (lf 11879637129) (lf 117653516124227) (lf 11879637129) (lf 11879637129)) (node (lf 35738221944865) (lf 918839882200645662) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876131) (lf 882796796832153638) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059465) (lf 3277175) (lf 1107986671322202144) (lf 114908697059465)) (node (lf 26941189349415) (lf 774698305577123856) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 8265006131814288850990) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 5534689829625983565832) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517546408279848181766) (lf 1008895936929988632) (lf 7305793455477668479024) (lf 84023517546408279848181766)) (node (lf 33538930286629) (lf 963853888912605208) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 123153624596552) (lf 123709085556881) (lf 123709085556881)) (node (lf 13798700558169410289718) (lf 792710503452639244) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 77978150488493595035746308) (lf 135256306679992) (lf 9076842996352382992396) (lf 77978150488493595035746308)) (node (lf 31337759285257) (lf 1008895937198424092) (lf 7305793459875714990136) (lf 31337759285257)) (node (lf 1499191) (lf 7896017195049270280216) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 85221278220296) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 9739988966106397196292) (lf 3522845) (lf 1044916484389994516) (lf 9739988966106397196292)) (node (lf 87045020344130017658339344) (lf 878301994975412276) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94905178124558540946620442) (lf 864776898684125212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 828747553654112278) (lf 6510321749) (lf 6510321749))) (node (node (lf 2080514063) (lf 3391821) (lf 8560181045397803286550) (lf 2080514063)) (node (lf 1044936280432214152) (lf 117656066375747) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1613893) (lf 7084333445201925619756) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 891813891691561016) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944596496403) (lf 79169333739536) (lf 1108016358136594464) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 810727106085814288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 7822338320538517733428) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 891787497707929608) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1089541) (lf 8389402689) (lf 936826793187606542) (lf 1089541)) (node (lf 237595) (lf 105557613084702) (lf 7674737355146901635140) (lf 237595)) (node (lf 135802505339063) (lf 83571205799960) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 698140415009931276) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 2885804043) (lf 3211559) (lf 7305793440084505690132) (lf 2885804043)) (node (lf 11611185285) (lf 107214598111286) (lf 11611185285) (lf 11611185285)) (node (lf 8389140541) (lf 94562832187422) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 107756703186971) (lf 6510338135) (lf 6510338135))) (node (node (lf 9346855575561) (lf 3473751) (lf 891802890870751264) (lf 9346855575561)) (node (lf 26941055082509) (lf 8264825971336519286800) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839052807) (lf 7527136367765052981292) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 954852740864573456) (lf 9076689887159191650340) (lf 99516071190675)) (node (lf 11215908654132681342992) (lf 1008885487811231760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436399631) (lf 7896125297933001785398) (lf 5436399631) (lf 5436399631)) (node (lf 860209) (lf 7674674271766769500168) (lf 860209) (lf 860209)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 8560081961807954444302) (lf 11074117765)) (node (lf 990878240020267148) (lf 783720904101576748) (lf 9076861041537218084932) (lf 990878240020267148)) (node (lf 35737953542169) (lf 85770228711452) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 698140415144149006) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 24740957921293) (lf 3244337) (lf 828744798566613014) (lf 24740957921293)) (node (lf 15503581351) (lf 963877535526600768) (lf 15503581351) (lf 15503581351)) (node (lf 4362592287) (lf 954862082686615582) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 792723704772952100) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 26940249612297) (lf 3211625) (lf 1044931877552914464) (lf 26940249612297)) (node (lf 130304007577741) (lf 819734300642754576) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 963864886579478572) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1071986464089030764) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 783715955561054232) (lf 8707755006783841157158) (lf 1237015)) (node (lf 12282405043) (lf 7822122132363240767512) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 7896161332227578953792) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 8781695088973470040072) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 8781713106670514438158) (lf 4765048839)) (node (lf 18144022437905) (lf 107213927448620) (lf 9076861048134287851600) (lf 18144022437905)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 698140415546802196) (lf 778315) (lf 778315))) (node (node (lf 112709673787525) (lf 3408193) (lf 7305703369191469744150) (lf 112709673787525)) (node (lf 15637733513) (lf 13087244360) (lf 15637733513) (lf 15637733513)) (node (lf 4362477601) (lf 105561438289950) (lf 4362477601) (lf 4362477601)) (node (lf 1892515) (lf 1062940781927301158) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559501) (lf 3187075) (lf 1062957271447273504) (lf 114910844559501)) (node (lf 61026184060943) (lf 8264916043329066860560) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 95665833705518) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 7305577260705321746440) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782145171) (lf 89620666892316) (lf 8781532981377116962864) (lf 118209782145171)) (node (lf 64325255864341) (lf 6641602569237720039448) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097808) (lf 1008918475039309900) (lf 15034097808) (lf 15034097808)) (node (lf 2023655) (lf 1062926485121400844) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1335429) (lf 8389566573) (lf 6051198666989325418510) (lf 1335429)) (node (lf 10330428900450345582600) (lf 85770229014556) (lf 9076680890955053170744) (lf 10330428900450345582600)) (node (lf 65425170178103) (lf 7527091320773662916632) (lf 65425170178103) (lf 65425170178103)) (node (lf 14295916693) (lf 828747552714588168) (lf 14295916693) (lf 14295916693))) (node (node (lf 9740205143287027277830) (lf 3473695) (lf 1107966880112705556) (lf 9740205143287027277830)) (node (lf 319523) (lf 107214463893556) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 1008892084880998428) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 936833944711200790) (lf 6241820749) (lf 6241820749))) (node (node (lf 2080497671) (lf 3359055) (lf 8707800033984021921814) (lf 2080497671)) (node (lf 7181033515) (lf 123158389555296) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115941660810297348) (lf 783720901484331052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1071957876786708536) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801122323) (lf 878296495001272336) (lf 7305703376888051138596) (lf 46732801122323)) (node (lf 8781505959233624260750) (lf 7822239221555506102288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 954862085371232308) (lf 130306960629957) (lf 130306960629957)) (node (lf 909417) (lf 1098953083653980168) (lf 909417) (lf 909417)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 1107963581577822222) (lf 4630585349)) (node (lf 1269899) (lf 112155286855710) (lf 9076689904751377694788) (lf 1269899)) (node (lf 105015642742935) (lf 8265105198911463276568) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672326) (lf 747682759690207244) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 11476787339) (lf 3326247) (lf 7674737328758622568468) (lf 11476787339)) (node (lf 15369281669) (lf 100066497888310) (lf 15369281669) (lf 15369281669)) (node (lf 4094009373) (lf 1008900880973791262) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 108859906113568) (lf 6376054815) (lf 6376054815))) (node (node (lf 18143082831881) (lf 3440987) (lf 1107975676205760544) (lf 18143082831881)) (node (lf 59926403915789) (lf 6420169578360718196752) (lf 59926403915789) (lf 59926403915789)) (node (lf 126457193447558) (lf 918828887084433452) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339658901) (lf 1008913528579162128) (lf 9002947946860493013028) (lf 99516339658901)) (node (lf 12953460911) (lf 954842294161932304) (lf 12953460911) (lf 12953460911)) (node (lf 7449862215) (lf 954863184882860086) (lf 7449862215) (lf 7449862215)) (node (lf 7986913395) (lf 7674728314962298044424) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221798021) (lf 3457291) (lf 8707745986390446866446) (lf 13221798021)) (node (lf 18144022421519) (lf 864785690951942188) (lf 9076734941847163109446) (lf 18144022421519)) (node (lf 1405158271937331224) (lf 774704902646890524) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1761493) (lf 738668412469018638) (lf 1761493) (lf 1761493))) (node (node (lf 42334217805837) (lf 3359031) (lf 1044917583901622294) (lf 42334217805837)) (node (lf 100617059360903) (lf 1008913531800387648) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 864791188308672542) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 936838887815544859) (lf 827427) (lf 827427))) (node (node (lf 82208726765350394861289480) (lf 3285391) (lf 1107982273275625504) (lf 82208726765350394861289480)) (node (lf 130304812884109) (lf 954842291477135376) (lf 130304812884109) (lf 130304812884109)) (node (lf 630859) (lf 7084369475098456277038) (lf 630859) (lf 630859)) (node (lf 1908965) (lf 1108015258960576620) (lf 1908965) (lf 1908965))) (node (node (lf 30238650327059) (lf 864774695835664408) (lf 8707908129171172032550) (lf 30238650327059)) (node (lf 16308953267) (lf 774702701744472088) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 963875881695756352) (lf 6510223377) (lf 6510223377)) (node (lf 16443547861) (lf 639588115048153100) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13355786375) (lf 3162391) (lf 6789077440436839301140) (lf 13355786375)) (node (lf 53328528793617) (lf 864786790463569966) (lf 9076897090125446414440) (lf 53328528793617)) (node (lf 1515701) (lf 7896017197248293535772) (lf 1515701) (lf 1515701)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049477) (lf 3178821) (lf 8781442895090918227990) (lf 95118293049477)) (node (lf 12416491657) (lf 1008918473160097859) (lf 12416491657) (lf 12416491657)) (node (lf 106115624304824) (lf 123151745351710) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 828759096714264624) (lf 1990851) (lf 1990851))) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 1062958370958917664) (lf 7674638247921714299016)) (node (lf 91276186993368266130636814) (lf 783705504831881232) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 1008901982364893230) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 675614713043927048) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7896026202252887867526) (lf 783715955829489692) (lf 8707755012281399296048) (lf 7896026202252887867526)) (node (lf 101716973740181) (lf 7527046284777389129752) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718232147) (lf 85221547401228) (lf 7718232147) (lf 7718232147)) (node (lf 16577880247) (lf 7674584201973245181964) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1335431) (lf 16577847487) (lf 6789077437138304417806) (lf 1335431)) (node (lf 10268893321) (lf 95668450738206) (lf 9076689898154307928120) (lf 10268893321)) (node (lf 30239992635415) (lf 7527136356769936703512) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416773) (lf 1044920334828765192) (lf 16443416773) (lf 16443416773))) (node (node (lf 84122371432581) (lf 3277089) (lf 7231916391796985692180) (lf 84122371432581)) (node (lf 1400995) (lf 963869287243235380) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 7896161312436369653788) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1098963531296833558) (lf 6241755165) (lf 6241755165))) (node (node (lf 96216999387271) (lf 3375445) (lf 8781695096670051434518) (lf 96216999387271)) (node (lf 15772000427) (lf 6420151563962208682000) (lf 15772000427) (lf 15772000427)) (node (lf 954875284410613892) (lf 8264952087519248678956) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 1044942872669356059) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004465157) (lf 810737552788455440) (lf 7305793448880598712356) (lf 29139004465157)) (node (lf 3288719405) (lf 864770298124697616) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 7527136373262611120182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449747505) (lf 7231916385199915925512) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 7231862345302922264590) (lf 2483200005)) (node (lf 51129505521677) (lf 117653516083230) (lf 9002947964452679057476) (lf 51129505521677)) (node (lf 9076653869361651925142) (lf 783712100156686364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134471) (lf 891797947766325260) (lf 14430134471) (lf 14430134471))) (node (node (lf 1155085) (lf 3506477) (lf 8560226080294565445652) (lf 1155085)) (node (lf 1368103) (lf 918839888039215168) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 95662343831582) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 129750627352608) (lf 1827031) (lf 1827031))) (node (node (lf 44532435656719) (lf 3318163) (lf 891803990382395424) (lf 44532435656719)) (node (lf 90673421238059478307651596) (lf 702640711539064848) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 94566322077740) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1071971070926241872) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 734172511369134104) (lf 8781713118765142343716) (lf 99516339626117)) (node (lf 11879686289) (lf 702645106767003672) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423588385046542) (lf 918839882200711232) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662515) (lf 8560181037701221892104) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 8560226076996030562318) (lf 1543577607)) (node (lf 86441664234464075638292494) (lf 918828892922937388) (lf 9076843028238220197958) (lf 86441664234464075638292494)) (node (lf 101717107974297) (lf 8264916049926136627228) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761433) (lf 882790748645785614) (lf 1761433) (lf 1761433))) (node (node (lf 81000834017453136398098436) (lf 3277113) (lf 6493992586751244533782) (lf 81000834017453136398098436)) (node (lf 12416508069) (lf 112155286896675) (lf 12416508069) (lf 12416508069)) (node (lf 1564855) (lf 963870381587218462) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 1062939682415673380) (lf 1892581) (lf 1892581))) (node (node (lf 79724190736521) (lf 3539315) (lf 1044936275599491104) (lf 79724190736521)) (node (lf 8707709976289488486540) (lf 6420241635954756255760) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 819750798014988334) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 7674476113383164837896) (lf 15906726091) (lf 15906726091))) (node (node (lf 84022336846697872777953286) (lf 918823944382414872) (lf 7305739412282139934768) (lf 84022336846697872777953286)) (node (lf 31339638579237) (lf 864774695634059288) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 963886874261880904) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 666609712812425228) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 8707538824106122330132) (lf 11208417415)) (node (lf 53328528777241) (lf 107214061240366) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526425) (lf 7896026204447548293148) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 1062934734143586324) (lf 1827027) (lf 1827027))) (node (node (lf 6346382602072256233604) (lf 3293509) (lf 8707691947592964833302) (lf 6346382602072256233604)) (node (lf 15637881009) (lf 963886874261880899) (lf 15637881009) (lf 15637881009)) (node (lf 565315) (lf 112158508154910) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1044931880975925296) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3539325) (lf 1062963868517138464) (lf 1543675923)) (node (lf 97318524477583) (lf 8264925050528321617936) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 7896071253637961613364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1067481769849749676) (lf 7305586267904576503816) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 18143619768341) (lf 878307490923020316) (lf 8707800048277673082928) (lf 18143619768341)) (node (lf 134702591025301) (lf 7084333434206809341976) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 114359612170320) (lf 16309182611) (lf 16309182611)) (node (lf 2023669) (lf 8560081960708442816524) (lf 2023669) (lf 2023669)))))))
set_option maxRecDepth 524288 in
private def p38824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x93c0c0929c918323d446053b18e5e1d4a9d7c31306f54eb639382bc8c33186434553ab816603fa9d4d3a913aa09d44e153a984de0a1c51653a789ba10ea9d2c6f900594e8e0c081f29ffb22b408882c69fbb1c7c96642a7852a00ec19b82a69fb73f6c7fe8fdd029241329d0c0b302414e7e0598102a73b0a749cdc74d05b54e661de939788fa13ea9cac82b184d13f627e939491d3123c47a88e891b325b446c5395a72a2f4c1348be8a72b09bc13d8c4ca7274e4c9ca828d04ee2f7a9cad39317d209d4612539384de0a241438cec84a708cc129539188fa13ca9c7d38f050e09d41408bbea71f4e3c5e4826917bd4e3e137827b18853ff609e81311ff94e3611b823302014e2e05981229fb704fc0a581551fb54e2614f831d00594e1e20d82c8a70b1364279538386ca1e3a9c0c01f0df94dfe280806f0a612586453895712c14df624b84a306b14dee02a81c4a6f30a743a486fca6ef0b249bad29710954dce0c486430c014dc604988a391464dbe4b8884c919f2594467536da52e25329b5c01d0046048a9b4c979124725b449153678a0e4d960258522a6c713fc28a536192de240a002c00501b94d7e106823b0ba22f2a9aec295054d4d6e6428c4504e22f2a9acc14302a2053c7fe5077841608141089076a6af2c6c1358b24a6ab0e343c74b23965a2c8c0ee8b1aa6a70b343c753519d7639f410581ff1c3e01cc74c4e6f9cde38340ff8e0a9cdf082c1028e6ea69f13fc38285490a294d3606f934b90c222929a4c7bd0d154d1e1f58707007e0aa29a2c455115a25bc46d40b7863602dc0905343a6860534099902ea6873f5c0a08fec821306040e24105820a004c08453418d7e1fec412533f8462134c0e88260a67b08c426a811904c54cee26d87eb10494ce635e933789b6209a99ac6b7046209bc0e9825f266318ec98ec843112913f6144828304ee2efa0e6cc3b105a30920e3c1c7002a073227dc4fd092213ea963c0550a3d44fe4268839801e20e441b48818ec6158a41ec0b50b0a040a045c081011519463f588250cfe1f1a29dc3b3258d04a64b6888081171424328874b0a750226270882880171c6428e400980be0184031805d025a022c0448143028a002c094902d21a6452c89f837f107a1ca400450cb8e0e0a9a004c2e922ea002400082dd05ca44bc998915a907b016c1749175053a002400082e505b6456c16e8439225e45ec383872d107904a60a28143025a017c030805d00b64c7480c90cb219a0dfc09453338a124c12998c707107b1d4c4a78951107220f445188df054e115c19284e307894cbe26f8822a65b192429c483591b6237c41a883d12c62544995c7e70da61d4a994c3d709494c9e28487410a714c961e7843ca64701540e45321a616237298fc3ef236d4c5e19283c4a2f306040fb513d92ae237a005c1450286017c030805d00b6103c005931d2032432c866837f25cd002e20781450286051c045806100c6017402d8009000245cc816914b227e0dfc14e82db0dbe1ba439487490e860b748bc9175225e1c1c0058753227a253c41c88a3054e0c9419b931722ed4c7602d931b8a124c2298cc5070536015c01653178b1e1dfa98ac58f0bd54c3e9878752a62725c443953119cd21a2a987d30b129d4c3639380570a4123fe49f88fea61725c445153098c9614d2983c74125fd4c1632585389157014c20081c880171cac38280090002002c3a980d312aa0a9c420c841115502f611b80bca60702e409153018a1214d297fc5090a6d4be63a7838ea5e3142497c4891a5e2224297ec5bf25f7211444b52f98e9e14da89ed16925ce44f297bc29d05b54bd60c081f0a5e7131c1284917922e4bc64c08940837706c40dd802ca5df0c6c1c942518d520942976c5090a754bae28492e98e9e14ea96dc23325b54b9e14e874f05b54b9626084f8a5c723ec430c96510c1002e395800aa5b308cc96c52e19302245a43ac95710e92356352859e9093212446a52df92e223e296ec94112532604494491b910e250a422c845123522ee4bb88ba9087210c49652db8d564b662608252a5af23fc49f88a8911b1aac44652d591a625b4444400b80160004382851525a71d4c47c8971129d4b4611b8122a59f0eb41d18b76a59b1d743be52c5876e4b12965c8d312da25e2964c31b071d25f6423897c92b321144ac52c7897e13ca962c47b09e54a262389288a5870a7c15084a490e319b443885c110922472960c31b06bd4afe456896f11ed4af6422886f02b14aee477888792ee221a95cc4c306360ec415692b70b2a0d6a95bc2ad09860d624d6c50b0a1a1a2a4d4c9ad135200b295ac5f50c254ace2fa863aa56303ec15c8360a55f1dc419f52ad879e4aae18d84c309494aa611786a104894a9e1d483ad16cd4a966228be1199a4a8e26281b725054a8608c8b52a53f130c1568360a53b094c12784c503914a6e3918522a533228494bc96f11594a560869028824f049c00d8128919721244654947906a251c36e48c792b6231a461c98111854a4e0c0802c92eb25dc4ba529191da4a3e4c088909133251444c528d892610f2945c46f251312f4279528789860d6a446c23301fa131c1294847908e2232942c22f019e091c0ac888712ee21b2128c23303720942941c23304a14a0611886b3099e098293fc55d0b3949f63b384a30d15) (ReplayFast.packedGroup 6 0x4401091a7070e46c42a091a1101a20044038719286a148c8ce91b9236e426c20486650cae083c1f79413181e465431a807f21c9504e10783ef28cd21ce8d8880d10e54c7e274845690e746748d391b11002201c4398f9d2362201c8db88012372504c98f9194a8271edc39b9458a63f0bbc8d84873a36e46e48ce83872362018c2a0941323421c64a1a909b041e0fbc439919928ce4c7c8ca546788364d143ad531f85d246c2439c20f09d6116446e88df12e2255c43988b310a21d6c04791950272051414e9043263e3fda433c96f10cd4f26031820102fe4f22a2dc02302554f2621286352792505aa1ac71911c14c7e28380510166148c01686030c3e05f498f81a68c9b01bc326540d8d7a1b3a470c621283123464c088e1091d0e1e8d8838711a220340408077010646547ce919d00b601f482190e50042503439c91b90fe21d04299540da86a4dda6c4c70926ce4682468d1b1070e20344684969852e5032468d1a711a201cc03a8969232a467487284191002516a4b4c0731b124392468d1a71f3a23448ce850100b643944008807237246dc39b8635083a4f743db8968a8cb1c5404c48d180fe01e48ca9043226204dc46854638de21e3aa30c419282d517e1128047014d0e1e8d89307070d516e22093e918290e1e1c38f9d236220348d3945b2339517627d8c1ca8b7200440391b9236e1cdc3db82ef232a5166037841b0eb622dc475896b0fc5515e84d919d236e10241f78c0c9b13467440088070cbe08948dc91b70812426c31a83ef1b1151562838522a8a7426ca28c20d22611936a0b875b081e19348dc544f8d52093aa26c6e10f1d512e59f8b9f09820932a24d19d233244c42748c1d09e64a2c2608bcb276e08ec84d5447892a0e32a22cb9f1726510e26b843b092613ca217c96f10ed0e1e8d8842f070d50c620c82c8a70f166c29245998a0e16624b4c90712d21f9a384c6210c461c248d0442f885e50823adc297270d10be2179307234d10be031880123721d6c8ca841b282e22b44b7884b286110b6216842f068951060bf81e4a87f050c898543d8e824ccaa1dc6ed0dde00b2a1cc365024950de280842527ba505c9fed3fd120d1d6e174875aa86b04dc89854338a121c542ccc0510b3614822c4c5990b121a2a326c64d03ed50c6a09940f01294cb6284873f26591d6e8cc814f22610e1e8d8875b0dae1b4440091b9070e4654a10806108360b24456896f1096504c04943878e860e1c97f91a6a85f13ac22b47098e1e46da1c3c0630e860a7440091b90e1246cc37f86d50da61b44a098807012646dc42a870f11d64684484896b0a0e14c49ee87e30c56439420782db05d246643ce91b50eba0e1c37e865107b207eaa16c7eb0df91c263848807236d25a649f8968a857426ca14c20b2261509e059816102491d6e8d893070eb5509622b84ed22614e1e39c938681331d743bf4097812e000404c542389fe00dc28b475ba362469c3ad88d1232945e63ae878e91a3018ca098801101a024c8dc919d10a6106c49f88b5282d086e10d91788eb71d6c8d888d1284320348ce48d18e860a748d380630e2a504c4008807012646e48db885510a61cdc3db88eb127e25ac46887e3081e0b6c1748365233213ac1d783250f3a4b348da541f817e05eaa0cc50728311d6e8d893070eb54dbe44388928fd30c8c25247e5a6de23e236cc7e90db21f92a0ec2970e721094164475ba36646c43ad91a6a83746d42dd9042a83301542915417852e1cec16454098c06188428b91a08eb71d6ca049194a82b13a4898475b80c6504c04988010eb5504e01780370066504a3add1b90e760a5c280884d10aa214c4b888eb127e252448488b50a620b2416387e106ca1b743ac875b236a1cf43c75413a136468431094118a0e1c642915377852e082420c9377012d503e1089130a81b0dac163540b86ca04aaa04c2e90f5246627fec2971ff9501e4a98752a80b10641f79345279d500e00880210e46500630f8522869b18840e24345869a0d1425253ffa5be24129e3c297040e10640ef93c705914ff649f88b4a7f71e848d953f9869e040c2b2859b234200dc28a47018022006c38093f8a7ef0d3c9fb53f9a3661c141a791a127ef166c08153f58e021d4a323c6470c861a2a9f9c1810c4211dc0e453f1a6c225321c1d131025a00cc84d8181006e468428393df005e3b640a781372332410c059802d05420a7c9f884a507064e829f8c34d04964eaa9f7c36d058d4d962849364a7db020c97853eb8f761c8c37e53e9840e44c29f3c7230c3e4d9a94dc50725354f9602f81e5000602529f1c20522614f8621293cea7bf00d40188ff6a7bb1cdc31a8530a7b74ec4031895327b30254221c93f10a51106220849908854f5e022815f273d0786032825703c14d1e14a9346a79f0a5c9e74869852e0dac163811b1162259443453d5802a00440f853d3802207ca9e8c297058e4dd404a53cf8e6201ac16453cd8a1214ca9e5c29702fe080c20c82c9279307949e3c8b3278b255c43c53c380fa14da206c7f10fe607d2204c40d092610229e0c6490a6534669df8d83097234629dfc4af095212ac69053bd8cee07e626f882483eb07e400e81f4a7771fcc99753b99ed23e5c1f88f86a76f06040e14785804603a494e47818f0a1b843c053b592f622f64ad88bca767)) (q (ReplayFast.packedGroup 6 0x1aac28f4413870e14cc17387af23310a668ce909b070e469c39785331db63b5c3f390e5043e22dc8d087050532465420993b1008214044a7894d12e225bc47c89030a2a145c298860b0c0e1ad42ab84178cea24b431d44138eb60fa69b687528533426c29987e721ca087c45b91a1233a0a648d343198026049214cc041070e1c14299872f0a023b6c76b82e723321e148dc8753129e25344a8897112de255c4a488f9106e240c46f85150a2e14c434b85570c0e18c433a893b128a239ca0a845708b2104c20b87e107d2065c2478299001e0c6436e48b78a664f9ca2b47e7a34e14cc84d919d0fce4654173887ba852466243cc4e928b91f9e1c39437280a51dc8dc478580820e1c382872f0a021d4c4a7897111f2145c30694768a7344c484d8ed91fee08ec0a4944a8a6b1aac3c245339f3a0e1c001854d0a8e46848d385070a66016c030805f232a43943a793048a673e741c380030a9a46842838547234e50a48cc85390a6a188402a85230dbe1c8c8db85330c56192432591b921ca1cb445b87b70fce259c4ab88b3279e4e6a29acf9d070e000c2a691a10a8e469c29a864b0a0e51ba29acf9d213600cc29c83870006151c8d39429233243940bf82010a6a18ac32491b9116e079443c895711664f3c9f691948a6b0e1c7ce80030a8e469c2a691a1124246e429a807d0106410c8ca887b27c114d61c38f9d0006151c8d3854d2342141c29a49218a0e1d2c9e0487b915a25bc425808f27f604bc38f85991fed14e67ce8387000615348d085070a72188402a85230db31c7c9fd453980063e741c3854d2342151c8d385070a72192ca374539a33a3e7484d820f00060e1c2a391a721ca05fc29c862b0c9246e420e81e510f623ac4b586d88a73000c1c38f9d0a8e469c8ce909b041e15348d090e528da141c3a885390e9e0c2a429c9430e0325dc4904625a57613c230cd3490d160624300443381064baa1c1c6250c31000ea1491991f3a0e1c00183830c56192432591b921ca1c048ce88b7086623ac42a887b10a522de212939a90a74f8c9f24701883a082421988eb28e910ce396932a870750a48cc8f9d0e020e0c030939a87071c040018f9d070e4ba48728853070646e439691b101020e1c10d840f0862465414b88b705910e0e429800325d2439404087011f3a10cc1c18ffc90a7000c97490e501021c041108509070e215442991b311d624fc8ca8955116a0a5c39882c9081e07dc00a87530dfe1c0c38291b7280246829c3c4ff0a2d22de45b88eb12aa1d4c38193f8a5d33e7497493e31ff94ba6380838710a624fc45a91b3232a4f8440291b8a3674fc4380c0030a123e74a39919d0e023e74a078ffd800614247ce8387012a00dc01993df2342426c31092c70b364fea380c0030a123e74a3980030a12214c49f88b50e02020404591b90eb651c243bc29705911c06429893f116a000c284838721ca0b6c8ca808325d10b6e14b87312861000e7ce8387234e14043978063000618ac2988907120624fc4b7895310964ec43818705236e468430f91b30e01000e8d380031f3a018c1c3938721ca4fd48ca941b05b6103ca0b880b116e46dc475895528b11c067fb93df287e024a16dc00304420b6c7ce8063070e1cbc380904310ee50ac4a6896f1ffa024c0178037006646849f9909aa8570e1ca2c93b1236e1c148d0861f236701448d9541ba34e000c1c3885511d62554a2c93f9901646da9fad1a700064fc6a1482e523314e1e9c391b9234e000c7ce806328524664a1b939b85ca46529c3d1a7100a000a380c0790707086ca1542db852e3e7403183870e5e1404a149199012e0254017803700664f7c8d0909b0c4246cc4a7894d12e225bc47c88ad1ffa1c04163904306ca509a001c3870ea20c2c8ce8f9d28524664001807f05b623ac42a940f070521de7fb93df0da704bc049438380c60e0a16dc07f053a0e1c397895512d64e1c38491b927621b4c43b82db0e921e5c8da4877881e1f8a384c07f053a10e49cd4003870e1d44185919d1f3a018c28090e5041251e404b8095005e000c01b803327be468484d870910ee46e49ee93f1236521de7ce8209053a018c280942923321d3443b91b3129e25c447c870105b64e1e1bf838128351c06096942923323e741c3801b0e024fe49fd4877825a103c16591b3129a25bc43b81df021e049c82151b38a0e0e1c39793b127ea1bfc9c391b2a8f33e74872838700c6140442a88eb121225549ee91b927621c0ca3bc7ff236d4cae4aa896b265551d642a887b27c90e0e04b838301294fbe14b93eea8e7016c0309471a5d24652a37c0810a6951b61c3808328064654a0291b6a8d719d4496c92d12da24daa34c73112d1519e03e92eca8b31c0c9d854298f5e0e1a8d8d09b006650a404a4709870e151c28086030c421c248d080370a2e1f9404a4387870e20348d8543da6ea023aa12c0812879508630b868aa79701ac9e548db8e8214de2848536870f0e1c8d887410a12236c29bc0770a6d236ea109195233a0e1c7ce94590102439420c820928ce46e4030875b115a25bc46d9424a8cf20048d85459870e4c1c8d85421a3620e1ca09c74110e714240418536870f46c4a108873070e3e7403a919500e6439420c91a70e76016c8d88801100e46e48db86350f6e1f9c4b38957116651821c3c87300b6) (q (ReplayFast.packedGroup 6 0xf0c4b685af0baa3b649d18fd91b12405a76cc669185a3714106827d089e405c64b81c11b153b5e35384c504a525b69808001232646a4398896d27463fd484c8d8993024d7a4b6cff50cd225b48cf8571007a1c14969934e978b01cc10f80a693031a9c127414b827e052c7ec49778b5e16b48234971860201cc9808001043e029c0b589770a8614f48d189711ff21884481935f213925de00091a90a92467c4b689718cd2147c4b7c6bd0d4a1b3a4b6cff50c42240c9af909892d708ec1f78c7092cf1c149d84965a32e1ec48d44963984a2fa41358bd292bf09a464b4155827e055481d4113822620e230cc9ad0c31257639893c690d3019c434495b80c24f424abc54727b5255611993b292a308cc94e494b896e4a124a4c4b9255d0d8e2838362928b0174a34493f80c225a249ec50727d524ee0379436927314049ee491380de518247ac29521950916117824484bb08c412e42638462098a40dc81110350aae14a82aa854b0a5415242a9852a0aa2123c22f048d09261178248848308bc1204243845e090a289c4ff0a25146627f851884cb08c413242618462098212fc23104bd0b1614b82c48a63140429842c7852e0b1a058c8f50161226e47a889a911f23d4447488391ea220a472c94511c9215e4a2885691d72514489485591d6215241fc93f107d241e49f890690cb24fc432483b92b620ea488c95b1221242e4ad890a90df256c43748d392da234a471c97711c521664bb8858921f25dc48748e79302239a46bc98111ad227e4ab889e913b259444e485f92e2217a419c96f10651ee64af87b8926f25743dc46dd92961b7233ac93d0ce924d649b8674926724e433a48e7926619d2472c93b0ce9238e49a8674891f239c247485b91ca123a42cc8e3091d02c642d80b090af2164058483b90ae02c2007c83b001d20ce419800e907f20fc007492d8de21df2481c233289d23e63a393cc91bf01bca0b48b78a124f0a456c29b27590a9e38682a68a1b14349b948818a16220241ac6b926791b6628392c68a77136429d460181024c6a005c5070015158e04093328a73142c2b1453384f24a02126c2330499093e119824e84ab08cc12a42bd85360af228fc5070a3d1496283852487b70a841ed452b8a1a1802290c5070a411476283851c8a2b137c9a0443781064b9a1c3c50726190d8e2c885208533127c24d843c83df0b2c09340018a660d8c8d3829900de465417588b700d2410c45680730a5602840af851500024bd47fb91310a660d8c8d3829900de4654175919d05ce22dc4568ed92136083411d94491796124412640018a660d8c8d3829900de4654175852b014214541739199233a01a4821913109d2057c7fb80010c5622b445b83870e5e01cc76c840f087210dc0f782cb237251240958835041a02e4229909b0c8e0f7430e81c88a2b0d8c8d382990a6644c445b806f232a0a744568073070e14fc8d085150a0e188428f93670e3e18ea295c53306c6469c14c806f232a0bac8ce82e7233222dc4568073070e029c0258047008a468429f913109d214e2000c8b7115a07d41b191a7053201a482185331206057c7fb80a100de4654173919905d6467445688b7226213a40008501070e103c21b86d90a5651249d8820d129e254484d897112ae060447c88df281224b2295c363234e14ac14c490386c6469c14c806f232a14cc45688b700d2410c03980a70026005409282cb03ed145684d88b706c646741068514916f14cc10f88ac86c7142429988ad00e64c22164c731052e0fa4164435d86ba12541b148ad916e14cc456807521ca01b497891a6916f14cc456807525e20a623f1c675091e1f8c49d48ada1ca4654299806b053201dc45687e7236922b63cb838690f7008c07f483780ee1f9e3a392fe8c9b01dc97845998eba1dea291c71f0b310a663f382988827137495642998532469c1c3919d082614fc8d094530a66012c283919d03fa1884291851f0dce1c7c45689488827104c8ce8299234e1934a29441385320e1c8d38533232a0a7403a84130a7e4684175919d28a614cc0fe804b014e141c31085230a3e1c7c31d89488fc725144734413a32a22dc9f8919d0a66104c43d47b7864a0362209d09b106e14cc03a829903fa0e1c8d3872f0a024ec44a6896f120614c431587b7082646e23dbc387234e1cbc2808837276225344b789030a6218ac4a8895711be258c14c81fd27ba43942998075030207dc2078047226213a422983dd0392188c8db87b70fc5104e2098949a7d24392209c181082524b6229892187ba072245bc8b727e2465245bc29928a2467236cc533070e1c0c38291b727ce4682209c43903ed0a6614c91a7070e104c29f91a10c4214cc36c9366915b011c03980a70c770604084802d01e61aac2af85a28827104c8ca864d0c764672326c8370a6608941c3872f0ea625344b788ad05b6439403981810c9921ee1739198906f14cc1c386ff0e0a362214cc2990fcf14cc17e887a8f0b0594091463b8a660bf48cc8229226211f42778c1c81131afc044463189c6116228bc7450eba1bf214cd19d21360e1c8d38533053214fc8d093e7236e145410f90e5082650148ca4515a13646742998387234e14fc8d093e7236e0fbc204804b0a0e1d4476c8413232a5014872830700e6029c0b58ff7226208ec5e2944f049e) (ReplayFast.packedGroup 6 0x432418082f324ea47043988c15a68e1c1c98740c5818a41cc033863b21920bf49168c15249e010417991c10e260fac15488a1252e0c0493a873105b614fc163912724c60dd42b1874724f1305660a82f32381305631d90c9182a49bc0b882fd245a4f9c93d83ef018a41cc033803f0e220aa445092971db6432c16d8073224d46a63f39278a34716ec931504191b6498a60ac63b21920314839830105fa0bcc93a922d2382150c2a49347007e498c92788a500ee432c430812d02d64634809823b0156176c06d463b818a41cc0238225182a498c284807728be05c40b5830105ce0bf4179926f202649d48ee922d2382019c383803b20821524927919d0c4249ec9b3851f07da1b9c31d82a92346449a820cc1524c601dc17e922d060249d4a2f918d02e249bc3cc9279208e192c8938207208130560629073235230528d6d435249d3056112804705ce4774a2f82fd00e60c04179922d0882449c93a91c112261c1c457930b182a150c29f926f249e4674310927b0a3e0fb42c882a90076404a60ac419182a081c8c651a982e2467e2d7926ea25f4c2c1545041839e0b9c17e80a523ba11049168419182903160b2807106020b9c17e927523ba48b4897919f249e031429f926328be432498086010c564f2c89340c5a33e493c17991c1060249d4820901300761c1c17e922d02ca03143d6804724de43249a388a911fe4d8c8d3c5650bd5468e94c82daa33f0bf4916830124ea01c40b282e723ba432e02580a703fa4f9ca2f821f2195466e3d6926ea1c721d445340c5818a3b6e1809274818b438c27f90410e0a404c01e82250452087c864922d224e05fc17391dd08820a5c03582db115e4b7c41c9363018a3b6a897c73121cb0b9c8ee50e382ca438603880a6a08b188c0e45041a08a410493750cba24e4324a02927aa13306dc26290498d564a0a822c17100e202cc822879724f141161c28124a0871c1c3a9504180e21ec4906879924f224861c294268b4f010c9c382a90c0624822d0c5a10cf6169a0d2d297207e237c01181a4a07f1cec037903da52e50e4163503b87121d2497b5039929e4b7c2e6934e8c3b1874a1041df82fe080c0ef501b83024c8a80bc3230df93fe6374877a9feb1cf48bc4fd98e1602ac01e833301ba4b8c9b1423f89be129211ec23d047e1f8a7cec06b05b5395e26c84f69ca711ac0fa41d983b220e26c4c7050ea52f76352859c91fb25349d848fb8eba24f20d2c40f03ed02b600080ad11fa069243cc7030ea516a601e8ff8815b362405688790b5223f447d83032072406c81e84192076409410384e9182a510c60e496b8e1e4e1a47ec0ad000221e46c485a90b5e0c0c8cb919b21c644bc12b820717c123ee18085a890c7218c67a81d11b51218e0ea81d319b11b5e0ea85308b5316a482287ad0001182e31094548b53466400085af0f5a46a2272c28b19ed096602587190a41055634086ce8297095c5ee40ad800202b46c482250452052c80b9025207a05540b5903b09d2432c8228807081241241f784fb1af505560a5919910f236240008155034b0bbc7ce904482ab08a481e90252036000481c8419034a40ec0aa84e92889069600081fd2082089480b8229207a06941809044834b01b416d9405115e412496f93e7207e01042e5934e829746646c48879000216bc0a541a389824a0a0a5d0e3225e04fc12b80a516a502b60fe8879000225ac11282290296218c8cc86d71cae394c7ec903f2036405c812903d208202b48228807209210241f7860d0cca361a06fc6ab049d02b6036823b02fe15c401e91ad1ff218bc31988fb11fa218444e887501b6037c0d281a30b5202b4258860b07c219d447484e504b20a3a36bc00123321b5c2d78ff48daf000443c896b044a07f4431814b2332410c27f91a700ca02ac01e85710b5e42648d1817f01b62174430883311f61b5c9b150438b5e467a44fc6d126c5218e0a588632086465c8724863a33243842d7919f1fea44bc8d1803d0ae202ac12b80db10c6227c2e78290a1c3438c29e90e0a35b00f43978ff927fe14c28d3c5af21c53b6e20c80a5172525ae0258d8912d63f64112822927ce405c812903d2092102411d83ef18e2240c12786ab0a3d25ae6c4804b00024664112822927ce16bc2048ff5225e466c84c91ad1db625ac1f7824f0d5636128d1cff5225e08ec84c51a182fe00e40558838a33b189c94d519980ee4c028cbc077264d465676a868aa32720fc45a51318ae24d8a43cc07310f2005410f81f2a1cb410429e903ea1971ec481d414b8296409409a8fe49f3b1ec4173903a92cb3e748d48549233d21e6039800110f24c044b2830321952596039800110f243949808964a1cb01cc98082fd219740f42d7919aa13b019ca34509b8e620b1a823c74725d9410e8228549207d3ff69fe88de9fef4a3427a4879800221e47fb4ff98ae24d3a7fbc073260240942d7912e9f3b150c29e91a29db715942b88573233e46ac38f85209db31d5c400880712e31f1c37e496592ca00024b5c447081242647fa896b235921e6039800110f20b9c177930112cb25942d7903b0f6241124b6c0e1005921e62238073000225b46c48bc5014a25c49d18ed9041a16bc43c903a9db316bc80b4971a60225c40004d898ba200024b8c7b3232d25b60398001060225c45e280a502d6)))) (q (q (ReplayFast.packedGroup 6 0x404c01892e7011d4f6e93c91a324c61ccc0628fd500c6438c90693db249e1c649f191dd06da16b4163926f116a110c9ee80930062404a9f1d3db249e49e48d19263018a3f5403190e305c64f8c2d6926ea7c71c649ee9013241a03147ea91c1006a024c426930b065e4ba4152871105da49ec91683eb21924f7e02a919ca7bb01441b153dba4f2468c9318733018a3f5403190e3241a3d4c7ab8037012616cc2db85ad109a212c96f930b252e4d848d4853123ba0b8c8e0871325d24f469c393630d2e17d49e3c57d25c7244449952afa63e46328d4c73527dd468e99090e3241a49e40628fd520e6468c94b937323ba16eca099262a3474b8c91693c7018a3f54871920d0272017493c884b10ba024c04793d1202602ac8d490c9255e468a8d4d3d1202603147ea93db249e15048d49262a7b74f1c38c805505f214848e08565065e03729e8d04124c603147ea91a9a84a46a29e3c0c51faa00d417c91c0a5c703147ea92e3275b00dc019924f286a43229b9c735127d4db61f693aca68303147ea8093011e0824107912721925094a1a92630a82493a971c0c51faa438c906813900ba49e42dd92e324c6449c98382090106023c8ee884b0e6a4a5c49f52e38b764db2871d279018a3f548719341202600c417a82ff05d2470491691dd0e6a4dcc9719073025e0dd416388b50886023c2dd8209255b4ab493152e3a5c64c8493152e3818a3f5401890e30a8a1504937924f02d21c64a1a90c907d6083c971808f109a212c985929705520b1c95d871106ca449c93d80790c3e0c64a2a537385d247740628fd52682404c01890e325a64dca9e1c56527831c4c9b15373a4f21cd40628fd50126212c94b9372a61b1cd4018812f26194ece276918ca75b1c4415451318e2644c29cdd27b101248b29b9c789058d4db6a129262a6431d0445b4455a6421152871c0c51faa018417491dc834f438c0d3535f8e6a0b1a9a0c2ff245a4cf493c82e923ba1cd40628fd500c20bd48e082ff245a4d7c16392bb06ca0dd4893934120e54d7e0628fd5006a22d42218095011e41049af9262a08303147ea90410a820144927535f818a3f543a088b7208a41ca9a0c079284d4c5e98b82a4a67b03147ea933384224632995c15123194c6e39a806102764c361ba930981264c169ba82c6a5cf082c8c652e3818a3f54969c14323194abe0628fd504024ab6a129126a36b05a409251a98ab2449a8cfc80d2459411609b918ca08303147ea85450a8246d281ec0c51faa1566102918c818b40f40228559245a08a4062926300ee029c0b6815f24de46a483940c58ab248b4062872f208103162ac922d018a41061819274818b40f40228559245a03149069041003601d403891dd20e64274457930b0f6249bc0b682f72382411429f924f0b22147c0818621064a432401f88f4a08b031490692af208201d48ee807120e60fa484e5041a07a01142ac922d0452467c053503d8ab248b417591dd018a483481e912700d60c0c93a873105ee4704809803b065e23d4450929712d241cc03882c706ca08a43d8926f02ce0c64053503f901a49d281ed0130ab248b4062920d05ee0c0c17591c124ea4774383873125d2228494b909d20e6432c0b3903d0c02498a5f7c07102be02cc81f45598ab247745f79275208a1cec8205045a08a4b4c8e05045a55a2fbc93a855923ba411438b871924f6493c1f6804305522284454929711fe4aec973912724de5094931853d0b964d8a822d2ad018a4834971926f25ce22bc98592e9202601140b68363249e010c02082a921920f741f6822528be49ec00e9044a5d300ec197935ca5cf4ab45f79275018a48342ac91dd2576449ca12926300de25a4839816720794b8e06287b324194ab696991c10e221c4c95652d397de0bec93a404180820fac154503d80de01cc10f80c5241a029c009802f009201148e09013065e4d7481e88a0a57701ac20c8876a55f1c1438192ada49e4f9c93d4bef818a19363d7920c8ab30bbc93a92af1ea63d5c17091c1052a1c1c5f783ed07d649ec86493e7008e0894311924f0392010c0be8181224e193427f872f0a7e01b49d8894f129a4b7c41c936126c64e1c2ac85310d2e17d435a92858c2646ce491893497df0bbc93a82e123821c1c03a8bef255a43225f7c2e12382031490682ef24ea4a149578075268e229c89e91b3014e432c8e080c5241a05b4809835d231a0cbc1068beea50b012c024924f250a4702957d2bb255e4b1e4039274a55f4aec9f3924f07ba4a1417091c0a367031490681fd23661162942c70500ea4a1495752bb87ba01d4223927b05c247042048711255b4ab4957d2f124c54ab603a91c1018a4834177927528be08940238f55250a493c310851f255a150c937816d02ce179c2c0858d20260d748c690730cd2191c1979127040e095c5eb52ada762253c98582a90076467c8095285808614fc94282a8a25f44bc4a7529d879e137421f519f82be05b48cf9072a50b4c2c4a793b0a35316c48d446d581560cbc01d8065052a05fc11d80d910ba219441988a90daa4d72940c90110820aa28dcc1e1231919363269262a36f164493751b5a4de493c38c8362a36713a48c651b180920d72872c71326ba4b5c9c350cb8f6249ba76dc4bf09e618ee24d835e801f218400740c5a1ca0bf491680c50c76) (ReplayFast.packedGroup 6 0x493c01b94290126212c94b864d23ba052c207844110ee237c0ef414b835648b482280c51faa41cc02e82db249e00dca148093109610bc94b864d23ba449c489841926ee498c3949341245a19348ee9127083203147ea820920e6052c8c641ab835648b482280c51faa41cc02e82db249e00dca148093109610bc94b864d23ba46dc893891308324ddc9318729268346340fe825703ce18ac9e641ab8356060482280c51faa41cc02e82db249e00dca14809310964d8432691dd03e207d4040862b24c61cec29851b7843a06aa8cfc4c109ed411683980c51faa411487180c51faa0b6c927854d24ea1cf42a09263279a18aca1291270c9a4774839805d236e212c217918d040a095c0f38419233d46e605582c50236075c41c51b785b6493c0628fd50a82498c2a69275284a449c01b907300ba4fca16dc1ab0c9a47740628fd520e601747a98f5705b6404ca1a862124ea46e48e08035262e4fa4049854f236e1b6298bc707006a1cc402e884d10964c2c94b88f50552251484d8877079212c41b883732627234445c833ea37306ac8cec0550e4e182a16dc2db24ea06ac02a919d24f61c0c32691dd0e6203147ea9073025e02ac02e90e30c42515428f86df0dc21c9c2b291c1237222bc9c182c6a37303147ea803110be4c2c06d936d055208e491683dd044e071a8cdc6eb28c50b6ea1a81ab8c9a47740628fd520e601748648033237248b410782db025a023c0899127262e19348ee80c51faa46e491690c9006641cc02e820f05b604b4047884b252e25a490681ab24ea0bd48e093b327f106ae0628fd520e643248dc922d0c9a477416d805d0066083c096808f10964a5c43b8969241a213498593472382509c927919b0e4e015c0628fd500660174107812d011e214489e884d2626217c0b7918d202608ec05580d901b60c942b293410a4a11240d55427818a3f548dc922d219200cc839805d041e0b6c096808f0886254ca1553178e76077e3989263284a49d2089c84b085e4a5c4268297257610640bf86db058a044c0ef42db818a3f548399045284e4834864931705b6138c0628fd5237248b4107864d23ba00cc839805d011e2144221913d12a64fe48e09341249e0bd493a8731285715346c4534180ae4d0445653f990a244f40628fd5041e0fac22c41ab8c0606aa9a0c3dd08b14c5e16d9427077a48324abc3eb05490b6ea13920d21920b6c0628fd5237248b4019907312ae49d49a0884d10960bd49859297238250bc1f58365262d255e37f87050e0e1c0c92791c127f249ea16dd0c9018a3f548dc922d041e00cc839805d05b6411404742db8c9a4774a159275219203147ea91b9245a083c019907300ba212c94b82db224e50c44ab9262a8635064871542ba84e483486480c51faa46e4916803320e64d04426884b26164a5ca158365285d4d060628fd500ba41149a0542f8c9a47740628fd520e60174a1782c6a84f43240628fd5237248b4107864d23ba00cc839805d02720daca13808f24ea212c94b8969285f0b1439d8419255950ae1e282f5064a4d748e051b9a3724322a14d3e920e546e60628fd520e641144069275284e483432691dd0e6203147ea803320e601748dc80930886254c3a9870705e247029fac72727e946e60628fd500660174871854724c61d1c2b193cd224e18ac0bf8201011e212c21791b8a84f19348ee80c51faa00cc839805d21c604e484e88b50886023c04982010a8e449c93194198e8e158a9f4c0c5208a3f52963c71107e2023c45182a88c9b193493a919f258e193493a80c51faa41cc9f4920d02720174a0c91c1006a4d04426884f261622749b6927b2856449c104942707ba0fac86486232852071aa15c0c51faa4ccca1545a78e26169aa15d419238241cc9f4920d0c9a49d4a1383eb219201fc0628fd5006a017409c934110a244f4963942f081e4bd2a0cc64d05c649d2963c64d24ea41cc9f4920d03fa4b1c92782ed245a50ac38c942707d60fb4864927b0c4e5062963c64d24ea03147ea907327d2483409c805d258e49eca1882ed245950c60628fd5006e4d04426930b26da50ae17191c0a85308e48c6825709d20a3a963c64d258d03a602685070c4e00b429280e90395509e0628fd5006a04e402e9421811e506e428913d09d61162957c851227a4aba98fd31f245921ce8718749018a21cc7ea5417925618daa0ac0510a3d19369f4864ca81f00cc1078956a8131c1c97454078e4e015c29253ff816a22029f4d3e905d249d29f4d0e30e9241cc0628fd527fe4fa4439c54710e6498a9f4c0c51faa017416e91c1006a4fa29ffd3ff05ba47029ffd0e307021d2438393fd24c610dc04193fea8031a2c0c2852aa7ff145497653fd8886254c0628fd50a8e4ec2369c03100ba1b4a9fdc64b25d54b4e9698092a7f3187c9fac05728a915662ac8094a7e7156404753f18c8a18fc34541a7834e0aa29f7d3db012d4fae2219406a6574f6c906526fa65649ba973c0c525ce3f529f4d04501254f9638293d0a4f3188436c50e3a4f2438c3cb9274a3470bc499e922ca1c703147ea90e3241a468c9edc14f23194e6e38c93dca347438c9069279018a3f548d1926300c64f6c82085412026493c018943521924f8c426884b26164a5c8d491dd05c6470419792e9054a1c441f5939aa7c750d486480c51faa)) (q (ReplayFast.packedGroup 6 0x48340d886c505da47742ac8327852a1404426884b26164a5c9b0935d11be14c419683270846107c0ed885b1072156c41d46c5829603147ea81af09ce0d44228838b224e07bc90681b1202602cc15190e3060a01ec0ec41efa1c6052c839926301520ba417f81ef23ba48b4425929712251166228838b06a2438c0a5907324c606bc054810b0f0e3d4c7ab807908b22134425930b252e4d7415482db0962483417482ff12424774916901311be0b1c1ef8329082a4b9a16dd0e3029641cc931845910964a5c16d807908a2139c1c58351035e03147ea81b12089114622890c907161c4c388924f27be49ea22cc4e703de116490641ef89ce0d4405482ff03de48b2273c4512192438c0a5907324c602a40628fd50a8246b222cc351035e03147ea93db012511461c58351015203147ea880d100e48b493d83eb041e4db4453913d276611621c5d0e3029641cc93181af015203147ea91c105f20bd4916920d07164324107845120821504809924f028a4f8c4288807227a49ec27583ef08b1114605491c105f248b40628fd50716432410790e3029641cc93182e323ba1cec1a881af207a256c4258365252e4d8446f89130a62103c893862b08a10e2e871814b20e6498c05482e323ba1cec17c922d06a206bc0628fd50716493c2a0903d10964a5c9b088df122614c420791270c5601e40c0821d03ed0e2ea1a80a886a302a406293ad1fa90d1e03c9292866b054c04b42db835e052c87183650712477411ec73b058d07be0d780c51faa4cf404a41d9871204aa0d8d2e9028a4dc20d7c0a9018a3f5402f8063255902a60a590e3018a3f5493a8335238202a4030806323ba498c16f838905ba21cc21b922d241a103c9f481ef025a4abc04b40a981524e0c93140e983060f6a054d275018a3f543978547015200bc01b80330062493c8649013035e03a411381b0835f49d439780c51faa151c054802f006e493c01990c90062404c0ec8531066a47044a68953252e110c81f81ae83630cd48e08727018a3f5493a85470e5e03a431083fb0361076619a91c10e4e03147ea92750a8e1cbc484890710aa254c07482f107f648340ec8621036306c4a0341d9818a3f540fe93ee81d30cd48e0872724ea052c87180c51eaa21e493d84010c4e0af4a03834b03620c3403d80e883630af407e81c6835f0b6c937809681d302cc3938507053600b40c181af03620af4a038351068e03d4252838b024902a60628fd524ea151c3978501066a47040a590e3207a2134425884f08864a5c9b088cf12a614c481f80e9039e08f484d91dd00f60e2416e82df241a48b443c927b0e4a02a4115918d00a610040a784e9057a0c941d740a9829627340958bd901520762149c07b20750a3e31188aa847b0cd48e080c51faa49d42a3903d10964d8439792970a6240fc428913d0296438c8c6823d23ba01ec81d82dd05be103c98f920c847b49d439780c51faa151c19a91c1207a212c9b0853101d218bc94b903f0d6a213c44e85010296042c87187871ea63d5c14b88df1226134420f81dd03b648b441982f10ab60c54906814f016208f414740b18ab602c442b891d0cea123c2e086c509ce0a4a074c14b24ea1cbc0628fd50a8e0cd48e0903d10964d84298862b224e4a5c07491dd11be103c84d836508a301e4a2d81fa851f03147ea814f07460a3a074c14b00f20cd48e080c51faa49d42a3903d10964a5c39793610a6240fc221895310a244f4426885f21c640ec1c482dd05be483491680e921920cd48e080c51faa49d42a3872f10f249ec392840f029601e48c684e908a20f740a787b7208b404c059812a8f6f08ec095801301521edc15e40e9866a47040628fd524ea151c397844312a621e493d872505ba052c03c829b00a610040c093fd057a1c14927850701d2189c9c4835f098e072a81fc62b066a47040628fd526564ccc893903f05be411281fc335238203148d191dd061a237c207821b207d4cce0628fd50412075491688df05be4772995c14b00f601e48ee912703aa237a81ec0c51faa024c04a91a326550cd693a814b0216438c3c380c51faa3d4c7ab82a3006a4e0c93180630a8e0cd403d91dd06120e64865903d0129432e3838035109a212c985929711ea0aa484d84b106264d0281ec14b00f240f48934335818a3f5493a938324c6151c3978063006a052c865901327e64ccc8ee8335114222a494b93610886237c29892d3012618ac0fe81d5025a06948935333818a3f54031854727e6483401a82e5245a4fe499992d2a7f31c1c9fe53f3806a05149b89408a197031415192750296438c0598921241a0c241c4812502c6432a9f4c14b00fa438c3a392ed018a3f54104864b224d4e0e871907302954b4e04a8009012d0cd693a80c51faa00d447a8329066a1c1c15490e30296042c3c38f531eae01849a088b508864b4a9a0c73100c2426c43b83c909a24b9e1bd88c710b546de35e8824a0e701f43f3496b8c1a25aa822d333245940fe97390c89b134b7c0308297006e1c1441c938726c6156c34b85c10c9b211449942db818a3f542218095006e00c492790130e4e4f720efc44312a606ae3988752829741140628fd520e6017416d924f006e50a4049844312a606ac0a58d8924e9052e406814a8357052c32691dd0e6240fa0a5d045018a3f54839805d05b6) (q (ReplayFast.packedGroup 6 0x526c7a385071e461c4c01e85091e620bbc71085412931526e2848f310a0e3c8c29f8a5ca933018c0d854978a0e525c1998a610aee3b4c17187a51e41525e71a82e30f4a390aa4ac235046e2944527802ca9270cc471a549183a6097a4afc28d12bd4eb606b824690af172434880d7048e215c9d6548f8ec61a2aa46c29f053a0e32a45c695224d5226169830888031004a4054878a0e142c2ce53ad8d220fda9b4c69505063f1a91cc845125d46b639193df28aa0d0607c8254867b0d04243833c9f8f12dc0678246985b2cf41368b5092bf0a0c13b8c42918348e47e3854124a1211e29e854b1f590d16423834504e24eb44168c2e868b257c9d691ad108e521c61686a7183a09bc5cf83451b7e179c07989810d9e1a0433085a30b3e0154493457d8d321f3c40d936925690d16423895f275a521c61686bd0aca0d1469691ad0d4e08cc11886cf0b8a1ae43b98dc70f02204425c869d0afa115424884c5104a35ec60e87f30fe210344028d9d10c6112c87f457d8ee6155c2b280bf0afa243448a88e7118217cc8ee868b1ac24ffca3847b78d3a1edc272548784e609e460e4c2d9b8a09c461653ad92be211c333933d04f24eb2a42c1b70811520e37887dca9031c9415e547f89c20e563f886bf10490e461ca849b0721240e0dc8902a8af1314a2b547d814a0c3aa3dc2cb088151863fd9460a8f31a5c9e3547785960a641c754758e360af2a39c6bd28e3138441354538d4e4a8aa15c0f3049d50a63e783f292bf50a4423834510e6514c4af942b04ee379aa15c95f17614b1626c92c492bf257c4158bae92bf11fc4af84c104ee34f4a38942b1cae35b2a15c3ab09721dc426a8313021a477445c88c3285551c605f80d325b6376a957c4c1255d51be25e847109ed51b61cf83130ee6035c19f5469862604641bd5463a23a095c834546183da10faa2ecfff0476428aa2dc4d9077613caa2bc1b70499514e333942890b704641bd885b0b814a2626c9288a8a30c4c989544f830a512e3e0852a90ff1a9c43f940ca89310c403f92f4a88b1f0c0745443897a13daa1fc8d111720ceaa1cd42706f550de26c847309ed50a6a149431898211f49fe5429908e4e5c1e19428a85f1fcc412542b8f120deaa14d42904de099c59f5429979609a4593542791322322622c4c12319211e9f48ce508fa4fa467284fb27d233941db83c3197e2d4ca138ccd19f20d14657877109724fa467284db105613dc67b84c1188a198435080cf19e647740d088bf108e0922a13d3e919ca12f49f48ce527fb136c27b53f981e64b6a9f7c3b709f14a261dd9288a3bb0c4c1cf833e89cb1dd434e881a87ef155c2be434587ee0d1427193ef235a47745f092d909c94fbe1a283f70cce33dc4178cf8a7d320b467c52cb8bce20ea1a2c3f7068a311467284bf09b641141e084f716a609ec23f8be086970f0427c434587ee339496583f706962f8425f86c516a60a241a28cf6a7c717a40bd52a5877a13ea1a5c1fd04720d2c1ee92a525971a9c8d1ccf7105633e21a5d2f319e6333467c87cf27de4b2c5a98ccd111a33c49798cf30d2e12fc25a93e927c6063494186a719ee177c23f84fb06960d3c8d185f100020fac91153e38d2e4f8a9f7cccd111a33c49798cf30d2e12fc1268cf9031a12d43e793e327d3468c40d53e392f2248c30985f50cbe33d29edc0ed01c600b29d9c5a30b3e249e38f945490930fcc4248926a383073c22043f7a38209e41fb93ad905a379a1fbd1c107ee199c8d692d923b947061fb91c126b630729c1c0f502f54d6e333933ca68319846e0533d9b8a4cce4158dc6a657236444a531f8d4e4a0a96cc4c725b14b8e4478926a5b31a9c36252758d7249d2965c3c108590d1625f834520890fde1fb84db097e4abe23f84f692bf257c13b826d167d257e4af8baea55b06dc2035293855a101293dc4bf20270ecc809526f8aae1702931c07b005915663718558885b11fc27d43f7897e47049cb83c1164e09a413b8bcb185a0d1611984590d4e4a0c25f84db0d7a0d1441284f70f86060c1fb842d07b54836616882b185d47060fe827104e64704931926f241949d608c8264a41b46b490686a71b8949be1e09044a4c709bc1338b3f04e62ebc353888d249f1af42f586cea49b4bec2e0522d88ce13ca906d1c1235a1b148ee8c1d19ca09bc5cf51dda3ba09d41388b26a3bb2f841438b52a38312fc26391ada6b646b413e826b17c146b660e826719c9468e3b78cf0a31b135c23384f68e971d2c9e6512783320912871d2cb07e5432624f835aa08b136c27c466f8cde15f2820c1c1250540fe23984faa07b248c307503b8776404e26c84f89fab1a9c0d14f57879223427a9c5f525c615e24e6c1a10491248623d88ab878613ea43fc4db0d4e1304129816f09f121ce1e1939690b7232c48e48579222222a41dc5390d151ede4bd89110af91b1607882528ab7221c43f45598de21dea273c46709f51196165838c88b31a9c96c44558d4e094a228c4d708ca13da211c86f112d0e2e38992e886a308649d1432d963e046458d42dba6da0fb422a41af8e2e1c64926414b80ba04e404740c5841e010445180968153438c0a580a920e6498c062873b23ba0ba4176920d05b61b12062c45109ce0e2c1a890e3029641cc93181af0152042c0628fd51ea63d5c22c912703de) (ReplayFast.packedGroup 6 0xd147544069892e128c1af83fd00d23c0c71c81911df2015c02a8e75009600bc5318eff1d9e0a9c4548443066e0a5470a82331a8e217477d850100c6151c1ff809318ae063c060883e90bb158c45b885c9a8f3bfc70a8d470a8e3bec3f387911e09351e7678e15046a0ffc0fe8201291207c47444a6380ae38e402a849709460d7c7678f03066e39d424b84a1100e3c1c20583f1102e348242ece891cb604bca5f45199146023a1ffd4ad054d06460348e391e060ff4385857703220cdc76780491c2a00bc159936311ee240494b885500a639d40248e15005e08d496981fd0402083c7448ef527aa07cc16f840f0c963b8c46f8efa856715342a085191dfd0aae0a18ea8832319f4344850f0b4a01a471c8f030aee0ff424b84a306be064402480531c2a39d41558ef5041e2fdc1ff82b31a350ffe73a823318b2068469b8d410a9a150432c8eff264e3bea155c2f91dfe153469b41918cfa1a2428785a500d238e4781857707fa00bc24b84a306be3b3c0c8805910ba0aac1ff8f07102e351a42ece151d9e15dc38582a711520c3c47f93630a8214669838efa8557089c2bb870b0466071c3018519120221041534191846631640238e7504763aa2034c3fd092e128c1af86890cfa1ea472293fb0b4a3c8ca5e8e210092524c5318068813f05342b88b6880d33cc40348e6714a23cf42b8853d1a6d01a679880491dbe1c4c14a80471cfe13fc0178233015604cc0348ebd04762cd406c809f10ba21945e08833115206441554a638fce1ea47a7930714c553061a28ebca97b1ea41fe93fb1e4600bc72294bd1dbe014ca6087af1e8d530679194c10a824c1c79854c19e4639fca60884d25be25ac4038f50a9830514a5f80931d36018ca128f30a97b05141c588a9088652f47a393071e62018c2a08092a97b0e2c4548443028a153436980930f36399c0308f4f295e0e2477753fb9c8a00bc02b804b00aa524c76f8e211cfe0514a5e94bf1d3653047a388f511424a5ca6192d3011e151c0308f3127f63bbaa61c23503fa083c9ea81f31e2a103c32584311e62237c77754c1805e52fc74d94251e62018c047820b1d7952fe02f8201011d52f6722884d26164d74a0489570e223d1c78a88091ea152ee055813301b952e675a853f1d7552de1198c59047602845b4814d1d7152d639d94a2a967153c8398f2ea95b22a422192d2a9574d8ca52c7e50125076611b81d89fb315dc7ec48cda6162332a4fc43127a9526e71e85411c7e1d3c45b4e85846a07f410782011da23a1421881f0a9333b4c2a08ed4a92f017c100944094b308dca4f479582564c421fec235046e0ff4a4c829b263252ac0168a59292e0ccc3ca54978cfa1a242d284a3046612747228f4f292e0e3c777836d1502035c4fc549785c6298e3cd8f4694b3125c251835f293208dc11a829b005a1b9415e8233093a28744fa8a631d7a4a2c1358a5894c7125c251835f0cfa1a2411b823529324c642d2829b005a52ac15183fd093a525c1c78a62a9330ff424b84a306be08d424e8237295a5294a49949b29660e3c14e802d293252d43cac7951c8d52d62bb94b4a933524c72294991dbd52cea498235046e5254a598a631e9e3b7c1b68eef053a52640164a63a92a08dc0958235046e52c414e802d0a0e298aa5ac5070f2a3c92a59d495046e391c1b7812b1c55524ea5994931c895296a5683fd092e128c1af8689046a127433e82370b4a141c016829d071e52bca5894952966529472254b3865e0ccc76f54b1a9620dbc1b58ef0a9631a24341867d0d0e39641b69310a95f08dc09554ad87fa125c251835f0d1208d424e867d046e3c0c71c8f051d9e52b419b85a50a0e00b414e838f1dc652541ba812b1cb50ff624b84a306be1a2411a867d046e0ff47818e3929563b3c19b94ad0b4a141c016829d0dde286c77192ff054e3bec450873b00de4a5c16383650256046472d54ad9d9e0cdc11a8237293615dc77c8507005a1b9c29054ab9c723c0c34482350cfa08dc14d9319005a169477c85090aee3bec57094a98a7e150477f82fb1c29529e773836b1cbd529671b8e2b1c6a0dac1989494a94708dc09592d106ca04b498454a1a6ea024aa4dc235046e297c530802ca8174b4411a8233046e2944a4d802d14c228744fa8a5d014a171ca0589caa93708cc50d89f314be296c05285c71392502e1338eb894c7298450e81191cbe15dc71543fd8f520ff2528c16725a10ff624b84a306be08d4341849d046e39141fe802d05361bbc76f832f25fe3cc452d852914c61fc441243fd892e128c1af949b1dde39143c382370a0e14247918f31007a1cec03783fd1dbe0cbc389935d14a222821feceef0a123cc4037873b0a0e3c8c01e86e5046e0af41fe8f4705f638840a285410126212c528d29712d20b1ca058e6687fb3bbc2848f3100de1cec2838f23007a3804251822d0466127429f870507fa528447f8907270e4d8c2d485310d2e15a42fa86b511c624642e0810b06d60e344fc80d714a15286037873b046e22d484e82c70f62399c1b28f3d293f059c09043fd8a0e3c8c2848f310a7e1d44777806f007a3884186814507f60ff40498e7f1ea2213496f896aa93708d411b829d005a141c28487a91c8a3c8c798803d29363b7c17082e31c423d1c0a2854d00c61cbc382949da7d6024aa4dc32f2933))))) (q (q (q (ReplayFast.packedGroup 6 0x8d4119867d046e265476e829b2632167c7908c911a6e2b840168053057239f46c28199034202443f28512932b172c0318545006208dc2d6809303623d2442686d110be52ec73294a302560e24776400f83223bcc02c94fb1e76003c3cf8f48801f01640c88ef329f6387c79d8e43046e08d42848a63053a00b401780690d1219f4007859f1e42146c76e875d0e42524a28dc54b29360e2a007c0690eba3bcca7d8e43046e08d42848a63053a00b40c880590946125c38f931906b23b7414a832f0efe015473e8e1f2992390c01782330aca146c83981771cca2dac59a899500ba02aca5d8195001d53ee53180690946125c38a94fb0eba0b8c1ac877ca9f701640c887b30f3a3cfaa7bd4f71c3953e61a28eb0a9ef1e7c71148098e2a1284343875d0dfa202440187c6a9eb024c9ba91a8a9e3015473d54ed9cf6083c78854d39dd6152c773543d80c250f48d454c59e7e152c7924a63a60e298aa57d4251d0d526e96b913094c706447798059046a08dc7218e1f1e763bb45318f2126320c22531c061028a00c42b8854b0126213442592df252e4d8c368893f058e534c73241919de6298c02c81910f3a3d22a44c2350466014c1fd82270385298e0c8805914c63c4a9a5cef11dd216ec72c4a63892e128c5318359032201649a582e32962522424e8393053608d411b82af005a05cc4ce5499871e52ba9c8c031006e38f29a5c4970946298c1ac8191046e128c24e812b05c60e3a531c059269653140c8806914c64d2ca768059094612749c8838f07260b8c9908e3505da53c496885e729320d1471d8ea31c620cbc2758d2ca93308cca4d9499065e53cc2778d3318aa09b465654f39d62150475a54f1892e12742795391a9e2125c24e9390a9e352bc02c81731eb33d641d1839f16c93d667ac8b5ea9db1e040344f5987522dd2768cd1107523582735cf371eb216ec7354e3b9c763c3c7868ed100c652ae38981b0a6970644711879d00b14b4e9a580dc9e271e747114737a5320b1a0c8c0690eba0644a6187369c6b00d40188e348e6f01a40c88f5b1de601647218e1f1e4200c439b8edd07161c4c4548443155e06c436980611cca07647764aaf8a821f9c79747378eba53b4394440180a610020c8c0690eba3bcc02c84a3092e0c941ac94ed155e53bc0c88e428e530d1475d4191828a00c411b823526323c8439087e71e5e018c39b872928761d143a480531e9a3bb473e93c901263a64425819126c218ac96947378fce3cbc0a280310eba52ac7a6873700c608d4049884b109e4d84467878f12724b4c1b28e990c560ebc0f982211d7613a478954ab8fce3cbc031814500621d743ff8f4b0e1e1dec2b294aaa9df2004341849d10492abe02c8ef300d21d7424b84a306b253b470f873d05361d7424e84a10d0e200440682e31c52385c21e8ed9155e384aa76c237046a4c6414d8497093a128434387e729de387c39e82e305f2200476c8e131c2e10f427a94ed1c5153be14d8497093a128434394ef0a823cbc39e82e305f2200476c8ee91e1e10f427a94ed1e7153be14d8497093a12843438f210e7a0b8c17c88011db23b9c786843d09ea3caca76c41b09d62aaaa75ce1b0a7e3862a74d4e90a9a153c78e54e99c3a152470c54e78f363c9297cc4a3093a08dc09592f9116d5396426808ea9c716ec72f54e19cd23a0474e894502fe080477881e5081e4bdaa6fc05d00be158c72754dd8f363ccaa6dc7e71e353d6e38f8f5aa9b34bc418454d78b1e535630f851ca9a70d94a5754d18f621e6c79f54c982a6051472054c5829e05147185489827205147155449868a383a9fdc79b1c453d6e2c780989de71ebc02c474d8e9a1d243a28ef28e9b3d6c3a68ef0a5a7018c2984d1d8eba4de242ec2331382271c13589d887fb3be4a668efc80b34fec77f83fd0c5201640178e3900d2128c24b818f1a3a38542a6854f0a8e3be477e8efb00ae01542c783591d9e39d428e94c9055222a4221885d0dd21dfa68ec04b008e3be473a853f0a923bec754823b1a3a396c051823318ea3a240ff8257177d34765288efc98eb08d432581f28c531c143838ef900ae3b3a155c2b906b106ee3a7856280b30ff4017801700324fec77f8e3900d2128c24b82370dfe1c7c390871d1df20d647678f070c52385402c854d18ea180c0dd938712022154420936d1dea0aac049806100be522263aceff1c2a153470a8ecf04660c3c18482272892071c74483dd055222a422192d3040a3aa2314cf071d9e3be424b82330cfa128434380471cea18a4205860d07e231d468e80a1019e2e221fec069298a533477c943b27f63bfc0c7853f07f9533e29f818ea74b08d411b86f72749533638f94cb8b1e1482a64c6210c3e39d41f88f06a98b3bf49fd87ad1dfd52a62b8853d15c14fee11b823527f6531401680690a123bec2838ef90de61c542518497093a1284400880d1e123bd43be835905c652a4771843d155f106c55754c78b3e1dfaa62c0690536125c25183590dea530e38a877ca87708d411b943aa97b396c2dd8f0498af315c77d54899d12512477153fba7f61cf4a4454ad9df616b477e53fb80d24feca445493855e1dfaa44c683093a209a9fdc017003212843438d478eba3b6262bcefd0b5e396a531c58f0f010ff697f8efa832308d424e84a103e607ec110843c831f) (ReplayFast.packedGroup 6 0x2cdc5a6899904ce00b40518b1e94ff38f4721853f1c7d06560078195012202842f54195846a08dc0ca85718dca1b9c016419580d2003c2518235092e08dc0ca802d0de615c417d8c908ae308dc11a8195005a1bcc03485710efd27ce77085bb1ca915c611b8235032a00b4284943b00d2003c048814d00b2128c24b849d06b20b842b88a7f1e3627cc1c78f2514b2538a2b8c4a3093a15c42848f2f094612741c78f4914b216ec7324a7f8a12128c24e8b3f071e2964a588a7f0a7e537259fd43b13e7128c24e857194a20e348bc419580d2128c24b829b0dea32420a6c71f0096532a04fd4b91d6102460078091053a2de404f8e4100d206543ae86890cfa167c02c84a3046a125c11b82eb05c20d64a05814d005a1b943bf414d80023c4424b82330942011c0508e7b080652dc1f58c5101a22d8204fc6890cfa003c048829d16f2167c02c84a3046a125c11984a1046e27cc0a682ef05d60b841ac85710a1200b402380a10146100c59f809f0a922a0473b8b35163a06645b0409f9e423b74197809e8ae31ec47908edd1e5e15c401e832f0e264d7429e8ef3a5ae4d8a69bc5430a923c6a4f9c00f012201641778ef2832b01644f981951c861e563cd8e46832b0164007809113e60b843ca92f1032a524c56141958d12016400780910cfa0a745bc859f13e6125c25182e106b21e5497881948f2b3cfc3cd8f3a832b1e540ca85711a6e14f42a48f2e832b065478d5493865e16b4770540b9c820cbc0004a81950238f24f9c09105de003a4bbc19d0af9064627784eb1d59024604881912931088ea49949483230244968809112ee125c251822306b2003c02c89f320e63ad4561819093e7024402c800f0446125c251835912ee1a2433e859f13e641cc561c6890d0619f43438e3f065e46524f9c0a1281506465bc80a513e502464bb84a304460244007805900d212741c68ac3032252c47fa8a1d00760cbca4d9409114a22a443088ff295216a4a5354a98e3e012c2908565297639840258a5aa93739941b58eec943b3b341b58e5483230164561849d09460e344bb849704460d640c886ef149e0cbc97f8ed48323024402c8ac3029a1274251838d12ee003c34482350cfa08dc5bc859f03222874016549381422d7a5bcc235046e141c025802c95871274251838d12ee024400780591c7e38dc715814106d6287452dd43b25fd2876344867d0096167c0508b790b8e2dda4bbc09114b6287424e84a314b60e343448ac3092e088c1ac8091001e016433e89772936167c531857129260cbc69b549b893a128c1c68977046a08dc025943b005a1bd453d878f2961524e2d78e5492ef08d411b853d14c6012ca1d802d0dea1e3ca588a4f065e25da52dcac3092e128c11183590122003c02c80690d1219f4a499499293652a42cf8a5b0a862eae29e8f2094b705341198a5b01422cfe5d58b3f01ae2d9a52dc235046e296c01654a9846a08dc025802d2952296e1a28a5b065e3a8aa54c4970942150c4938edd0c3e18841978f4b1cfa102c1f88a52a93701a43ae84970946088c1ac94c2a933128c24e9498a927149c3d88e43132a1e52779c7b11c852b0e24b84a304460d6403486890cfa141c37286f3298d2a061978ed284470244007805900d21a242518235093a19f411b829b263201242cf943b005a0644111838d143a2a048bc94b095032a042b88a638b5e397a50ec5af1c55088e0488237046a4c64344867d0b3e0a6c0078049005a064402c82231c7a14f41a28e30844708dc11a829b009200b498c94a925a20bdc7588497046612742798f0d09d228c44ff80a504ce21720c8c509001e125c119849d1c7e3c6c2b88a0514723ad411d826704d639e44f08ac3044613ca048c00f046a08dc0c88f2d0a1202444fac29b009200b2048c09113ea3ae2048ce4100b24b4473181330121064672080590322052475c41918322003c11a82371d7227d498c8a631e3927d6720800f00b2128c11a8497046608dc1ac8001065e272e05080a513e600b450e89f504ce272a4f9c233143627cc13389c899230d643bf4a6385f63cec29f834483234b44048ceeb1c82003c02c84a3046a125c24e8237071a398c1b5899d133200b4024835900020cbc5af400f8946127411b8191001e298c7968c911e7e02441c7812b0b76398a048c19114c638740078f2d00c62dac02c94c91c823bcc0488235046e0a74a498001065e0bb478894b5293600b42838f1d0a8252aaa4dc063293601542a08f1ca96b3c4473d94ed0a3314644ab549b865e024c0d8884d0e264c2c78e895729e1524e02c81911de6003c171809099233244034875d00b23bcc0c8800f01221cf43c78a631c3a3cb40318b6b09461274a49838d296a3baaa49c06900b23bcc0c8800f012236162518497132a0b8c1ac4c918322003c5318f2d1c3a0164779809100d2128c11a8497046e15044ca8f1d26320d623cac7951c7d2dae11a82371c6a4c649c84adf88ea0c12531c7b300b1265638a92cc8f2b16b472345138d12128c341849d0cfa1a1c11b838f0f2906562d68f2481231a2411a82330cfa08dc7218e1f1e763cbc01894c90a8a140403185cb01220cbc76e829b2632167c7908c9115be2b84063802d00a639f40ca884d0125065696f8839032a144a048ce431c3e3cec79794c90b96018c2a280310d12)) (q (ReplayFast.packedGroup 6 0x88e2848f230a7a3cc20f7d4c1046a08dc2a2854b1e623c8c0419318835f3244733412b8b5a3d3a005c0bf035e399c005822302563bba005c00b0db638842e286890cfa02fc2d1854b03dd088e00586db1c42051c0d78e670b8a02fc28d8f4704460bd4034422380c20afc03e807905f2088a28dc6db1c42051c01880610126213496f800b0b8a1a2433e80bf0b4616a40f7c3871e45002e36d8e210062051c0d78e01045a3b7c0058f470a9e07bc77780610f32024c9f990ca83df06bc73380bf025701ec034837f0255002e76f851b1e46530438c85070db638842e286890cfa02fc2d1868309421a1c2a281ef0a42002c798927d0022005c3a0932d0c3e25c228dc6db1c4200c40a3854b0a3644c4781890105d22154777806101251b6e0d78e67017e08dc038878500d1189e11a823713e906be0d78e210b6216bc7a788371e6106be05f81af0c4e003c0418c908c4f1b6c68d8f15035e00c405f8235046607bc16e82e90da63b7c7a3884d0e0e4b7c98582a922624db49a383dd1e463d4473f80550c4e072a68dc2e5035d32462d78f309067203478a46db8b623d3a0d7c0bf0b623d3c0f786d326ea06ba0f7c5c50d1219f42d185450a9e152c7988f471e461c64290800b0022195c82341af815604d402e8eef10663a6c14b80310da62134425844325be4c2c08d895306d63c0c6488877279e1b6c39c8f47107207bc0bf88031cfe3c540d782f51dbd06be2e286890cfa02fc2d1913126da3c8c0d780550a4132462e286890cfa02fc2d184190586109478a81ef10063d1c2d48f23070e410c76f4b638a8a153c79894251e8d20ce2d88f4f0b5e506479841d7a60a1b4a08dc29710ce4a5c16382c502361b6c0eb8832969719749e64b3b825a049a543c545296504ae11b807b02552a065ad8267168d297677e8f3f23523baa52cc2052879294677f85471df528860a680771cbe14fc73049f9919e0dba4e5c9d5133b099c51648cf8b6220262d78f3286df1a24341867d0d0e398c98885ad1cc10d3611a82330699088e7778e9b1e623c5479e873b0a8a4dda048c00f0122382403d8e1300f238341b7880905f2385c20c8e071c2a088c7108333092e128c1af84a1093a10ec02c8b63023e34341d184f31a45202600780911c1201ec1b782231c42381c03e8e1b1c2601e47068e11060a0a9c450929711be10944018e2884473854789836f001e0244704805910121d7439e87151c2a1e3c966832500f2383403e8e1b00f6384c70b89131162233c20c84a1093a10ec1198365023e0ebc59d8223169d202600f80210e7a20224cbc01f00421284343873d1a8d0dbe70a87af1c3d088e1358e0e8123003c0488e1b0102383470a80831c260dac24e810b09460e3411141958e8e45e2048c99d032a38544cb836f1c461d241b285270a02381c0558059001e004425184970942272c16f82e31c3e024439394cd28aa500c1af8621080e0af2048c5271c3253ac04849cb801e01fc7068e071c2a016c00886890946125c33e84a106b23844197803b1396382c4fc8e17061e50d470c8807132a389c2028e210b4a0fb42bb8d1a93f308d4119822705da071470f86030c4253ac8728e18939700ec197829502fe20cc450940912ae387c1768e16933b16bc70e4997801e0654166800f032a01fc7068223821601640b98e0f04ae2d320cac5270216385400784a3093a384c1c6808506d6381c02c823302e6383c59b8b4d0476099c705821d163d02468bc8fd91c41016602c800f012238e40a181311c2a01c472d4091829e052409e8e0700e238aa02cc00f1d5238c409981451ca201c4707400f80d2003c048814d00b2128c24b8233093a0654111835905620abc156877705360b8417d82f728764e9437e8509133a13cc4e58997013d272e11a8237068a26a454b8abd1d5a029422789dc933b01a40078091029a125c251822306b20abca1d82b105364e940ca87770dfa142417b82fb00b2127427989f9075a2af2111c19500d2003c048814d00b208d424e823704460a6c390804905c20bec15e802d0a12267494589cb13f329fc0a4809e93972af41d38a5c933b1424a1d814d046a08dc4ce89cb013e26a24e5c4a3093a059c728838d2516027c753836b1da126762518233093a4a2c4cbc99702ce179c1c6917929622a1c4fc826d1441265e119898b132209ac4d34223832a01a4007809100b2125c119849d133a29641a281490446265c19789cb14a2011c0518e7304762ccc58c827109f22cf2528c00f0122029c33385ee93970cbc0b380a11caa50ec97f8ac30a7e3b744ca85bb1dc1265e11a8233046e272c11a8233046e264c5a58b35132e00b413380a31639088e02c81490aca01a40078091029a3b4c5408a510076128c24e8e5f2976219445494091e420bbc1c68ee706d6088a52cc069001e02440a68eb100b2003c0488195133a159401e8ea3065e0e2c45288612976296259fc0430e263bcc1c54a5994a239424cece310122003c02c8345167e29647158c91027a2672648c00f01220d1459f8a591c5601a4050943b22f24bfc72385bb1c7d2cfe034800f01220534251849d19220e4c1c792f9167d3246034800f01220534251849d14a21f9c1c68b3f85de29fa4cec00f0122016424b849d14b238ac4ce836b1c6e0bac2798f58933b08d41198237133a) (q (ReplayFast.packedGroup 6 0x39fc034801106990f8e0578f2300d2016c008856683c30b140578f2300d200440058f3d01360f8c0f04567811e52fc0fe851b869a39fa1f1d39b06c605bc393830883c301a402d809b1c423af4102808f109610bc16281cf0216021477780af1e460044722817301560ee408d83751e9e1d1c9e6878f0c561b840f0817f0c1639fa1cbc12d03ae39140988ebc858b53040578f2300d2016c0058f3d00f6020c03a807f1cce3cc47108e9b0a8e3d1c9cd94352806391473f8f51006204bc10082e3258e3b7a12dd297058d088e01886d3015607be08d884a815f53040348011004202bc710854d0a8200dc7a38f31032e02047778e9b03de3b7c40688071e2a3d44104841905b507be03480811d36008400881971dde01f4733805b05ea3c0c41980db86d6082420c814b26ea0b12057c069002201c403b80731cce3cc429f8f4705f63a6c0058f3d0946125c1198237015e39140b680ff06020d6a057cedf1d7a08d424b8233094202bc73f8225038a070c311880d080902be098825700163cf411986d504763c0c0b88b3280d3125c11984a1015e3d1c0f78e4500d2088c06d8f2304b64b4473394c10a9a3884023804905fa39fc76f8ebd1e2a100c11d813107d62ce212dc22325a2036c791822303de39140578f47094608d424b8237298214fc2a68f311c4214243f3802d0c4e0d84733829d1dde128c119849d1e9e0e5c1ba899913ee033c52740db84b638840f780690446036c17e8f15014e07f411b82350a0e00b414e8eef015e3d1c9f3945f178a3d4473f94051d35096e111825b25a2399a12dc237046a141c06d802d053a3bbc11181ef1c8a02bc7a384a3093a042c09789a90a8e3cc43f38f4f072e0dd44cc40db83de391411b823526323b7c01d8223009601547108e7f04b615949688e67015604bc02e8ebd041608ec04780db10c2213a148c8a3268d096e02a8e7f0096388425181ef092e08dc11a931906c23b7c1118e45046612849688e67025e096c3918f5108160fc459c8b6101ae2e1a12dc237046a4c6476f804b1c42015473f81ef1c8a088c24b8233094253547a8840b07e23af40a1823b1671088e0f780691c8a02bc7a3800b1e7a08d411b812d02e205a47108ebd1cce2dac1a280ab00ba151c2a68f311e464c6476f870714b6015473f820b0476023c426885f2616036c154856507e23d4439194d483df02bc7a3800b1e7a128c11a8497046608dc0f7816d02de388475e83450a9a3c8c98c80510b2227d20f7c0af1e8e002c79e81d71e4607bc0228e210a9a53020f7c0af1e8e002c79e81ef1e621f9c7a7872b0a12075c7918705046a08cc11b943b01fe065c01688b7064a3bbc14d8e671dbe019c1ba8043044507be0578f4703de53020ebc05103ad07be0058f3d0a8e14fc7108f23008a075e2c8938c8257128c24b8233046e0404082804f06b502be0058f3d260e02bc7988e210256002c79e80af1c424c1c79880631c8a01a41748eef0e76096c9688e6703de04bc95081d684b701a41748eef00163cf49838f3102d23af41a281ef80163cf473381ef015e38820f7c06f1c8a08d411b8b6b0a8204bc7919435101a4c640d7cedf1cfe3c54107808f109a212c985929726da1d6c7a887ff1ea904ae9cd8f230a825302057c4a3092e08cc11b82fb0602003c1ad816d008a03fa005c12b1cce3244057800b1c8a01440d7807714b506be0058e45015e0144283812b1cce07bc76f8e01045a388401a813b00ba06bc0cb8eef04b63c541488093109a212c98b930b252e3d1c9b6875b1ea21ff47aa429184b63c5405785070016391402881af032e3bbc710812b1cce017409d81ef1dbe00d42a78b631e8e3a6c38c860b041239fc089808e84b7388412d854f101a3d1a12dc0af0a0e002c7228051035e065c7778e2104b604ac733805d027607bc76f80351c0208b4049931705fe3d1a0d7c12b035d096e09581ef001639142e284a3092e0d6c0bc851a832f08d411b829d010600b2057c1ef1dbe3c8c389804309fe171433e86890b3a04ac733829500163914700822d046608dc4b8812d14b238842a5805d01261cdc426884f064a4b7c985889d020e4f049c382a9009a15b42b384b11cfe181c1f1819d0342065c41c80af02f23af41cc9313067e096c45c82910d86239a52cc4a3092e08cc11b804502d627d61ad810692e3171433e86890b3a3c8c0958e6703de3b7c0058e450a364e3419280451c4204ec2a5805d0e6f1c4c02186dba6e24d72095c6db0255088e39b935c8257088c781800b1c8a05840958785870a049a095c12b1e611b6e0058e450b8a088c78181610a3608dc03e83b10241088e0f78edf001639142e284a3046a125c11b839906b6088c28d812d02be388475e80350db601f43c2802d053a3bbc1a28b6320e63a6c52c8f4e8f0b07bc0058e450b8a128c24b839906b6146c0af8e211d7a0144791854b06891b6e0f7800b1c8a1714251849707320d6c28d815f1c423af479885450689146e34482330cfa08dc08280ff00a21672111c2330cfa08dc00c9487020d07bea6081ef1dde088c02d851b1c4215142a7854b16c63cc47a38f231d3601f4a1a8e671cfe04ec01982f9297e044c78a451b844601dc798854305f63d1a111c00b1c8a013c14d8235046e4c64111802c83df08d411b94c103de388403a86272632) (ReplayFast.packedGroup 6 0x362479245b9801e016c02c8eff1c863bb47a4803129e90d36007801114a20d345b08f2e869b151c2dc40698236003c008800b069a01a45288a130b723cba034c2d500161d74007807900f6046c02d805900d21c9c71f8ee91d2a00c4049884b252e426c9f08365035e3ce2393c059001e016c08d82d500f601e4005875d069a01a400887270f5e38e2393c00b0eba042c0188093109a212c221929726c2254c3938e8721360d940d78ea128b21d6c74f880b1d1d1c9e39785310d6a14042e2800b0eba1e1c11689390c5e1c9c84d88df06ca076c0d78e051b12533479547278f5e3b8a034cf2f1c863bb474c80310e7624ec0498f4d109601a40d7434d80161d7400782d500f201ec08d893d0e4e0d347978eed1d3224ec0d78f4c869b046c16a893d001e016c008805911f622d42218093012e4e44018803303fa0d3471648fb82360b5449e872700161d74007807900f606bc47d8ee91d2a4f8479c48fb801e0b5403c807b00b6016447d80310126212c9b089670f623bac74b893b1e89259e74489391e111c9e007807900f6016c1b289671e5e3ba4393909a92cf003c02d805912ce390c77680310e764c224b3c00f00b601644b38727213626a63d88ee28e4f003c02d8059116a110c049809700621c9a4b3ce411dd600c4a50909a927b2a1c79d85471e5923ee7218e2f1c6e392c2a3893a85ab046c16a8f2f0f5e3bea3a6d2a1059a2dda2dcc54f1e5a15344678f1a85ab0b5408d800f00b6004402c88fb0a8e2d8c03f85b90062024c425844326c2254c49e8e5b0e9a1e6c734474d80fe393c72d87870f621d3249ec00f00fe16bc2dd874d0f5e3a223a6c05b00161c8400f893912ce26a415f874d00163c7479f8f450eba24f4a2c8f4293530044010800b299a3c94795875d0fd64de22dcc72f0a8e002c1168df71c5626a4426884b25be4d8429885b50b7216bc72094cd27224f9471e4b63801e00440058b63272200c471585af299a39025b1c49d09460e34043800f010a1cbc2a3805b00b2002c34486830cfa1a1c049884b252e4d84298862b16c6396c72c91a911be4c44207875d03ea2dac0d78e6c96d7024c42592970eb6088472e4b638a8e1cbc007805b00b2024c42593610a6218ac94b849d09460e340438085001616ec5b18f051dc61d7446f840f035e07d4784875b04423bd25b1c00b0d06127484e934b0eba06bc4124ac38e0a4d8a47dc00f00b6004402c800b1dfe390c732803116c2024c425929711f63a6403f8eed14b31cec49f48fb9cca003c08d8087039e021400585bb1e921d243ae935285ab046c007805b00b2002c251849d1c6a2944049884d261623ec16a82cd071923ee7978efb158623d476a42d5801e021c18482d500b6002c08d8a5111f629644f98a0f27e61e5252cd179001523ee007808706120b5403f805900b638d4005811b14a2024c4259361109a4c2c00f8eff1dba390c7328e99071606c42dd89391e421c447a48f4d11f63d2a528d37d001e00445288a590a8e2d8650985451e752966797854f0a9a3cb478d8f5b29b9284e2a38541299a3c82507d4bd1df5046e00780870106046c18449f79dfe153477c42238e6a46a416383751cb5046e24e800f00fa128c041838d0102016c02c808700160c3408d8195119e088c7828ef91dc6396c77f8e390a9a4c32111c22313ee39a43cd8e6493ef26a4425929713ea25149b98f4893eb3bb44b8c79b1de1088e00588cf2722088c4b8854d1dce3a4ca4489451cee22d422194be92e3088c9c88e431d323bb4a4d89f4844739942a68e5e8237021c0078083061a01f4040805b002201644b88223023639942a78e628237021c00589f70a9e53a474b8e411dd6249c01880ab06d6188408d8e7b109652fa4fbce431d323bb4a4d803113eb02ac08d884b291252fc73e422380fa0204041805b13ea390c74c8e651dda526c11149f580b6020c040807d0f6207be7318e971c823bac4d4803101560dac0f749a9812e1b4c39349719dfe1eb477e48cf8b1e0e1a36ac07b0da9217e02a834c906716c471146c38d863c5a393ce31040a38ba1cbc3971e751b5611b837f02411b0e2dd8e5c8c4f0dbc46785bb1e7d182e305826b04f2284a305c9ff04da2b5a2b6c2330ad915c651889f1050a291a2b6c56d14620a044f8456d84d209d44ff45678b2a4e3228dca0f04d2290a1f1d2d102be0594007439797563cba1b1d38f26ae2c62162c1c50815096e11a82370ae1078611a82370de61bd401641d78b5e39920d7c7450f1d02be374877c80d30d9412d400b80163cf40348011015e3c8ca6081af1cce01f403880791e62388474d85471e8e4e6c38c943528063914a2a8e7f1ea20784018860302fe080476f81a78e220fc40d341af858a3bbca6080af1e4601a402d801100163cf40eb8e9b00e602047108f310a8e3d1c9cd943528063914018812f03c220340d741e1a86a4e6c251849709420bd417c835f080e22b20ebc0af1e4601a4008800b1e7a07840eb8e21006a00c476f8e450e4e0d8a0ebc069013601a40f080af1e4600440058f3d03ae391404e80390a3507860578f2300163cf41cb81cf02160b1477780af1e4601a402d800b1e7a07840eb8e4501563af412b8567013a388404283e31096046c1ba8f4f0e8e2d2c2f7456780163cf40578f2303ae39141198b330476)))) (q (q (ReplayFast.packedGroup 6 0x510474c414f83fa080463a8e988237159444f4097825a04e49688e6481071ca40348087001608cc11b811b0a120a54041802f006e00d401981970f2a053c083862906aa000a041c295023601a40058097010616cc1a680830a12149c0cb805129b516ce034811b012e14242d9819700a2539c77c45b380d2046c14a80970106002c2d986291e7e1e6c77e45b39df23b9c2dc80611df2397c09c85b3012518a638f93dc8b673be4a5886288107002c3ca80bf045a08cc11b801100b6020c03e8107271a1d6c1aa812d299a3b4c0498dfd1dce4c5c72f4097852a046c034800b094608cc24e8237012e16cc008805b00fa0e343ad8595032a159c083812d064a0d5404987371d9e2874314475b9dfa1dfc77545b3812e0a5408d8069001616cc1a6c34d1dd601843ad434d894612740ca834d07191d6e398875a8eff398c09c94a112891d6e00584a3093a0654a51838c8b67025c14a811b0a1201a404385b31dc63bf4030875b009e0c223adc00b0b2a08d411982370ace00b4083812d05360c9439b8ece8b6716e4a5885b300ba18a4393c139012518a64259297213627d22dcc10b0b671e6c2dc4097852a046c03480970b6604b404192d11cb604dc75445b38862020c09c87268863020c3f341d98272398a04bc069023614240cb804f009a020c14a800b012e39d47398e7b0f36165474081d91c9a017439b83250f01025e08d80690e0a020c14a8097109a212c96f930b252e10bc9c387e7010614240cb804f0e0a16cc0268087094608cc24e8629072610dc187846908621d6c76782a903422f2a3adc74f29be020c3cd94e10c564baa393c6290b721e6c72d4629821616e43cd834d1df9025e3a780830126025c02e820b29be07642dc879b1d5116e634486830cfa1a1c988834d1e7d0a563d882948b673a140ce82a8852b16cc3148069009e3b3c0288ef9052a00442dc804d1cea031477a8ea90416025c42692df12d6202c78345b9825a054c09d938b1cb516ce03482950b661d6c08d8509032e1c9c2dc475b801608cc11b812d02a603fc3ad92d7108116e62dc80928e4f002c42692df0f6221022dcc061135116ce08d8509032e01a4043800b046608dc1fdc10706aa0c2214ac06900161ec4393414f9da639dc3908355057a0fec186411b80d2002c08d85b3029e00bc01b803500660a542cd94f8852b08cc11b810706aa3b4c739871f0c4214920a7c087001608cc11b814f0f620a5409681010ace03fc40a832506aa24042dc8002852b1ec40a7800b0efe018c049884d25be0a5440ac56515861e5214ac0630126213498592df001602fc1198237020e0c941aa88f5052a0004a668ed28eff002c11982371e5a16542b38163020e3984192835500ba3b5404988a311e9053e005875d002201340a7877f0aca03bc40a92df15861ec43ca414f809e01340288011017e1a24341867d0d0e0c94076881525be4c2c47a91951da60a540a78ea2902b205411a884d120a024c04a8139029e07f475a872f0a6218ac96881f31c9a08047274815846e018c030805d1dd239841c481208eff013c0268051017e08cc082812d0efe2134049809700c6018402f81fd1e3639e476a8ee91d2a1c14062949f1e1d1dfe005930b102a39dc769870705521dfc1f8871d1e51205696f8705052a39e476a80c512d63c3c4058f36852b1c1427f822d00c61cbc049884b26c214c447d8813102a37e414a89468b67002c11982371df6018c2d987270126213422192df2616254c3ad8841020e18a49d848418aca16542cd8efd269e3be23adc00b064a0d5447a8ece8e4f08cc11b87268b67018c0058233046e04b42d9802f006e04042cd8ef88b6704b40058233046e16cc080856701fe15942cd8efd064a0d5477c934f1d9e24042dcc84111e916ce096872f1bf602fc116823300a2013c3148ef91d9e16cc082832511ea2284454936111fe14c49b185570d6a17349f245b3801616542ec8efc823701a4005811b025a16e477d8f0500c61d6c01785b28eb73c142b394ac8b671cbc6fd80bf001608b41198051009e3be476785ad1dfa1654082832511ea2284454936111fe14c42db85b327c916e6096800b0d121a0c33e86870272054c3cd93111e7e159c00892d0823701a408d875b29ba02fc005822d046608dc031872f0126213442592df26164d84298879b1c0624e447d8f250b72166c47a893b864a041a47dc6b50e0a1ec447d93629273380c35a80bf045a01440278f251dc21c149e087b111f7155c9e847958b2a166c78e475b801600bc01b80350f3616e611982371e4a16e4770411b823601a4782875b141d1c9e01787268eb701eca56834d82c64b4208dc069094612741c7811b1df63c142dd834d1cb51c9e01b80351df23b3c2dcc59b0a270d54083434da95a0b560b181268237046c0308069017e08b43cd8e0305aa0044017804f01263b8498b851285ab1e6c7018061017e002c1168233046e53442ca8567020e058c1aa8e691dc200d498b8092823725c47714069801e0b5403d8069023627d4771411b801e0b5403d80690016046c1a685b90e4e00c43ca8e388e4f003c02d80590126212c94b909b0f12003c02d873100b2024c425929710ee4d8442684a3093a01ec1c7807902160044043800b045a3ccc74e8e030a0214c435a862f03b6049c0bd85c5299a) (q (ReplayFast.packedGroup 6 0x2c29180690162509407740b1801600dc0588f1d1cbe16c479240ef8a1200bc0cb80c50006002c29180ef29a65314a1e811b0a9616c472f411b9d2e081475c40ef80161424017819700d2021c119823701dd000e062802f001601a425182350466127411b8177299a02c40018509032e4c841c68345032a52c453d802d00b6020408d85950ace041c096832506aa111208dc49d09460e34a588a7914fa0164049884d10964a5c433879d0d121a0c33e86871c8e3bc498891b91d39000e0058069005e05dc05894cd0006031438a8f1b03b2003c02c805b0126213442592df252e076c03d8ee923523ccc3ae873d0f1e0d943bd811b058d076e34180030cfa1a24343800b00d200bc0bb94cd1e36076471f80c501620164007805b01262134985838b232a212c94b83fd1e66088c1718ee883b3002c11982370b2a159c0b18107025a39841aa805d03b23b520bbc0c5000605dc3d98f2c83b300d4049884d25be08cc11b873705664f020bbc177005e01a40058509032e50cc0ec81e125a204b40f794f90a12065c11b8235005a0a6c0ed8233006e024c42692df29461b449b18565020e0c9439b85cb0001076e0ed8ee683df018402f94ae83c31424017819703c2018402e8e5883c31274284802f032e128c1c680c5046e08d40ec802d053607840bb8069001650cc3a0878f03dd076e11982371d9a076c159873683b305dc034800b286614240178197018a128c119849d046e016c040807d03b20e3411694b103de0d5417c81070aca0d3401b8093109a212c96f929726c6297436882c71cb216c4778434d9d263b9c7928f0d0e6a4dda116c74122f107be0ec81ef0f3e3c7452e8037294107be11982371dc23c9401a873701260c94426810725be4f0a0edcecd1dce00d4a5293c082ef00bc0628003001e01640bb805b00423cb40cb808100fa07ba0bbc7b30189000e0348003006200cc0bb9391286a38b20bbc00b000600d401b81770a463b4a0bbc00b00d200bc0018033006e018c38a82350466127411b829b06aa0af417182f9020e03fc2cd8795025a39dc7738f0d0e7616bc9bb8e5f1d2601e4758928b005a084410e885c816300d401b8233046e53349c88ed30b2a144a001c063005e002c119823702ee000c05894cd0b2a159c0b18107025a0c941aa89f30e6e2102058c00302ee149c062802f00d202c431382e3053a02fc11a823700f64e2c016812d0a0e076c031809310964d8442692df045a3cfc6ff8f1d00021ccc9e087130a62155c2db93d083b716b41a28ec0816302fc0318501094608b424e838f07f60dbc0859499024e01e40968093109a212c427929726c222741a68a5d0a6216b42d58e031de23a7414b823d11be0814317836906ce107c0ed81dd016220e21b7c52706de27e43148eea800705dc062800b00d21c543ae873d0ef61df42ca832506aa000c005859b0b2a1cf43ae80630f1e0d942dc838903b21cdc5318f1c83b3054c0ec45b98016166c2ca856500c616e40a98eeb0f2a08f495f93c08b73018c049873710963b9c94b823c8007018c043800302a6024c42592970b5e1e3c72a8365071208f476644459d621cdc751442f80424e021fec73d0eba128c24e8d8526a90fee399873b1de105de03180590126212c94b800f018a01a4043800b068a265c1fe83fb0a4e01640078177085e1d341b743fd801601a40078997068a018c02c809310964a5c062802f299a0ff4217806301260b8c4f9884d2616149c1768e3b26da201c735442f8a4e4d2ca58823c87fb018c02c809310964a5c00783fb80f60d3676091a91d4d0316062800a831f4d8c96b935c818b00bc0628efb031e15042a283fc818b063c062807d01023a24284802f032e3b8c03080690e82002c11a8233132e3c1411188b508860d3402c8e390062023ca5f81fd1cea071432b93cc869b14240cb8087046608dca198ef90a963bf4077c595020e20341aa8304818b1424017819700d2002c11a8237001e00b40f094331df2031407742b38aca24ea077cee3093a128499694251e12111474484251559031638a854b1dfa16543bd402f8022003c028802f1df20acc0c7802f8022003c027804d00a200bc034800b069a16e41fd842f01de0bb406280630d862054420880913e52106a718f24902b0044007804d1d0216ec72648098082083c9ec88a8818b3c6c73c8ed51cc23c3c3898139018903be008800f25a203b4077878100151dfe1428279177d1d6e1368bc8885f004400780510b661654217878087f701a4008800f00161c541fd45b98b7201a21fdc75d07f518a603082bf0272024c42592972352202452e45b98022003c0278087012d10be076842e8b6716cc2a0854b1e5916ce78d85451e3910be2ca85ea87f71dec07d877c869b053c03440418e26010214ac2951642066c59c42958342067458c414f80224c1a04bc80d0609020e450842f03c901a6043800b00d2020c29189f7012e151c2a7854d29d21e5478d814f0022013ca6c414f8a12002c1198237032e159c0838ee702c60c941aa87311cbe3b4c49f8035253223d204bc08300d2002c29189f7010e08cc11b8f210a82152c7978f3b0a12165404b819707f5025e2a08f2f006e128c24e8011009a025c5578e7d1e924be4732839300ba053c047943d10963bb4217874f25d610dc2b1862b081e) (ReplayFast.packedGroup 6 0x128c4fb4a798bb2056a531cc3703ba2fa252ec49f092a101252dcc191b72074c6704a518ee23512328c3d30faa1942044c7f1011128861e8802c943b130c95592c307a61bf247dc47711f5284e41a84d52871107e1bb841f04b9283e355825493f3077413047f989c21fe43fb89f7a586405c25249f5821e33824f9c4cf099633824d4c3a1074e34524b5c4cd12d5265e087902e92ef19646ea4971a6863f9c8a68135205102de05b93a1256d25ae2658d5c92d313849774967894a4b0c18f86fc92bb049c81489578222043c6634945a52213c249fc7c10df924f608786b904c507060e0825492771e3437e493981a617341fb4937905a366a436c77510d923ee44f8d9a915b1adc13148a3821a074412e489f905a3602313c4c50c4d22760ee86b704c11fd63508fc685b31bf43f682d908791fb63f687f50df921b6069833e90cf1314941485d855a0c3a089c06b0225215e01f92c681b7018406d484f896e215a1ffc03b07fd2106035895c906701849bb4535802614d22d3c7230b4d046e137811a81df1c44077481f89be518240ac4b512ed204e13f948a8f731adca48479f806652fa3cac4c525591d3625991268e73130c9494737807e255a399c03b22611ca602893f680cf019c4b446c5902624da361c8130f711a261019404859f0ec4167466f896e16e2110c4bb0441191e02193c0847b01bc11e435180e60d42272c4b909c918a626386c48c4f1aa482042518982094202bc0571159145e26d93370a2e2092167c4e10f1a0b3c96445b98d3e4eb22dbc3870a460d622d9c699033612ec12245b185964e9a0fcc6bd03f116ae25583a709e1169e28e86ab2359166e34d8fc685671a7c159459781e2515a2c3c0f31205159e3f9843e8a274cc4130448f893612441df835a88cb098c211815a888b131412844118d6e074c13043fd8756252a1fdc4dd08c90f8e24f8493055a0d6a1b3c38f072602cc93142238986088a164c4c308ee0ab4111d0c925250886350824683b30d1426d84e11ac233945cf83671b8a20d4449888703b21a3435386a50591076626d83671b8a1af436785c519ca13846b08345106a225c42288c710de224c44386b9024e2e7c08684df1b3a132424e8491044605640ad8789017e170481985c306fa0dec12985550cda207c2438c85206e091420d93c920560764110864703e90e5e0ac886b10da4a3c487866f04c50dbe02a8383124d0da6355825286cf0d1426d8ce509c235845cf810d0d82049c2eb834d8bde40ba164cdc7190a36fc25d82b381a2091a116c6b9104a20842648787249a098a114c7ef2859088e11183a3074a2e7a111d2cf1ac107be24684cb03b613c20f0c4cb07360c4c278848f03b710441bb41d9868a40620cbc5870b2e1a2a0c7c061213505de96f930b0b4d053e0218713270d05060398181043207da08dc26704e62d1a077c3f10551031638f94d681631fc43a5409f88320b22034c71300860312001c00300d201dc0bb8a5a812303d43bd4065814e08a4183400380063854048800b046608dc04f8e1f00ca38440278355020e26542ca94f680cb01a4001809f1c3e4c84001800b00d202c404f8e1f01de387470a80911c1201944ca883280cb509470680650016148c70c80430e26142419280ed26ba065c4508e13252e25a48d487391c4638a44cb932c81df50947068e150122125c24e84a1264216544038e091c1e20343c092931c4e095c27c8e1709de0fb4665409f8162027c00180910016148c70c8e1500d21424119823729d216540b18e0901de065c0838e13064a0d5484e8e11115e010c98588f481df000c70a80ef00d102c604f80030122002c2918e1500d202c470f94e90ace03be00887e727f502c60488509029e065c08d8096813f000ca2440698006002c0c780690122148ca75944880d3063c0058069013e003c29180b1068a3ad475c85af07c63942058cd371e5a14fc78e409f80d2063c04f80b10f623cb2058c18f00d201c40588e630a860762058c18f00d2027c24e8075094601c41c6807300b605dc0058233046e076c058809b00b2050429180ff0202046c78e83250aca000438280ee83b71404005853f0a863c747758e970e3e4d9c2918297213a188472088af234239ea058c09b25422dda04fc07118ad01a60bb818f29de002c251849d029a01a4058800f00ea01c41c681db013e3beca678ef8813f01cc03a809f1dd238fc75a8e9503231cc40c841db80e228840ecc3451ca1027e039807503b2027c753836b01362dda0ecc72f068a14fc53f8ee703223a4a0c7d4ef0006002c77f8e1f1e5e05dc0c7806901623aec0078e4300ea01c40398eed1cca3a640ebc73b032302ac12b8868831f53bc79780031c3e002c79d818f001e148c1cb8728831f01c40eb417780220114007411b846608dc1aa80fe81df010c0c740c592d60fc4940406982da159a017c0430e264d72001c00b000600bc03480c50d0612744008828818b1c543ae8997001e1dec29185950b6502c6096856700b100be03480c50a1200bc0cb80b1001e01f4005849d09460e3411694b100b2021c24b849d101a13d40b9819116e902c601780c5001602c409681530272159c731807d25a102c6284802f032e01a40438235046e02c403e802d0536025a058c00b0a1200bc0cb8069094612741c6822d005e))) (q (ReplayFast.packedGroup 6 0x4aa3ddc73f0ff225ac05b805919da2b5c6d284d30f761e1c1c4810f0d72176449e8893112e221c42285c10aae372c4468c8d09764aa4728818d1a6e17823ddc12d016e016470d831b072601ec9c592b680b311dc02c473989a6387449e40598ff21cfc56b80b7063625ac0968e1b25920e343c3810b19da1eec03c86b90bb21ce46d284d3127a224c44b8887108a17042ab8dcb111a323447982210bc202fc02c4e1d912e21bc53c4e1b876202da53cc10f14f1258629f8fbc8e7f11cc39f48f38022006c26182bb06b60d643bc81008f770c6c261812325a24e2c01383590576178239fc53b016d1ce61e7843a816f11dc05b472592fe206a36ac07303e10b2624f8358816f1fe436a84c30e4a0b2416884f31ace2b4c56b812d19da02dc0868e5111e51c9615682c9098613cc6b38725061e1d0c97b807b19da04341d290288e4b130c2798da5055a0b246b3812d00ea1ce46128ced016e04340e890190e4a07c239cc2c900ea258426184f31b4a359c0968ced016e043481b902b083a087c80c42c9898613cc5698ad7055a0c1418382c91b4a0f3c21e843b0e72100c39f872500e61eec38b8047005a1bf411b8df68593130c27982c91acd386602280a685930ab4183812d1b8a0e942f191472272453420d85f122ae1ff41648a5d0b2a4ada36ac4770da9382e295868a8dab0ef43fc8d6719da382c0868ad315ae04b470c88f30daa394270cc7b51acd382e3fc83bd1ace33b470487b58f6a3692704c3cf1b0b1fcc21e4c758ede372a53ec07303ed25ae3fc8dd908e625aa095c12d0826256411b800300b200b43b480fb0255287615d822293eb4cac215496b8ff24a946ec48f3879e1ce42618db90faa23ca4b0c075273923ce6fb86fd0fda0b4c21e47f989c61fe22f0c4e10bc1228e07b83589053074421441c18d5207023fcc3ad08ee056441484e10ff2104c3f9868310491fe60e684e1103e451c3fc88251046459c35f8385070207d4815913b219e10944fa482990520f3c26f87f32776209421e86830e9229f2414c159039a2ddc40fc44d105a36f23fcc1cd081a20b48678dbd03a2342a3e8c9610fa11e5661d8d771a16228c6de472587a20604201448787a210121a6c7fb1051078624384f0837b1f6c0de840882b3078423c882d025a13840ac83cf0e4a1fcc653843f03d6342c267893d021e224c3ca841325a239420acc82d025a0d340ac85d91aa242646f787810bda1dcc8bf4159869a06dc262882d1b7a132c0f08a0f1bde342c49e810f0aae173435c83ad112e21bc42281590b8202fc3c382550cee51c21a6c82d1b7a132c653834d0f2a224c70447959aa2221c2cd8e06869b20b465384ad1b7a132c0f084e108f204b44ac85d9075a342c49e86b9021e224c2328887010e1fe4115865f03f601e41a645e18f1a1e2c50e41e188f220b40f083cf1aee137c40f87f3074213346fa843d057e342c08688ad112e231c1be83978f0e4eea0f0c1e1036e13144b5882d1b7a35dc1d083971aa212ac18985e11a16043420f886b117205643d391dc8bc302fc06982550d5637ba1cbc82d1aee0e840db84c512d611e45078d371bde342c08685e10ed21dec3ae8e0b0fb637cc1cb80bf04aa19dc41384990f29178641681b7098a283c6f78d770742342c08685e11b7a25ac23c8e0b0fb637cc63a80bf02b20e5c435886f0f264a3c46188f306f609741be84871b0931d62628c75253d382e156948498eb127c3cac2ad080507860968c75078a20b44b58ca71aee31d46a88313074212b41178dbd1a163aac0868795083e078444b42b58fb20ad42044c75905a35dc65384ad18ea02fc6538d0b0f2a224c44382470d36381e3328df298eb25ac4168ca7095a31d43fc8885251e382263ac4c3105a35dc1d08ca7095a2c5c5898479025a34dc685810d18ea4a7c3ca8893110e0acc6f7877704520ab495b840908061f5424c86fd104a208c3a386bf0f0a40b47058df498eb130c24f8403068631d23fcc18d037a091434d8df28f2b22b432f8df48e4b0f3c11984c509ba06dc22f84030f2a1c9458b87f91c0d385e2ec8e1693f3353435b89f89c2f24f40878d22872f178434b8396883f4a3c086841f0ce2098a70ac10f07f9384e0678fe69c2317641fe4e0d8bb20562705c5291bcd382649e8d0a96ef04b45bb4e07859610f2702c8ed1c074a3c49e4e01899e24f26ffc2a3081137f61508a209bf7073c21f4df98d1a4a8a6fbc31f094936e626182bb0fb2101220fc231251e230c20f88d0941f03f45074d89989a04346354d85883213c26a3c52922e534de15d87d90811348e95e88969a371da440d45bf8b7e14a4339863c9297174c4a54c919a2a1fd46354b7596ea34a22dfc5d30a5216fa63ac1272051315e26a8262986f043c7284959846a0f4495547b5821a0e9426984c30bb21ae43c4883508ca284c44b8087062221bc463895902b20df405f82bf055a0d8418587690ea21ed21a0c1bf068130661838075061d22b608684d511592eae45e888a83c3226446388ed03c12dde093895720552dd63fa8c8096d706cc0df802c96c7338435c8ce113ea098a5b0c6b9267d24e634e877512712ce60138122955f13342678cc6955b1d741ad4a87a51e20d253fc6df289929f626183cf09be29ee252831f0f1d27e66948d4d13f232da4fbc49f092a) (q (ReplayFast.packedGroup 6 0x32a1f0c7870ed9079e40d8e6907e9078e4ba84b30d424aa41f083ef1a35001e0f3800703c51f862248dbc8f971f2c6cd47cd85360a7418343e1845e12d44438221255202fc1f08e728f9730ec2278dd88edb155c2e685c087e706841f946c587aa10fa161c501058517de235843c8b7301647258cd288af06847ef441f821e33b21a6c4d927dd0cf60678e16862f12048a342c1a3ba2eac2dc40cb819635446858e1d07560b046ec84cf1c2d0b060658d510756342c70e83171c3a329c6a88d0b058211946bb43179c9636f2161c06f232608f2160c3ab096e0c4c08684d51c564a3c461841f115a098c1bd8dbd1bea1ab43c384d70699032e0658c5f189a0eac16082c319020c5c4168e64862f032c73a82c0858711946ff42c198be0eac6268c6b1b1238fa065c33d17a639d419e84571a2a2f4c1d284db196e043402c8d1f1a520f242698a6914ca12ec350822f10221e241ca89f91a9a224c44b8899110e25d442c88c704424aa418a831706f2032c0c982c3058220fc2fb87cd0f961b722fbc81b0eda1b743f085f70d89115e416833d1a66115c6998465876e0b2c23184d70fe63fda22bc33d1a2a32dc1d284d5021a135c2078a6914ca016468f84bb0fe60e543c488251a9a1ab445685d91126225c7168465110e231c422831504424aa41bc85c3019600240c9919311bd0cf619e84e30fea22149478e011cd50cf622b833d19da39747328da4867b21b41db87f5111622f4442928f019e11f419e8e4516c60eac2448948867b1fd44458911019e0164669877107560cf42ec893923c63fec8f0859519f921b626d87f5110a4a3c1ca8b7510da35cc44e8cc6867b033c19e44578fea222c45e8885251e033c7088ced1cba115a708c46309be1a843f98e1105960edc7fb4e1192ae38424d4c9a9111139e6225844f1b4939de1ea85b09c4319946e84b759aba32045ba839d0626033c710433d8ee20eac19e87249ceb0edc9cb48dd876e13ea19ec3ed0679115e4a484891279067e0cf81930d4212d41f7881b0f261e9c22b837902b62374030883886fb1fcc9dd838908790de61be848906f139ce1af831110b11f5e0d094288fa71f5c3e9893a9cdb12cc34d81a1048939a6151876906b52276269889c867b033c3fa88170679399e0ee86b708524cac13043f3a5aa0fca392c6a109761c941104e5799da30940e88da49c8f33b47258da492771e2c49d4e05802207122c9c393071e01ec9c54241803600440814159804e006407f40598b26395c6ec8d0b099e01646a883a7095605642238e0482b3090473381589c0b381427841598b26395c6ec81591876342c26780591aa20e9c2558dbd089a391a72bc46f1cad164e2c9845d0482164c733c4dd059638222c9c4770b25391e2788e4711d9164e72b85930b5720b46d245939cae39ac2d584c51cd2016472b8e5d1cce0904270839503ea3914449890f105a30940e88e4b0bb224e43b880bf21aa372c86c859304a516ae7348e571cce16ac7354e659cca3232735c82d19d939a672b805917a720b469945ab89a63914449928f110e23b43fa8bd3191a11342d54e679cae016409681591a6636946768dc51cba1dc42f18e65191a42643c085f122fd39960678e4a9cc707d48674e57848212f472b4e5f899613c238dc71b0e2e102272ec3ad075634ca683c1d503a2341a211c42304b9396e2aa85a49cb31c743be4e55853e0a741c74e4f82465232726c7210ef90b661e787d90faa0b62725c10f0bb2348c7224e47a51e3916269893c848311dc12043418d5613141a04e43a51e230c12e8377039e0afc21d4e41912a26a609482128483016412089a9025a0f144aec12d12b938a626f942e867f12e419f93b5103526a64d48e291acd38fe1898e2c9c7b101425282a306220cea120c241098a4ff271dc69d0ede206a71cc307061e01d497b4e358846055a714c3a1073a34ca70fcbab067d09061208ca71c5e37fe4168c8c99230afc21e48b98e424b32120cc9100b204b411788b909c6056425689a9129613346ff8d511c3a30ec189824111860f14755914711a211341e38dbd1c3e124471a8e289bff20b445c494b905a35da45cc0591c5e252a19cc07903e1090625b8885117209046ff83389c3f12dc20284070546063470f82409bff06346ff4c919c5e3244711cc8d105a329a648ce2f0f9201640968e23078a32441d291471c6a40a471c80cf1fce4eac0268045210a3e2410781cc9c7334cc71bc82d1aa138d60868ced1c6320b46854e2380b205644a5cdd91ace34cc350839d1b8a04444a5456f8ade191a0aec5e302b921b60678313074a388a272c4b909ca4ed44364e2f897a4ff2716c789142538ae4358e0c9c53382415f83769c4f44fc04a4e238fea388644588bd1291387e5d5833883b7224c44b8859118e076a648cd7718d6345464886a109761dc4392c88f0e4938766a880cf194d0cf644588bd06793066073834f183200b270dc5f50a271adc289455b86360ec41ad42178ab6085a47dc69b11f534de269846492d71a6c25688fb83360912479c07100ea0e32451c5ed22991fe632f8dd48f77066c95a47b589860ae4451473f803200ac0e2412b911a372a02cc05909c211dc3fc805909b6359c67684df0f6902de25d92a880b30f7439f88fb1c3601643fc873f15a62b5c05b87bb05ae) (ReplayFast.packedGroup 6 0x17642f6878124da1e5c93340cd81f24a8c24085ef049e0334185424f80ae0af4390859c819b0274a2f938b049d030e19c84e10186208c1c28381072a10bc68381e70f2a2ddc06684810b4f04b42f785d9148d03360fa8a632031030e19c84e1072a0ec41b2842f1a0e1f7c004c05903ce1e542dc8a51105a2b4456a8d3319da107c6c080c3019a134c35b81dd113a0f2439c8897112a32dc004884511b2210c225842b0b7e256c713873b0bf218f219cc42f1a0e0ce44ab8b392726120409683c5018222340f385a705d20d142f885e3024e291e8338a4720a5169e09683c50182079c59c939309024bcc44684c7101e169c1a285f10bc62cec833905520a6417c20d854d20960b9c7b24b3992ae200409683c501824e4c24092f3111a0d142f885e31672049c829905f09da1e846e88dcb20c214443ae877b0e3e415259cc12d024e04b41a285f10bc6418c3cb905e948f106c82543399a0e04b41e28a47018104860908338948f04b409389571c211f4e523827515ad10be3f9846b167251ec9dd80c10a2a4ef426f83811c1217dc0c382a109260f5c217821d250510be3c6878b03e64a0c0108011085e07243ab87d3101d2ce609693bb0f0a1fcc9de846b1a0e03041e28957098e3914129888d069e2ce42ec85ed20c213b463a8dd89c8b0304683812d078a255c9dd87851c2304b44468e109a0f50c40604a639a0e298a715c82d16251f863f08d9a856b11dc15a4e238892366a70ec12d0f02067c2f685d923fd37fe07b81b5049937de3b7881494a337544168df4886b10d4528481f9cf2207c6c0447ba6b23d7c0a48fa2818311ec0604d89a4461e84910447ba73211ea6b9cde7105a3712694cdf7035d328e009801102450486011801d024124fe4d6893f0d1532462178027024131e63ca8b77905a107a3cac0591b361e546ec45b983ce391c2dc882d0f292ce609689570bda17648294aaf89020c340518bc494a3061c1ed447b88f603065bb80c087b71f0c1ed447b9922136c060946f155e030423d8ca704d2342a23dc0c118f20304648847b09f60edc52883131902136c27b8493073212d440883951a5236246518c4d0d6e13546b98b390792077442c889304c935ce26a87f306ee353621f81cf04c934a623d84fb076e29441898771073209a435080cf067e1f3c3328d02998f0f2465bc4d31ccd324627e80c0939b12cc34d89cc990308bc1188c4c98f3317c1348cb681f31aac0da80f898d707a473b4b7796ee0a0413a8c4c96ef32341348cec967332041348ce0955f334c1348c7894a3331c1348c6a92ff11bca214939898e283a1f9c3c907e503e607c824e926f438c3e5486d833a4ad2414c89511b220a242cc31309622162414c3c9089620a23e5c4b510351f1e36f87211c711efe009802303910f9645d885907ca0cea1bbc893112e216446383c719220dda0cfc19f1bde1dcc6a8419f8ede2942065c7bf1275030606080cb10da067c02c8d9b025a067c6ec8315075a1e5625489f31a16079c49e85ab88922512253c025003e393a18bc1dd21990c561d884e106360b2c1fd87c70fe611ac2fb8441054201e459c8314833f20b464686a100b2360420f8ced15a62b5c270812d033e208c18a8da51a5235cc72243158762138418d82cb07f611ac2fb844109260f5c03c893b2716078e1588358833f1f7c67686b9072a1fcc6ea8da5113a077444b8895108a210c2df8dc4818321b4711886d00b203042d58d80818321b40f180c10922129c49b83ad155e079c4168449072a13c49488938818321b40608d4d1bb103064368d6719da04340f18dd90f2a129c2078515062a37544568893112e221c4ba886f118e088495480c11bb22b545688d6703fa0e940cf83168f2b25fc3e584a7075a2abc0f3882d089225143ca47cb8f9620b44bfcd671bb2309467686a10e9a043469488850a2a4a3c4568dd492ef0eb41d28d6692bb15740d7489f8f2e453a0f1c86d1c46078c44f83ad12b924de41687ca8b57016449b41e78b5636f20f1c05910da36046b3889f019633b4086897f1bb21a846948dff00b2360426a8da50792079c6e881e3112625da0f1c811110e078a4bfcdd90d4220446b38ced09aa01646c085151baa22b444988870e9a078c5bb8c2487e712cc1f94317874a0c5a0f3c6a1102212cc11787cf1cda06844428889111e2344469897f0622079a1f9c3f31cd938462ec85ed205d38069b788ac96ef11a45bb4c3b804a007c090489f90da388c436839900b230ec44f8d9b1bb236f42598aaf089213c447688ef251e221c49c87951cda19646f9489f90da016444f8c3b10da20b46a64dff89022dda6a6cd4d1acd25de45689769a9b33b408686a11a5235346b9c893110e39b47104d4d915a1fe2694cced1b4a134c72b81cd04ba4dbc3a64c3b90da30ec3e5cd771a1601646cd851508d637d4456889316ee221c3e58d1b9cda381a61dc86d00b2227c416831590da359c676810d15aa2b4435084bb081e0e6428a846b277637543c388ad1126225c5bb888712ea21bc4638a1325521d3418a819e97a712fc8c64bab89a23d5a5bad2c3094a0d6c37b87c305621bf23ebc4b31cda4b543eb4b6387ae10f2532c3ad19d927e61d68d809273342c44e8df48f8f0ec416584dd259117fe2ff87c69187029c18246f78dee00ac1ed486da732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c5408b2e9d330f8c9c98b2f174e09c45ad4e978ef60d7a161c29705853a5632f8c269d273ff472c4e8f82c24e7a318c63107893a2630f93f49d0f00c40a3809292c715dc9b1475b8eb6258c626cc4d04e2099c6464c4d99da09f46264e858302195c0e44e818e76019c94c802e9cff0cc49ae4e7d91021a2a0e5c1c528de072a73dc7730ee22eca73cc7050a7e4ec273bc4c1049939d639e874906110b5e26784a9079213c416b88ec9c7f046471f4e7389b62092720c1d1267e112c7204e6b806e1c2c9c34a7b89864aac53d4e698942127421d4e67825a17aa458c067297621844584e65a68a237a002c005011d397601a80929cb31cec9bf4e5780122ef272ad22309da45fa6d4c7f30fe236a2727c4330875391e2ed8dee9c8b0eec27d44f5897a298c27a4e05803a3812716c1dd2221389e29492529c3b246c364485390a61b22708c0b726de0982208c74d26de1042705c4e1104538263a093cc9bd704647164b39967215342a391e698d7118470449719fb625c229ac2330a6927e625689f8983309c460c437189a60dc2409c46918d503be01f80ee8bff12cc40943d987b217fa6c4c4a300061da424b835e9a0f00d4000432780de0c9a0d2c07903490d9e72a836699231d5476c4a1d8e2e287263cc28b138511d613c847498eb12dc1234c57892210fa4fcc4b713f106f623c81bc985b006c00881069833133c2084b77821a315a5bac01b002203fa59dcfab0a7e3eb259cd1eb0a8247d256fd2130a82486a557cfa51f3e14fc7d04a658dbe4bb2531c4990922101252dc023002a040a528c5771fd9291e0c281c492d30a6c4b44a21897a4e12507c6930d2a2d224fcc4bb1a69070626281c082371b0408d4215811a08524bfcb6b250525de256824692d30a7c1ad4967870e147436c87230811257e349868f1ba5046e27e811b0d8213f458d827f1665046e08d826d16310f461e883d31c15255e2628dfd080e101414d8b6a91af0a6c14e830a8f870a6c3e14829905226641cd899290530e9c1d08a4e903b1a4c34a86911939202626189668fef1a4c34a868f19411f4e6d3889d1bad1f0e14e83048f6f221c337477fa25a0cdc8b0475b8efe1d6c3bf8bdf04fe310a3bfc28b0efd1d6e139875a8f6b1c7c28e479589321244205478587a2102a3b6c4df0fee2d8a2fcc4ad095612bc63041358bf204d47f6812f1f2104d609a813b1eb91bde44882608bf340bc7eb81471ec108fe1e7823e8be31bac295428592be30b41428279166516fe34986911b9916e6947933e8b4f13141198593a5862884252447b855a2b7a1b4c0f306d111d613989d4885f1cd49e5441f8d261a443478dea87c71b049c983e304e60a2c5a843e3963609e459243db8d5e18da1ebc77509721eda1c4c6a90c510df623680a50eaa0df21bfce6d26de227216bc4d504620b5a1b8c6b703ba09921a5c49110490b0606b877305810c5626d84bf06950b5e94788d711a209741b8842683071c74a41877a825707ac16b844081831dc440a40598e2a1c744074009818208cc09680090732341c4bb8e5d09c2129c263831b094a04ac02c8959055a4adc3da83e327261f4c2c984750bc21c5460c412b8012341c4bb84e10182397453283150306209441186ad0d7e1e1c1d68da5083e375426981dd04ca225c422876d0255060e4bb84e104663974263831b094a1bdc4fc82cf025a0e642538a650f860f6c011818303164dac50789690bb217b440e878b12762dd429c871d0d161aa41bf8275021e38421bfc41f1bb237443e79064862b00241cc80c1025a137c1bf8977062a39721bfc4c124590df6169830c8673298c52d40cb8dee032a127c4d31051079e26d897e819b00dc40440c389824ff204ecc3b19221bf2004c42f09c20e5406080c3019a0024411878d013a4e4c240824f013a10bc27080090182030c06693930902208c096838903cd027621780090182030c066809d053231e41bf429988d60b2c14c83fa813b10bc27080091046030406180cd025a0e2404e848103cf0ce42f785d9240647848e1841b03cd0ce624084e110460e24253837d08820f5c0f58aaf02461d5c013893a813b10bc270800910460e241ca80c10186033419c846b06fa11041ea807903e5002621784e1072a030406180cd0fd61fbc00493930fa6120423d809d049f2944096824f0bde176420f84ed23c111ee09684e1094e1d5c2f785d9127627dc2c9838f05de11ea04ec0c1018603340049393090210bc2708395025a169c183830d013a46649c583450bde176448191f323fa4fd429f91e88b4f030406180cd00124e4c21784e1025a0b341c4938b02464c0c4138903002619dc12984c71c3a17bc9d944358e420af2004c0590fe61f7c21784e1072a0d9406080c3019a08cc09681e714a200243ca84c7063620b42528ced083e10d41ed81dd00460074091901c86730ce40f3442f818604b4093895706ff04b42f785d920990ce60fa8a632199033626090448187341c217833909c20ec406180cd10460e041c2878b2726120409681e706fe0c042f785d90b4e04dc20f84ed1f5d0dfe096880f1cb217bc2ec85a71b1213b420f40cda72603341bf841f04ea38c21bfc4e1072a29443f7824f825a0d149e685ef0bb214a482c40cd89c20ec4096878506fe209c33b86811002030409680cd033e) (ReplayFast.packedGroup 6 0x199c0158027140900ae2e28ed10056009c51c402b8b8a3b4413389e1004f176c1a240218de61b943b4877b0d4a16740018eb08033008400c8a411dc226f200cc02b0ada00642858507004e2904770898b01fe041c2f38bdc805715b4015402180422902015c6f30dca1df2010c02113b225c426d856d0de61b9401580190a0e009c0e5877d02b21a94366810713e24024860923b131608ec5028a090a220d120acc6f30d7a2702010c9d912e215b40ac80211482262e37986e50efa1af44c586a50d9a27c48bf498b8de61b943be850b0a0e262a010c6f30dca1df40ac84db0056006428585070396030c4db86bd0042262e4d685a513e2002a010c6f30dca1df40ac8021004e1a9436689f120124304091823b20c204c44c549f194c229bc3b98afc93b3030c33089b693831bb44d6878f092e40ea2b6c56d12e33b84520456d948215b437986ed0a12008428383150f1e138418d83b512e21b342f38eb1092e003c001816d02c61da41c6835b1dd20b8c3d48aae92e31bcc37289bd1d7225c475886a50ef526f633389a793b23bbc4f84971a29a1ea48bf456d8ada262c37986ed0f1e1384284802b0042006406189b70d7a38a41ca866713f628344e081f71406029c04681d50a523dfa2b6ca41147a15b437986e50ef61bb43c78027003204044de89a700423ac43668a31024625c2518c385149a09a41408a30949b141c5288edd205d28f62b686f30dda1e3c1d88ee6937b0c6c37986e5097e0ecc74b456d8de61bb43c7856d24f6269e4de89a68adb1bcc376878f147a0a0c4db86a51d62125c809856c947b1bcc376878f24f6138401080c3136e1af43528eb125a2209451e882d186e293251ec5091462043c3f88a3d1cc129468b58a5122fd090e0c680bf04850b0625b82c0909f1dcc42744f3898213ca520c0c3136d271e34a8f04936311aca3d45679d9a1424283916b22e614fc8be40c3818620ac2b349918baa2242061c8730185261e33585128a670744086901881871b042f78533004e00840918987021e17540618991205d261e2ea88310a66030c4c8802b0042261c4d384db072a07cc4d881d321a9264652089c705122642520c27704e6261a50cce1d1cd9159e4188adc818720ac2b380c30cca286251eca3d159d28ae2698a2783ba386a50cc65f1611159e2b385711056293413c8adc8ae3136c95745678ace20ac50c456784da14ce4158a4c8187030c3608efd0a6624842b8453381863bf42ea866515de030c32f86b10d9225044a1928f110e14cc5208b01141a20d47368a8315424a24567882f162114ce3328aef0d621b244a18887128224a494786f30dda289c44e85330f1e4eec53945338cca2bbc35886c912824a3c4948943110e289c44e8a2b0fe611b42998a03141214a42fa8aaa8a6711b43f986c91286221c4a08929251e030c3328a8f152e159c94481cf0a662b2254bca9d0966091c05f80a528f60ee40e78eed02e52a3e23687f30bea39b45478a970a522aae31c81cf28f52a3e23680c30ace4a240e785330c7228f62948abc9457030c33289fb156639b45479289155620bc55d4a278d62030c3328a3d146a27c429485f51cda18e41ed8a27039e11e42b38a2b251220c45184aef8d2a1a3c50449978a8e3eda061c6c10bde197c01080270246030c4d88a410baa09dc4cb40c390621b042f780c31d75104e34184128187030c4158aee818709dc13689a708fe030a577c5d515de14246a34ebb90621b042f785091462264475d8a3508fe14a4775828322e528ae3768509004228ac20e842525ee472a787c44d219d085e47d819b042d2c26284850716222bbc2948b0922d13c3629485bc8f6f1edc4a14f0584fe3c12784c7870b7929ce41a8a729e0f4a3c44e4e41833a3902782c6c9123617fa448c8910d913c0e26a84109677188c12a4b179cda4b8c3094adf96762b7c7d84ad78f9e4252509c3130232284a4dbc009136e2c5c416887315ad0fde2e583f69dfb1bcc372850b0a0e1aac07985a50c521df277dc10f20613be61e1903e9deb201c4058fb09de71aaca154567879e137c2b34b3b9676151c2a6920e8c0f181c2bc4ef1879e116c26b843a9ddf2764518827d138d2bce579819b13c13bb6085825e8187030c4c54eeb818627c22cec6f30dca142c283859d0b3e0d3c3be4c6b89be31aa4ffc2830d91276677589d904ce27fa775c27104d62702774cae10de61b94577877b0ede002c7584ee7804200649c6800e9dc71ea47f34ee184661a9c7584edf911a1df24dec82d13793b760878a3894c31dbc3b88a6088e321cc05343af88e228821c5c32f075e0e2a76cc331005d23361988e80875f23341d74ed5a5325022584cb090a222bf2769c5ad231d3b4635294869d9f0cbc7404ecd8a12141c76691690a8645b2766c53d0a9245d24b0c54d12c13b061df82ad06b93af644489230c213aee2eb89909d631af44d64eab8eba1d841c9412f825e023a750c05d0276153c0494e9f80be3a7a36bd29726c21b5c43b445387ba114a36dc063006a1b6a74fc03504120252557cb39155d258e38589629cff16bc81b460b8e1a39fa2b8c60b0ae120ce39d854502a620ca1b6c36d031d3a760a280612611258e01e89628283103c31581409d374b7436444178aae1a5c20b4a8180c600cc107809489fb0a24364411b89fa)) (q (ReplayFast.packedGroup 6 0x199c4c189d5151a1af4353865b046600a437c86610d9e14ac3764a8d8cce26fc4e1c26b1385183614d8f8d1ed24ee47cb860d1535276e00b802903921b9c37c87dd13b62bac54a8ae314e3067456b4a538cce1af40968017003e029c51188051002235a511c6f50dde20943fd8820850304b421d82811459287e26782751279286e37a86e7111a131c3bd896885030a044f749d3890202943e148c3821e3832435c29d002e007c14d88c2894f138425347fb89c21e3a1f9c7fb0052005c0e183f313fa20a64168a1487e70fcc5488a2312d6221494781f916c22a321f9ce6d110a4a3c1f987cf03f229245b08ab687e71b9c37c86030fba007c01481f903e242043fe81d107e628b23fecaa7105a2ada3fdc9d113d626fc4ea87cf07e607e44e946ed8dea009436592ca8b6316c437690b70a9642ba376c5410a8a42c22d8cf6f1eda14f47b843a784621ae41d3443b887609ac13a8988887727f413489a287db1a5c1d3c557278d07b600b802905420a6c20284030fb607120abc12d053a005c00f82a1053611ac0f687c9074e137c21d81570dda10220abc46b07da137c2d883a7010e294c14e82a10876073c21e8a2302ae1ff40878e350ff51ff60968a1a8ff7097c35b87fb153d055e51182a114e22bbc18984d5073a055c721886a87db0e9c0968017178a0fb23e6c111021e287a1f6c46b053a0a8409681ed05364e9c61d83ed021e0a6c23581ed025a0a7415093a718760fb40888a1e87db40ac1f69024874f11ac096829b053a0c1418582a10f9a0f1426e83a68f9b0a7415084d7074f200421e41ed88d604b414e829b1052135c26e8b1108d60e9c41484d709ba04b414e81ed08821ff43e641ed825a005c00f80a703fa103c2d8846b1052137424886ef05420a6c10c81ed08064bb457481031fd23f7c7f58fe507d63992081c017004a03fc824810295d304b461d829d053644ec894902715d2420a3e6c3c50f992c461e2830495d30fac5774829874e0a7423582a10ffe10f21d3c46b0b6204b400b829f003e0a8414d80251fe23b148b2913501fe2ba44ab8b1122aa20a4252824b212a0fac52983a7152120a614e914309ba30ec41490349623009400b846b003e04b42d88ff101fe255c5749165078a0a6c89a8ec50dea1b9c14f82a109ba12943be824b231642541f58a530ee22a92577ca23021a29c2414c82906d629d2574c23315d11dfe1ce92948b6316c457786f50dce0a6c3be846b0efd2c268128337206116c623585b094370e6425345b195de04b42d88a4f143630ec086902a8b630a6c577912d053a44ec37a86e70542103c26e85b1087a2c24457930b054e1df48b04b0991be022c8ad4b018ee227aa57ecaf322660cbc8a84af3866e0ccc8954aef888e0a7415084df1b092ba626b84c12585277e05f8ae525b6277a572c9bf019e2722570c449198d0fce22483f295bb172c93740a381460abc1824acf85964c92564ce7b16d21dbc5b84abd957a3e0487e820f20f92af655e8f71041242aa55ec20304023eba518c39314620e32080c01b0022040222fc3cf08be101a55dc8110d32238a559c6b50ba6170e29485c2950f2a1c4424aab8fde1e347054aa189b20edc945473f88fa1cfa53eca7d002a2f121f2c3e50f952a762948638952f1af47394a8f8d7e2082541c69b03422c5a1a9c1d31c350d261a48353094929ce00489b28fcb0fac3f240dd8666037200cc0b3009a00620fcc7f303f11c9e02e872694df01f49804a61a30640dc09d8f9894a309dc37b4a4d8bea1abc31c4a418d4a179c36746f78d661bdc3644a3d82c64e7a1a3c75f016a14e219ac5450669006600c834692ff00644bf49578032255a404c019101128e600c8dfc8b2700642c945a78032169a51ac01916d50b6600c82d89277006449d45e1803217824fbc01913ed0d9e00c8366845300641144a31803234723f6c0190fd9145e00c8516941b00649ed4a0980323242502c01927111bf600c86fc805b0064016456f8a9615ba1f4c73100c21c1c01a83e910ee281404a844b225e06aa502c70727d50fa6398870707d10d3e1a78e8e9407018486589a693f71afc3f8882093e308743258081274527869b19479270d2776310821d2035276631093229383012c28f49b78302086402381768fcb080c6048bdb03ba303a399c7330fca3a1a4d3c0611cb925b6053804704a9216642c88ee92cb2d7c0878ca8927f151436d46fb82da3862379c04700e61bb610c80a68dcb127c24a84028acf25940004513803203ac4b6450b8a16433c7c58201210d142e83b8f6b03fe3dea283c01527a5006600c8a408187117c94e40198cce290400c85071dc2269a00cc0c300321bec37986ed0dca142c35e88271042127449f88010d9a159a061c50700320d1406189b70cb6198455e89dd15d22b942fa8a35099e074c28987df137b1af441049ad8c6a452a22dc45b26490dd68a2918f06ea40da4c5c0f106b125c625b88fa8e7f0edc279459d89b6208a283c507148115b607a859e8a133b7c3bd450780324ce20e5c66103910566a3592b2805713ac8b04027928a3062010d1fd23d214fc8f94019948200642e28ee10042009c2e58a048043008476840278032009c3338ee10a12141c01585db0cc22bcc39f90890a7a422a015c0190b962b82013c019148217140108ed11dc2) (q (ReplayFast.packedGroup 6 0x19c4578319a6160b569b685cc80cf0b1c03392bb06ca40dc86e807106322f1212cc25902821ecc8c1425980ca1c6402594550c062f1418193e7286a43748b39191212e00fc0bf8203034d01a6032873b00de0e6415182591f321ecc8c1814100d245c40a6939b01520d747f988d7054e2d9c4509297074a0b1a034c06504b23e643d991830282149c03483ec84b3019439d806f006a0b548c182591fe606c40a28e9d0e1a25ac1b280a91fea463a16ac03500ca1cec03785ad02a6463c4d3873d109a212c98592970c160b1c054836522f1096601a8065273645c43898259114223dc305935d0c8e02a419285650f01096639d806f252e0b1c033836505aa40da032c06f23121c1c03283271f321ec40d8825923050c9e8c480650f363b1c76587b323060c9ca0488a111521e9494b936111fe02a484e8e59029a1ad48b88b3f029e15d42b48add0bea1932032d1890e760e6415182bf0a8e150c29f8f99230645c40a0832700960194a048071114240dc94b8066864f46241cc82a3057e3fcc12c85470a7e3e648b88141008a164403281010482505435484c70c424a0a12ccff30e0e1cec0378ec71d9609647cc80350c5e4a5c52c818f206e0d940b180b3024a01e486e86d7064e0252317c0350e0e212c450809307564d7212cc70711fa4a5c5f7909d206d050639d816d02ce3fcc81b832f0076019c4588e81115e15948b8930b04b223d48c440698282425c03485cd900e46420a0c73b00de26dc457890510ee050472c43eda2f60c0c86e8713057e3b1c76591670882244c20c88af1d262e4c96f930b0c5e18cc0a786471db24ba42e683ec92d7269c9ba896a93d71e448c749e38f4602a24efd097136e253a4edc733019a3fcc00c90968c271a6c0d0861293ab1a742ab867493a3004498049cf816a161444049cb8a4251542c685811393185434549c38d164fc4365866883ef005400881f6937f0efc9c1473f846a28346c4409f80d6027a16cc46105b107b60f681ca89b3136439f49618a9225824d7c39f1c7d25ae03091a88b1709f44b5445b89ae116a242c49b13ed0d1e2c5834683b713440ed41ef890a07ba065c2a101950b6626e82d892ff13144bf43d189420f423e3c7150f8d06c601d81b0933b1c5450e482989b60e52271c39d09c510ee414843b047e28b24c5c4c3039514ce14f82a1133907c64d189d514ea007c01484df154e07c461d85331459208627084a48ffb131c4c547fb904a20843c384910ff6136c26f82a105361ff456c883103862c4c0e586bd080a1ffc41047fd8ffa0a748a0801f005220b44158ad303861af48b1882108321fc40fd90da8ff71bd437787fa81231bd4373829f053602420e1c1c315b220ac4d78ad2838720b4418847703862c4a4d7c4770395267e01d92d326b9091e4cf824713de09c44df499f939627f22d5c4cf0b56227228dc51b050609dc4f7498989660aca41dc52b107520a64148a2d131a0a345214829905209e413b89a290532b4c13a89b289c713940868d22881712b434f8244858b2c4c11fc23f0d761fc4511424784fa270a0f6c6bd0cce091c1a581ec848f005c014829b0cce19840e2824683db07b400b802905420a6c330880b05890fce205880b0805091e40287ff081108fe4168829047e09ac524423f89c60fcc5868829053a26242618a49047e091c442928f113a31ac55b424795f21a7c25686f50dce0a7c14d8247017e26ba11fc98909860a7c14d823f01ea0efc1ac423f9312130c52484cf161a20a4256829f003e00a44dc83ad0cce27ac0f98c1903a64a3c74188ed047e13c42268ab69327117456749899312199c4f5498983fa29ac1d48b0d1052007c01481f903ee2adc4c481d5219926260fc8ab7089a132c256839909e223b49478c19149125a657e8fef11af2bcc7f283311fcd0e6e1cd84f08f871f0c1d683a913251f0e4d183ab14a918363068a4f075229d2306c39f07462952272c6b304ee2dda238c26d1cd90cfe19f8a6b0ede297a19fc7710ee62be20e5c66707e6198423881cb13a227ac4f187cf0d3211f43e1887307320edc1de8983139e27241898b0109ca277c19f4471802e007c23841cb802e199c1f9801f08e2199c0e18661002e00a40e4865b0396203429290770a16081c22bc20d1ecd072e1f9847d11ad070e1f9887303960fcc33386e7002e007c01486f912d213040e186610fba029c4ed94550c1a115c04689891371115e00b802501fe00a40e189d1130626fc572845713c525a63338017005219844cf81c9263d072e1f98667002e00a425f89690d4e072c941496987e612fc4b4899e935f1dec1b0499f8052199c00b81c307e61bbc373829f003e1be415086610cb61f744ed92ed28aa029c30694f3133b136c252496987e612fc37a86e7053e0a6c1e0809192d202441ac43f38cce26741f9866113aa2b6454886e7002e00a437c87dd039229c45624989933e26244d7819915ad0fce41683f28a4b007c01481f287e7267452989b90a4a19844ce8667154a27ac50a819907e62c12292c667002e00a433081c91de62be4552866713d61b9c00b8525160a0674844851115d52676546899d04e220b4524499d933a2a3452989a315222b6496c8a550ee2198432d8ac5102a2b2a4ceca8d152a267441689fc933b09f44ce4a9595b209f450a4a8d94a6) (ReplayFast.packedGroup 6 0x451431093f5226e01948ab8055124e02a436c803927be464415380691fe6029c2c8808e80d30bcc0b591371fe600ec9b64039800a00e48ce91368073459c00280550072451417291570c42249c019405d80aa1b6429a81088073459c032915705fa3e6403087310072001402a8ec9044e188436c8927015201a402e85910b0216340c281811fe6270c86e82a707fe45ec36b88a0807300147648039228a01948ab82fd1f32151c2a7917b2306089c310805d0db206142c0858d138500e61758f990a8e00e202ec0550c42276436c81c507f216442c68252800b020c8bd808121ba044c03d916700ba455c0029189212e04948c8940f0d1203747cc4125810645ec03d9167000a462484b93e70c3e3e649fa854715020a4489b40818102044e00291890e0e1c0c89b8e8923210206041917b00f6459c0029189212e044c89b93471152110c040919127ce3e642a38a80810301ec8b380052312425c0899137268e4c2c4a7808322f6020402e9157281e21e47cc854300962f140b891828227020c8bd807b22ce01748ab80052312425ca0782f31f31020e03d916700ba455c0029189212e020c89b82dd27ea451430f91910d12031630090dc810701ec8b3805d22ae00148c4909701063e6402593e72322031486e868901bb0b9c8a240c5978a158c0b88747230602ce3cc918e8107020403d9167000a46249f69145018a0fa2040c07b22ce01748ab80052312425c39787310e5645ec8a2918f05ba06ec21982e7070244dc86e862b1f3210dc9a3805f040205fc207808280f701748ab80052312020402e915700f6425c059913701ba044c7cc8061025e004c00880511fe6202c8c880ef114222a494b8443058e269c3698365025a049481b412f816644dc002918901ba1c1c84b812f23224c3c077412f8e46187ca2a411380ba0bf48ab40dd816644dc02e9157018a0bf47cc40c5800a462415f805d22ae01842a3854f22f6460c06e8013002201443f38ff3018a228494b82c706ca46d41ba40c5a12e03bc1539191018a02a206ec05d22ae3b24a6680a901ba0c9419b8ff327ba16440b786df282a090441e861b27e24bb206ed4cd015200148c49097007e3b2447a88a1252e0b1c1b289eb0e8e1e3c9e686e10c8a272a059c05d05e2455a047c0772306150c8bd40818e6201ee172914480df4fb48a240698f46460a02ec00500b71ebc8c44039a7da45ea019c7a50151001684b8005206e016c8ab803922f6236c7cc8033282645140329137260e020486e80db05f2459a01cc05b22ae001481b909700ba460c9cd8ff3007201a48a2806f070e050489b406f80d245149cd8ff3015604cc2b2858f0152037443288a905c60a9c89b4069a7363fcc39d8065226e233c1c380a90aca0ccc458405d800a39fa02dc005206e425c02d918300ba3e6446d806e80bb425c002805b230640dc09d803300ba0bfc1749167228a01a4047811321ba5094037c5af22f5016e9cd880d1fe6459c01c83011f3201a417a82e9226e0fac8a2903700ba4e6c7f9812f109a212c9859297054a0aa415383250da202a41638f5b06e9001684b800500f201c403e807b21ba3e648bd9145016644dc02d806785ea455a02dc05b2806464404b803307de20cc0339182800b425c002913705c64514983917b00de4fd430f919105ea455c17d82f91f32459c019806907de019c8c1941b0669019e034939b1fe60514a104005a12e019c8a282e922ae00148c1939b26423fcc8bd8141865e00fc1778f99028a018c176916700d21462002d09700ce45141749157007e1c640a082ef1f32054c176916700d20fac0a3861f0a3a51542b280511fe60cbc15288a5115221842218004828f425c8b383eb1f320a8c8c8840910ae2c84031822b284a45ea0a0c2e9025a17148ab82ef1f3205ec2919413015245ec3868331127d019e032915700ce45ec99390730c56463c39a82ff22ce4f2c32590dc80cf01948ab87191d92019c8c1816927363fcc0a080a9054e228494b823d06ca17bc09286cb0026272a0a0c1692629019e032915706023e640338545025a05844d385ad1fe621348c7930b070a3fd415380a8816701948ab83011f3200d438c801100f24374a1a940328aa425c8c88603040205fc0d3406780ca455c033918906023e6417f9167016615148bd932720e650d4325862b231e425c21790dc8167019c8c4806522ae0c047cc82ff22ce01a401a8061012a2134985936d232202cc9ef90968167019c8c4806522ae0bfc8b383011f3200d40308069012a214489e884d26160fac39b82a9064a1b444ad83650c6101a61079435212d019e032915700ce3fcc05981610e52278a033c10b00ca3b1c76580671f32153c0a387991405019e032915700e20594025806522ae0bf48b393e7178a517c8c890dd0d12425a032c06522f6019c7cc8077106e463c983879b2311019e033814122e201948bd87a500d21e6c0548365032a463a0a0c06100ca45ec0a0918904b246a484e918f20e640da12cc035115e4c2ca04860b1fe6148c054414180ca45ec0a0818fa64240da0a0c06522f61d0401a856321ba036c04bc80d22cd019e033918880d301842a6818f252e18ba033c08707320a8c15f809680cb0a8c0328067101a0e6415f830480cf01a4032873b00de09648b880430a7a460c0a0830322ce)))) (q (q (ReplayFast.packedGroup 6 0x72a020c05d00862b6402082a105360f14033883103862c4c16286bd0396131c3fd87ff0809019e13a8a488087019c02e80410dea1bbc37386f909b601a425f83b30a662a24119809d1492146c086804280d30174020806716260e6437a86e7003e00943be8a6b149209dc0ab8ab709a6048c14d8e17021e2c22033c3b70dea1bbc3c7933880cb14343454063802e0a7c00f8025105a20ac53981cb0986018c0f694530b4e4ea40f84063945a005c14f801f004a13842d392c325a20a04087804280bb0104529804100b720ac00440439ca24b0a020c9b90082010c4d1882b136611cc0e54043905a26e2020c9b9008220b44d140419c5e26e40e5882b136500be26281b70206515a00cc2b91471001600c9189000a45c4017854d1f3214fc8bd8837231e010489b82f300b5010602e9167005e00148b88019231215248c1853f22f601042a68f9900ee010c8ab93ed02e24514a2f9097268e228494b92bb0189017600c9189000a45c4017854d1f3214fc8bd8837231e0bf402dc79b22ad010e00c805a80731e84054402f808600e48bd800522e200bc7cc8037003246244a9844300c601748c1406380c63fcc00c9189000a45c40178f99006e253c96f8ac30aca01948ab816f0bd501964a98443129a4a5c01c917b000a45c40178f99006e00648c48727206e41cc45b918f0e9e0db48a24063803246240029171005e3e6401b894f25be2b0c2b28953088600e48bd85a90da6460c81b88b70e9e45140308e67012500e60029171005e3e6401b80192312018c73c894f12a64b7c2218ac301261594096903900710176750903720e602ca021c00522e200648c4870527621d4c8bd804180324624398806e805f01948ab8019231201748bd872f00824514002917105c20bac89b9167005e39e460a89de805f0b8489b90dd00da00648c4872f000a45c43d280430e0a3b1c7658e79129e253496f930b26c2191c0a79409005e14c42b285570bea3fcc19286b527ae39fc4f040658082037202ec06f008300648c48041226e0bcc3d79156808300648c4805d129e010202ec00522e2010c00c918925be4c2c56188f50aca0c9402e87810151017600c9189000a45c4021930b11ea4b7c3b98ac2808300148b88705035500e62f591828067087c53e401980723e6400c8033228900e604b8019228a01840029171006e3b1c7658039226e017402088af116a4b7c2218907012a07f41078209212e43740c09425051e45ec8c88e590e1e1ad49b194230aae1a5c302815880bb00e489b800522e200dc00c91450a8245eca12932105ea019486e404180324514030800522e200dc02088f712024d8442a8095012607f4104812d00ba4374a12917b1cb218ac0d24041808245ec033942521b9019e020917b007244dc00c9145000a45c401b82f5264201968ab80db206d010600c914500c200148b88037122608f446f90dd06ca103c020890910aa025404981fd025a048402ec039226e40dc09c8066808300648a2823d06ca244c72c804101523fd43c4918e80831ad40029171006e3b1c765870b1cd64d8c2fa8416807300648a28061000a45c401b8ec71d961c4c01c80cd212e0104426884b25be4c2c94b93610c8e053c01782a926da1a5c19283df07ce01748c18065264245ec11e88df1cb20c4c20a85f50d6a155c3f14065a3221c5c192800522e2191c2b2814f26c24a5c00c914500ca455c389829709fe3b1c765903700d20264054896306561dac7f9816f04824c1c8bd873b047a39644a383730bea23a43614069a28a463c1ba935e80bb00148b886470aca00648a2806522ae018401b87330ade3fcc054804d28ca0d3c8c7931b206d010600c914500c200148b88039019a425c01b80871d3e025404990dd03fa04b40c0942522f601048c18a6113b6005c29281770c56241472c4041800a45c416a88a911fe469c3234039803245140029171006e15048bd942521ba201c104841905b6464200cc00522e20bbc17182e905da3e6489b915722ce00dc00c854122f6509499090dd206e08240a583191099006601c9097000a45c417191370e260bbc7cc803705da459c1749157053a01048bd806303623fcc00c884d25be4c2c323860b005e01742b280a9064a460ca328ed2803300148b880370e4e3a7c00c405d800a45c417191370e260ba48ab82ef1f3201048bd806303623fcc01b860b005e02a419285950f010106002917105de3e6401b82e922ae0b8c89b8041109a4b7c98586470c1600bc2b280a9064a51943ce918e808300148b882ef1f3200dc17491570e4e063a01cc00522e20bbc7cc803705da459c174915705c644dc10780411152110c0a5903700724c848bd40398a822a02019c30105f6455c0329136800b001401994352311006686e8019206d00ce002805527be4644381803900ba00cc7cc8069226e00d49b6930b129e01ec49380a90f22463c04193b10101020e2a38081886245ea03dc621000901a68ce80048067017400280550c420b9c493803322ad017600293df232200e438191450c424fd489b8069013e0fa486e8f9904320172034c0050c424fd489b914500724f7c8c880691f32151c01a917b26da27c445090dd252e3e72034d145000a188401c822500ba43747ce88af261601a202ec05528aa1b9c0c0807300ba00b2034c005044a) (q (ReplayFast.packedGroup 6 0x40c0a38a4b0d5e1aac84c80f9105e068c51286930d5e18ac27f85050a0203743e786c70c1e247c4948639001a3d0479a8f270b22055c72481431c49003627f850125363c6400684331dc9003627f800d1016201c78f88411e15068e34984ff034603743e78eaf25363b0a0d1c4ff0a0a2a4c0d1818d0c22175c4294147820606ac58381471375052e28285010295051e13b868f04621abc0d8848b028e380c4a041b18d1e1abc282850311c6250c0a341ab84621abc35588110d2604240ee9099102220bc0d384c108a2068c558818d0271069e56380dd1525040e03d810281bb204427f85050a061a643e780dc828f175c364413989fe1414281868f0271036e06d89ed00f620ac4f440db81b6051c0e981a4828f036c0a381a59056292a0c7c1ef085105fe517882f149505663ba857e828f140428286af0c7224c4441889b0462051c1398261091604243468693142e09cc13084d50992097c139810f15b6068c0c68213088e13cc54583bb1375036e03d8a11148a08c40a386b703a6036c56a8931113605644da826f021e097a0acc4c100f60da457b8b15102205620bbc82d15a9055e03b8a6526c9048650b807b10562842081c009136901ee03d865b0242040c0b48a0a828b20148cf41218242040c32d86b9147d0486081865b00f62c3c99c8787045e051409085050a02140c55d89190b79040e0a2807b2672040c54b41458242051434c869b0d2e01ec50b8aed15f6116407985d31375051632d85d115ce171403d8a97281a2bb43ef86a71022280411786b50289040e3c387df02ed01ee03d81030cce275a081c07b145e048432d807b159a040c56d412180f6055c330812082ef141428085030d6a16f491c8636828b141428081448243199c4f2865b160e20440b48a07024208bc57f81f91562075435a810882d313040b0ca9709b6201427b415b8d961a9c0d1845904664ce44e7861c82b31a7408441578cc22b1a089c4d103a204340ab41098a0a1404089407b8cce042403d414f8bce50320a5c1dd113a04be98e8638824b179c4b74109821220b44f64109824a1af4520865b15ea051c51b407b8cce04244c281f91342263c26589ab0ba214042818271029e1ae403d88970d7a04ba084c5d9075a199c35e8e290cb6052c0fa810904ea0a1c4e241098996056408489c5147e023422681d51eee433417e90ce829728a413a814a82b3052c51941578846056a0a9d3cd26021b7c0088520829f04cc4cd414b899e04260878108828b0314a0b4139a3661842092c5cb105a04940a286bd1c522ae426782710271051e35b80db263a30620a2c66713d905064e8851e8273140428186b902662a2c2709471072a1e1c58785bd25f62272099c119021104be4228f0928e104964168a4a82471a6c0cd8ebd0b150486350869b160d044e062892b0c71042628085030d724bf413141038d6e08c428285031576040a083c2310a0a140c33a889b04c1040e49580da81ff204427f85050a061a74473890d0ede15fa06ed03d1269036e282850103a618e2066c0d116ee04341d28d22818b140c28288e281671374a3b409f80fa4c9a04ec3b107f502663aa82ad250e2674111831f0faa00a204bc58f0f6902569978a8f03e9024e049809517960684614409583320674649409398e230340cd8d8681231f441544017802e1cfa047c0170a25020600b897e80db005c51a406b802e0b62034c0171275019e00b822880c7005c3f6405d802e145a021c01716f100be00b8a0c805b005c5044029802e1bf2012c0170059007e035941c802f0094014829f00ba0a6c01780690ffa1bd437786e7002e007c021877d00c6179c290833f25fe47b48a891f7068a14fc049920480c7017402186a72819010e014829f00ba0a6c01780690ffa1bd4373877d005e0174047806300520a7c14d80690ffa010c033806c808700bc02e808f00c600a40129151053e0a6c03487fd229a0204014802522a20a6c895805d005e01a409682391fce010c01d82a70ae64d32040c0f3067d019e014829b053a010c0b6806680db2954535882f14cd010e014829b12d10096017805d011e00940214067860a023c0e1402580520a7c14d80690ffa023c00b801f004a019c3064069811e00a40348a1b0f8501a60478069005201b461d90290f9a263408c899880db00a4253402f80ba023c01489d3143600bc0e5804280d34ea44d1898304e22632031c06d00d10176047809900c6010c11f805d0052070c435405d805201744c5809080bb2b6401486f50dce295402e877d0ee2179c8a887b322fd018e021808100c5017637a86e7002e009452a810700ba1e0c04a8fee80c72b644fe80990052005c01289d31346018c04b8a548133026421d847d013210ec01484fa813300a404789d3048d025e3e180ff1c25023e014939680db01b40478a42812b2b643ba8abe8127005c00f80250396201c4068956811f01a423a827113cd020e262836880cf138403340818396514c11f407b84e24cfa020c4a90b5500a602083c300521be402186bd14461fc4330852b00f6010436681ed04661bb203dc6bd0d9e1a9c0f64043808638ac569406f8156267a036c47518f101a6516847515a5017652a89fd01ae2afa021c83110562b62020c05d00862b6402084e1002e0a7c00f802510622c4c16280678b4e) (ReplayFast.packedGroup 6 0x1ae42ec81a303f237946dd808d1a6d063e1fe88711185052e0c7825d0fbe225c94789bd118e23b43c3814a831f133c22681d104ba225c44a928f118e2364476818e834709bc6844113905a044a006c00d0db905de006883e82c3003441c4121899e1334662411380f6044c611812117ce13645e8826924f62fe406783ab0fea0566445886f118504860898109184601ec601812117a21a845f38269021a30ac2f183fd27322fe2089c1590226068a0aec87b03e5044e08481a502261af454b8e2909760574330807b04f605844318da91bbe1ae4269817682c301ec13d939902c2352469386b902fd057603d827b19ea337c046815d042e1984680415d88962a846684113834a042403d827b0d7a38a40898221110a222c947886f03620572089ce2900f6033c0dc93991a26349c0898d3a83734e6465a415d998a33d41d2815c83631ae45bb933f1ab506ae0cc819b1b29069e34c87cf0f950696084807b0d7a2a5c71487df18fe32540468c4b04de069463486b90e72069c1d58c5c834f38a406d8c7f01ba31da0d2ce2918fe044c64a41a380f60564645827b021233ac0fc86610d72368c6e7817f89a607440bbc19b1c2105863fa80cf0756222c437815d811a05720acc159024204220acc07b19d609bc08486a70466056435e84e128e207e48db878703ea368c35c810f0bb21f7c3f581d1267e037444b8d7f10de21142e08add0aaa37243458161204619849b5852a82c309bc6e1808d14f20eac95c8d3082b7505436c898082b301ec6758d6503f2368c6e18113874a09bc04685e30225055e350874c829707841bd410980f6002441581090265051e41581339062375a084c109001201ea084c07b0266042409c807b09b249ec4158145994a353c34a85e51c2904e64158d08826709dc1448be6821320ac6848d75273226bc6a740c583a21bda03dc07b174a042406285711689031608480c516b209b43338bb882433f5422c86a704661af499c8a97281a273c0ad944f0d1504265ac80c5165a09c45d28267168a130413981611771040e35c8108818b031403d8ba4818b040c26d8a97018a05145a240c582422df41db81031776136c0fc8b99085a4a2c5968b8b0792112c3eb80c482434e6408181f9173213445dd84bb0d4208bc4088b6d06261dc41cf81e717160f24468943f110a25cc05b83f11035040e0818bba82131e2408c883525f62b72081c82b17710376127933e81b70ecc2398a20818b19845da407b905a2eea006c00d00f6031413681a4818b036c0628829072a040c26484e1024204cc53b40c580f620ac06d80dd01b60312083c3bb0859031603d85d50272041c006807b0d2a042436487df128203142ce4139820e003403d8695159a28bc090814b0d922aa44a093bb018b4b8406241218baa01ea084c00d00f61a5428285011d360f6a083c6b100f5040e4148a2e81ff09ac41a407b80f62c5403d8a4500f603fc56a84cf001a09ac3508811045e141428186b911c6041c4498835150a13840e7807b072a2c2c0ee8ab50fe626c207fc00d0d422044117807b0a0a140428188291616291435b88e711ca24cc47188851192211444980ff0442227441a80bf156a2a1471487f308ce4eec9de853b0d021e1c53485bd0cde171457b859f1fba168a07fc00d00f6099c13489e9136a10b41cc83bb07822a1453480eb8f121354a3440c58f0e0312006c00d00f6036c06e882b161620a456a40dd961e20a456d40db905a01ec4188b14818b140428185d50b79003609080db001a037407585710212051c07f882f1582177c0628231145d03163578811018a250c3648277020504262b880eb00f605da075c07b09fe14144dd8afb162a177c3578691021206340dc8b070c221c04075410980f62c5434886af0bbe13fc28181091cee2b6c14686c91286243c2bd80d314da131c126410980f62c5434886af0bbe13fc28180bf0af6243c075c9430d9209dc52540dd801a036c03d80dd04a206e4979890301d603fc57d8691162903fe03d86930d3a2bda075c0bf00f613fc282850301d62c5457b8a4514d2204411886b70eea239c486857e81d702fc28285030d5e05fc11880eb102220bc473890d01fd03ae3578adb04f2052c55c846d01d6029411540eb83d207ac04740dd81b60374525807b148a20bc2b88a2e81bb036c2b8800d01b604240ac80dd0d6e08c427f80eb14da131c078824d160e2b6c0c681b504f2055c09c41598d1e1a4457840eb81b6003408480dd0d6e03ac4a08afb15b609e42e486c881d7042406e86b70462141428188e701d613fc56d82791d6638cca038ea50f6a0cdc75f40eb89fe03ac56d827902af147c759410981ba01ec58a40dd8d6e08c403d84ff0a0a140c40880dd2546515c2cb868d017e239c486892101fe20bc534815915ed03fe27f850314ae056456040dd90221adc11884ff0a0a140c0d1841f02ae239c08484c1123e07740d3861101ba063454c824d017e03fa0d3c4c108a22ac20d1c07b16060374551400d81b601ec355800d0b0e4fe407992a304a63bcc24984910346291458a86b516062a8c11880dc834705fc357818d0c5613fc280823102ae2c1c56d813904f23acc75b814b13ba089c7278ab882af08c441781a6801b003406d4147905e2692006c6650019040e4178a2e801b051c4c781471476))) (q (ReplayFast.packedGroup 6 0x43c603889728e621141f0431783f2306c35e831707320e8c3d484eb0006301c270947f28e60b3c4128c390fbe2b8465b8c11078e29ea18bcc33082e07e460d83b528fe30e40fa8316882f040c60344138466131c11f43fb82062ffa084c10901b608b415c8429082e07d41fd81e708250fee15c83fb03a2136c360844b087617b42ea847d21f910ee15c842f87864b92214c0db0572311408443fb905633fa084c0db021209fc214410981b6042415cc831057104260f386c1045a0fec084881d01b610ec1fc842f01b6105c21dc0db0d8208b41fd81090d5e2f4c2ea85ed0f02104c4e3917f086332743b88c5887f7136c19883fa885f10a420983ff88960ffa20bc82b1b650fee11680db07f6105c214c82b1939105e20986af0781104e4158d9287ff10a43a643fb905637b21fcc1d503a6336a1f7c3ef18e6067464d43ef8332066c6c7400d8a5a14bc00643df8baa1bda06dc83101b50f6e22784a909e10e6e25584cd07350f062ea89c686eb20ac64740db81b61a44116943102720a8435781d304e6177441586c90dee250426992e11b4e4eec3c385570b7a14a46e3437390e6023208dc4c12075036e348822d0236036c09c86af05420dcc2ee882b0d92323c3db8d3486e708b408d80db02721a4435981d30bba20ac37b8c8f09aa134c4e38d691b4e360c159c4131c5104e64158dd6823720ac20b40db81b61e0411681390d5e1a4408d837510560dca08dc1390b92074c35784db0d221b2437b89430906135426988871056046c159866f07b62dc468b83bb2515046e6308c830ee61fcc9dd80a90f0e0fba06dc6c101b60c5408d40db845a04e4357869117a6079c06d8375105633542ff8c4e81b71abc34881d30b921bdc36484d509a620ac64183df01b6357a09cc4db07f204e44158ca5109e353a09cc139011a0fe434883c117a64a2c1fd936f07fd0fee359933f07f50ffe41583fe885306644d44423897a46321f7c2310d5e1a442ab85c90d921bdc4a0848b25c20fba20fc1d503a6335a1eac441087a0f540f9406380c6203a1b9c373197110663e7886c882f09fc1398c4e853f0a7c7ac4415905634d2208c1d503a62d3a15bc2b700d106ae0d58c77033a327a1a1c3430dc90ffe652874d1b31090e1568281048610221fdc82b1b750fbe1f785bc87f309fc1398c4a87df18b4473422da8fe08b21f6c4c701e20ed4960877b07d3131c18d80f103c50f9e08e811f00490dee139837a87bf25044a1928f110e4cfc3a68d7887b71d343378d20845b20a411643af873e0c4c26a85570f12216a1c0c26d17a90dee3598e4086eb172470e43738cde313a1b7c7070a8e1b6a1b6c3c309cd0cae1958538869f0bdc000433f8ede1dcc5fd43358ede1dcc65c433187864a2a195c765094909ee13b827a813311dc04c43279022275214fc3ad053d068e26e81a286330784046409d8636027217cc4dd13250b5e22482d685eb09dc27142f38d2a27fa176c2671e050b6e133841085b306c497a865285ab02f4012428b8b92173c6df422d8baa20c4116828b1ac62ffc65e86910a2a355c26980c4845b20c411642c78d621b22116c28b0d7e1fc4150822d05710aee15d928685370efc22e82ad264a0b4c14d42c5905635a215cc82b1b990a960cd8d7c85170a9413c828b054f20b45f542a5a72a09cc150c82b19dd0a7e1d283ab1a1d09862fc82611a3103de07b880e85370a6c3c7429d870e16dc1ad429b863e2ab2120d17904810a5e15686e5256d0906120878e852b0d7c0f1877a85230c2473a92f683c30784952847d03c10a3e1048f68851b19dc34085a485131b7c7fc4281855a297495b427b8d6622442724261896a12cc64741e183c207aa116c557023208b20f5c83103d5078636088310bae17bc0f0947f024e0982131cda11b3e14446ce4261a05e043c0888cbc84bf130c95842598d261a5464742518d2a1a3c644424f852a2d0c59581991711091e9fa892706c1090618f835e847f0c6c41041b5898e009407381b504a908f63b180b90a7108ae0d788268453209441394451a51089e3bc8777005108962cf836f0b45088e6dc8808843323044b08997245d03de36f87dc81cf039c07b41f1851209dc0f7c82b17d507b6598827316b9078641481e083d720ac5d441e18cbe0f8a0d8c01d002207220d1c2cb08d22d8a0bbc0671c1503de07b8024820317b408780d11fda040481741598fd601a20a2c789275d04ce3e081890a5503363c48adc811b01ec06681a3011a0eac6a7408d83460234099807b019a051425f92c4828b0e946ba41338346033403d83ad1bad03360468667034637d403d80cd0266329414181451a1104ce0468571026503360468667026612fc80981a31bea01ec066888d194a1a542f28d751a121acc272928f128227fa099c1a3026503360d18df500f602346f681331a1209dc0668d75036236640bb8ca501a205644c44177834637d403d8d0904ee02346f68133019a05dc6ba40cd8d6609dc2f280cd0ae23292099c1331be9072e371892c820304049c541c38d321a746f441bb8a2215ea0d1c1a30cce02320dcc4c71bfd06c61d983ae82ef0ecc03d888d0bca228a006c177001906969b793688347016c03d41138ede1dc46a1408d80f6044c04683ad07560e946eb8d4f24f635d2046c1131a1201ec0848c39021e) (q (ReplayFast.packedGroup 6 0x13b419341759ae6094c04481fd065205d43f98515101e19a430f862307ae0b74a40850708810f5e18584330ace2b7c10c85b10b8e0fac6c84175833e02240fe83ed13f61fc440781750616520420093d505862af20bac29302e90df653f87dc84a717a412942d9a30a3e542a3917683bf0ce40fa90e921ce3e1488e89a70e0e077a161c37d064e20b4723425388d60bf4172819f011207f4194839907ae1e1c6b983ed072a1fc435f849101520b0c626817504a6093483986790d520b62161c2c30736171c8e98fc924ce10942a391170c96494a1f6c33903ea445c88e854f1f090f5e4fd833903ea445c88e879922490df61a2837c875f347c6a98a1319a50e6e6a28cfd142635c21beccf70462379c69e8d8b1b5635b46e2881107350ca61df8780864f172c6e5431583024dea161cd5d19c2040c6d842b79b0209c466942498a52477a114c4b728d906e61cf9450835b19ac31c41938ba2170a074c1190f1203561b880cda84e4eba064c49f07a628c2044c0891b9620b46f7409d898e06e4078824d01330c9c0d683e6811302642ab8dd90ede1a7402e80c9077e029404e8da5019a03a46768c8d19021ae424081bb0112028c6c080d5017e0fdc33289151ba2223c4e640d5814a0efc9f1408999da13846ec877b0f163aac044810b1baa19941b88dd1075e224a066cdd90d3a1dbc04e80d51b49027605283bf013a33b46b386b90326033448c890f07ee02fc9f141bb8eae0ac418740d59ace1e2405283bf0b96155c06a8ced1baa1ae408c85c11232243c32c8dd11b8a17a4a0f81ba8327046467640d58d6a359c3c48ced02321704069d2fb06e1032669987731bb2204434e84b9019233b40d180d5191a034c2ab85cb074e0fdc1eb8915111e09243048e2081ab36946768dd90d3a20443b985cb01aa360422294571ba202fc1d385f50ff1035635c85cb0aae134c11883c901aa0f5c3e78e2081ab12e434e88110ee602fc4818dd10f9e38ec4b9897912f6239c46888d312220ca430383f4819334cc6b3845919d9026602e82b701320322051c479077e029421340998ede02641da8d0b0b9602740748ca70f5209ac2f4914c81331dbc3b48d7707461e840518dbd077e120468580d5194e09ac8a791470132388a06ac3bf046618a4263859701e219dc1af824d093608a2051c0d51a1502761da82cb1026027423480a281ab1fcc9de862907f503261df82c306ca0c6c416947f0346342c6de8df501d2155c2e58ca704d622744498887062a102c05f80d50192064c95b8d9a81d3131c2cb83ed082603c437880e904990b0e1df882d090235dc01583a31a160b0c3e3877b0eba1e2408184ed23c90b0e1be82c2884f026442e43fb87f6329a015c4ff09de00aa15bc05d084e1e040cf83b909020adc27fd15109da478a15bc3a91c6d068e23687f3025602941dc82990596204c18281a30166047415b802489c7172c72a4427929638c441684591aa1028e08f811d014600921fdc26b02050cfe08c80cc864f02941dc817282c30584a7242c3a2f24eea0c9c89d112a236444b884503ba1ae42678449079201040c984270f3a0b0c2de40d39a66035c646405d81a60fec19f84e30cb60172088c111021e2f62068c9cd25c6184a02ec05d165205a45e6826917c50176330808d02d213fc28086bd152e38a499d81e70bea1dbc206805d01a22efc5e3850504621adc087832709a6226c132405d838e2c8c127850300ba41fa068c69704d22f6c06887cf0f96144e4be89cc8a0b2efc0ee8bc68a07071c5918b21049e41fc3e7871d210114065988beb04d22f5227fcbe5165609a45e744f38a2248f2273c257222d138e439833e875f17d455d433f87f6034c1d7833e896720b460343af875e0d8c22ec6a7249d0ebe1d7845d183e1dbc34e88110b962f7c35c85570cc2308411883450cb614447a98c2288bb20b41d7cc2725b22fac1358bd4867f12cc19f882d183d0cfe06983fb096611741d78bff17be0cfc3c094730cb607e43c68c23182607d41a293cd0a5238b222ec82d09650ebe34e833f105a2fcc25c83af08ba2f221d7c3af17bd12ce61980d309660fea0ddc6970aae171c0dd44b38966309c3c08c07067e1af427084ed104a2014a3f8345016248742948c38896730cc6138bfb17d609ac5ea83af8d4e50342e283ae894f1ad42ab85c71e1911d629490ee87f70fec43981cc88bb035c8ee88bf11d60fda22cc5cb075f1ae41d744518f9e2a0a21ec4c510ce06cc047825288772a1c736439b899a11241e4885907350f8634f877307c110a61da92c087f700245974317862e1e7444f4317a2a61ebc8c343158d3e25da082cbc91842068460540d381a60c5c0048873165d034e18b83152732034c5fb816903f220a45e68c17186221cc59487f5110a3c1c5f140d3862e4e643c083150ede10a40b481051fde0fec06980d1178110a61e18a9709f645443d788032309105e1dd939687f72c6406b8b1c862b30cc18a8b3102d22f540689399020a1e0419f8fee862b21fc5ea869f062a2fec19f83e18cde035c445891107ed0c5e0e68317105a2f7c4168c1f07f608c40fc8c130d3a2044a3f8c230aae1ae444e889311c617d43308c20862f2fac0e68c33062e1e0419f81f91836040c603947f187207d40ee90d8862f309c0e68c33062e2cc40818a1f0d72) (ReplayFast.packedGroup 6 0x4fe41fe83f503a609cc4188396828b0d7c69a40d38132102c26d842e813320c4069836909224fe41fa888d013210544158d6909aa04641cf814501d223246d388990fe60b9c0e7825281a715c406986270b2e11e44b388310f020ae43608401082a0a2c99987730a2217a491d40d38cca20c415c832708020fd411885f50d220264357855707d218a407884c70cee0934714818d082635a46d3811901a60cfa209c8110f9e4a121fdc82b1b4d0fa64158d6908b234d20d6c6af0b9e14a40d686f6813320c408d82a101320ff40e98273072f0a842ea882b01f31abc3158dc70a5203e4336866b0c7224bc4988845113616f41cb87d281f31abc37b86c909a625046d392e112524eec31c87870ce616f204cc3e901e603e404c8ef287d3027408d8aab0baa1e0415c862b0d8217a49e6882b1a6a371c3b98e26879f09cc11643b581a6064a0d2c26d034905fe133817e83271ad40c941cd87fa0732040c627010102ce1dc80b287631a6c3dd43678d321062155c0ed05550be61da83e881cb07f407240db8aca036a14dc2f905350246388809085070a0c13b826d16910d7e4d78d68858f12143b342bb873e03a2159cdf90fed06960d288ac847f375c0ee8da68273132c67141098226353a035c1b7098a08cc1e784dd00d6117a07dc0e502720f741fd927b07f9039609c83dd07f6042406482b3027204240f081f5027208fc18c83dd07f60fd4270865103a63a0c1d884e112b20c6c07280fb06ce1e3415d85e0847f04e41ee927b07f50326270895909860ed407a80c91b1208fa072c31b256d0326261831b076a03d407282ab06be078c06480248577089c15d42458cd64cd209cc3dd07f6091420984270c4e51fc41583fd106204e41638dd2884f091426283dd286e0fea209c4c5069a0fd2122c3dd07f6104c55083fd28fe20c441583751a6a096409c85d509c2194435981d3058e374c36486f70fb6250c26988871b4e091423087f327760634407871b00d1104e0f383f486431fcc17c411d896e387c63a40e5864204742af80e50179032608f80c8871f329444e8c8281031aac29a808085e70e3c179440b82120ff2035c7e900d510264038408851f080c147432386460e4a122c4b70d2a0912196c07f06110aae1da831b09860aaa036c06d04990446088832c87f7079c062839b07fa0fd426a883107ea074c1fd825907bd0fee1fa862707f510064158dd287fb20c49ca43fb92be0f7a1fbc2a717bd0fd641882a0818b079c06243ed932220d21f5c9af18c10f961ce93ae85072d741418c4e845b2fac13f8c4e818b20c409c80c50cbe08b2062c82b106214541ca82a11b4e132432b895f07ca323c74a826d0baa03121f2c831072a195c4af882b099214546d382a107ca17540628e9487cb020c14243e384da0dd2142c3e321320a121ebc1dd0ded090e3e4824287370f5c1cd42c78bea074c34782730d6608c42ea86c90dee25044a1848b251e24a447182c70f710f5e0f383d590620b121d7c63500090e6e4158d54871f246c9b44145873e05121bcc82b18210ca641883279056360a165c69505060b2a17fc82b171d0bc64158c7a859717941fe42c78b6a293214cc82d171d061e0c389171565061e2eb82c680b301649664027899e009a059c2cb09ba11ac3f9876d053251ec05985f700d2047408f81870eae0094050830c85cf135493a42dd890a0e3a027c3c3009d07a63c481e885b345e436f92cc83d31dc418993af05ba2312027c3bf009d077e26f87f308da07a4362404f83be360402783b905b10b9625a857c85b334cc67683991ace0b941b4849309220e546ea86b709aa0b6408c80e91192369444c87f308d63532172cced09aa0c4c6ec87710462323435082dd118a0b6216ec4b5102225d41f242d982320512161c78902320de413282bf23810ade355862884a711b421f849306d1077e1dc83bf009e0e644168d511a1635dc26781df1b7a11ac26f8e290fe64eec3568787142604641358145194e23241b48899092635320efc4cf135e09ac653836909220e540748df4804f09c40134175802a00440fd40899f66458410590ac809f0f0c044817502d605bc1df8329033e013c17f82e905861fcc2208d73284a0f5c15b8f9522fe15148bb404f877e067c194808902ea05ac0ef82f1009e0b0ca4087f3101d077e1df819f065202240ba816b02de077c18582c305a20b4c1298d7325fe0adc16c4253833e094a161c81f073645820efc329077e067c1dc808903fa05d40b5816f025a0b9423581df08d6067c6b982c30cae499c7e494150a9a48ea0efc3ed03bd05d604482e7064e0b743b7817506520bfc18083450bb617a415b9222873707f440f8fb30416081485690ff27aa3a140fa42e782ea02241948399077e0ee417f82e90602067c1ea87f3088217a46b9942507ae4cbc3c383af0736113c17343d79f66488c2a2921c87ab067c044881f22c105d61df8174864f33f41388dca85cf359c0818cec82eb0ee40ba425384a635ca16ecdd904e2342a0bac5e902e90ade15b8211089e0c9c7e44253a452488c2a78fb282eb094c04481fd065235cc0ba809b05ce0b7426f87f30a2a0f5216ec19f03fa0b741ca87f10922203c9f383d7189a093497a82c32446081c88b43d7a2fe46142a4916e86fb466c1be42dd867207d487f911721b2))))) (q (q (q (ReplayFast.packedGroup 6 0x61e07f805b1ace37546768119030e36941b88897108a1e240c98dc4830f016c6c0805b1ace1e2423687f30232135435b8dd91b8a064c48c891d12ea226c46582c30f52069c71040d18bea1f3c0d0822f030e034207fc05b0cce20b46cd8df5194e342c13580ff1b7a0dfc70340ff80b603fc0d18d7681ff016c6cd805b04d603fc44988871a3507864168d0483bf20b46f841cf8d4a15b20dbc77319cd06d62c89414835b447c8358257230d04e602d87e081f703ec416813881ef4f343a080f6834b016c6ec41458ee21dbc6a04009828a20b400441878d3217d4209856b05c905de3b8876f1a5d0026333805b0012016c2b88ba6828f0e842668275128a22b20a2c6670273016c72b412b80b600245bf410180b6002207dc05b00122e9a07cc4c70851036e26182ad059e089c2ad40c3821e036a04cc185039101ae267813880b720c402d812b0541016e2ea88310132051413b814701f6030c09585bf0202016ca3f806b01f2023202dc05b04f60e6a080c0c302560ae40a2827701321b04080835e828b04ac04c81ea818720c404c8147028a03ec09581eb00b6030c262888d0d5606dc1f18255017e0bd41cd947f0cca01ac04682b301f309b41ba40c38132051c0a280fb025607ac02d835f04b203e41f1831904f60e6c33280c281f3026409581eb00b6033c17a839b28fe03e404641478256016c194414582560264142412b83ce04ac02d838082574e64095805b0d6605140a3839b0bae0bcc26c82f0828f026402d8829011a05140a3837902561acc272810d074a4a3c0e789410f0e16742eb87df048a13f20a3c12b0132016c414808d0ae20bc42eb80f8828b016c4158d208257016c04c82fe80c711ac03141078892041a07cc6af05e5039e5ba8e1881b704645c0405b80b602640f580db04ee0fd206dc05b01b6039ca3f883107ea1b040e68099011a074c1cb40e780b60f5402d83f50d82026406d81cd081607ac2728893110e17fc1af888d07c60f14093877e81b7026406d831903c2016c0f583f5028a20c42f2882b0256039c11f80f88257016c418809903d617941fa80db06320d7c12c822d0cca1002073c4c704660c6c27093bb1c521fcc23681df265204ac33b868100d2039c0da81e3070a02f20a2c05b01b620c4162809903d60fd418c84e5112e2114086878903264cca06dc05b013207ac1fa86b31062179441580db06ea134c0a2947f011a1f4c11f8897021e21140d287df1c161e1c2e0866d14a105160a283f481b720c404c81eb07ea14549dd808d0f0e1994087895f030e4cca02dc0db028e15c40f89399028e13041a68829028e15c40bb81f50132023406d86c100b611f40d68cc919c607bc65c831303aa112c2588e8d1d222eac43e821519f106b60a3847d01b620a42b8817703ea02640d6808c839f139408684d5019906b6360805b0132049c1f5810f03a6407c2258d2b135e357a0d2c4d303ba261c5284177988a051e06d80990d82051c02d8282828f4e6406d882901321b0404681cf034a119402d814717aa06b462741478d82016c2f2828b02ee051c5fd41a581321b040e78829011a036c2f2805b03da07d40d28bd5189e320c0e9844b08fa433a0d2c28b02ee301c0d28bfa83db036c360805b0bca073c04c8829011a0f7c0bb83ea839f0264414808d0d5e036c36085e500b607b412885e50cca1fdc0e7826d190507b62f286af0cca07b4128cc4f05e632e20f6c7f727761e1c0e7810f030e32620e7c5e5045a051c6a540db813220ac0e781ed0ae222345d980db166107b60e784bf10560264414807b050641141d98099141e20ac5ae8b4917020bb459885d5045a19945db41cf905602640e782830ae207b20e7c25109820d340e7427980e607ca128c099141e20ac414807b16ba2d242ea822d176e05dc3328b30845b1abc70e8470839f02644158b5d16e226bc5c041778d5e271a0a3c10f059503de9e6874b0dd603da083c4a91cbd031655582c702ed02664398099020e03141944107906202640a383f50a2a0dd408383fd06f6195c2004107820e02640a3947f058a0e5424883f50cca10041b4835f04f210ea083c099028e197c20540e586d21d6a04cc10707d2138404c882b01ca0eec216928b06f231ec66a822d03a61a542ea86f709a602cc6bc40e59062041c04c80e50cca20c40838099039e03961af83fd064e09fc07241cf8132041c1f480c39062094441586af0c560fd419382790baa1b244a0928f0fa61fcc06181cf072d041e1f480b301320e3c083882b045a1abc14583c10d2a134c1e743c18782306a145c1ef0516338a136c4d307ad041e1f48107105620c41c786950d5e0fd413685d50cca28646e9438f87d2026441583ff17aa08b462780b3035b074c3158c83071e134c44a8843035a32621ffc3e9020e02641af43eb83de2fec4d78c0687bf2f4c415822d18da0fac62742bb89a60aea145c27f05150f3e0ee83de870320ac66a428b8d2a0a2a116c3cf070208b21f4c87307d10fee2498c5687db0f1c6fd82e681ab135406a43e9906220ac1fa83e901320d7c34a86af07da35a21f4c09906be09b41fa4145905620c40a243e3906210521bac83107f50d7e418837484f309e41f142a5820a0a9419fc199033a3222145c1d507fd09ce2fa845084a7466498080d380fa05ca04cc09901a6) (ReplayFast.packedGroup 6 0x1af4a3f81f90cce2094520880506460172150c6611bc1036e9f484e105861af441282f3064e04b41a283ad105a0a84a3f81f90fd6023408e804101b63632193d3e905e620b416184e10d7a20943ef83451762005c6c6947f03f23794570811c864707f41a2811d03ea218c78742f3905a34fa172c10104f50b0e416828284bb043426a88ad04ba02340e8851502390ae60fc920c80374f3437586e92602006c00e883a851f142c1f58207051d0ace84590150b76424a155cceb04ce322a150c2a100ba199c08042a1820209d409682598cb60234330882d029707e408e84cb176233e46f0814b06a609646b7409399320b0c1508bcb056631c425a82ab192a07e4330811d1926024c1e4844b06ce1f3c42442b3905a079c64242ab905a20a464242a18cce0b0a08ec11d0542367208ec873068a36b41508d9d071e04740b48c7c823b2e4c35082ab1ab20acc69280cf073a0c4c3b8811c85670a849cc8d9c85570a846ce82ab24f63492155c6a117261fd406787710756221408e928f091224f466c42a1905a36b20f4c27104fa2cca064c5390ec60c8a05ec6550a3d020611c8093016e3632036c023098a020452d806c803350c407d8019064e0ae4117847f09b610b427b946f0732030c25f82f30542135408c82e50d4207a200cc2b905421a8400c82b3064e03ec41481e700f60b6c1794019864e135426984cf07820f3c2328396802f0aac270895907ce0c6c1df838d0192130c05e82cd002e0062228c4af09720b2a1c8c2ef072102ee05d84a48893166407a92b685bb138403482dc888b067c3c0802a887f05fc0cc8267195510ee21d82050402422a21dd0d3041641ea1fcc79d223d0e8e1d183f91b5d10c63b98430885f08147ba442988ce391219fc27105090a96152833f18dd109e8f0914d041a428220cc7a10f2e3f4a20ace19236107be13e81ee8827484490c85411f5d102e85882032209100634c83ff833a0f8a1fec82d05950f4e26183d30faa1012071c0e305090fd61fa8789187e09c463243f584ce09f43c48cbc863b0c741fa8c46839f179c0e743f584fa339a1f0c65503ed0c56310831487af43647ca820121210eee86b8201211d0c76138831c87470fe40e88cfa863b099c643429587ae0a2c26a832882ab19ec0aa40e38742040c1d240bd863a038c05e856105290c7e0cc82671c2108ae35e849b06360c7c11591b6873f4f343a5874713790b1ea29808300b907262fd85fd0391063e0c782cb07460eea0d7c0b3034b06941d183a4831f0e7c1d4828a82ff30f40bf8bc10cce0b1a0bfc18f18aa20a462e81af02fe2cd2083c1d104e2041c16b88ed0ce216e20d7c2c70d7a063c62a8a410cc2079c62c8c6118b637dc628418f905a31820bfc2c70d7a38a462986b704de4cfc44a884303ba39cc3ef92b30cc2316a095c1451a95030e1db83c3025605fc06183b71991030e1db817f078606bc1de8399267205a43c383f518da2e0413480c30bb21ae40c741e38cce01720bfc17f035f0ef41db83c326721af43c38e29105234340468ca912ca0ed4688417f8cc20edc1e181690d7a06bc5bd8b4d166e1ae47148b7302fe199c58f41af876e0f0c0b4933909b646dc0d786e1077a0b648cd81270ee20f840f383fd0fba078c1348c6718c6043c3e7907083c7330c61f81e319750f861db839902d24ce426d91b7035e1d8c3b883bd05b2002c35e84b907fe330c61f80cf0fea0f8423e88290e4a222c66087c90f9e22f43528cbb097a0f4471e43ff876e0f0c99c83bd05b2049c3b88efa815f1b7c05743fd819e196c330866703ce02346338bc3102a318a1facb8118da033c68b40cd89aa043406688ac87d7142c1f584571eed0fae107907720e90cd619a8cb10ee233fa1f4ce6f1ce2383c1008e8287c7112c1e487cf126d0f56852915104163e9a044c08907aa3e541068f7487ab083c108909081a31994068837a87670ecc08c83d48033130c2528593003203b416443df905a0d7a1cdc285034a09ac1cd42c989260b2202dc8350515013e02d804e80bb016c02e433980b60ce20cfc05b033d0f5e02d89f287ab016c5f443cf80b62e6a1e0c05b16fd0eee02d8d148767016c60243a580b635da1d0c05b1bdd0e6e02d8ca6872f016c5d3438f80b636aa1c2c05b1b490e0602d8dbc86ff016c681437b80b637421bcc05b1be50dd602d8de286d3016c6ea435f80b637d2194c05b19d90c9e02d8b5a8633016c61242ff80b62b4217ac05b1b950bce02d8b8c85e3016c6c042ed80b6366a172c05b16dd0b3e02d8d508597016c69942c780b6317a162c05b19190b0e02d8c968573016c5a342b380b62cba150c05b17790a2e02d8d66850b016c685428380b6379a13fc05b1bb509ee02d8bae84ef016c6c5426d80b635b20a5c44d03a2133c1d0810d029509663ef81ec84a309a47e34245842a09c413e8c4e847f08545d4826f04d2309c0048c8e842b016c6ec821519de016c6ec866700b6309c0e986b71b8e37642948245125e24c4422889b05ce35a411f84a70d7a29046e6424580b6376431c85f50cc2374a11fc05b1bb21e1ca39422d890a0e4a10cc5d10431085632d8dd683e31c542cc41ef895a18942c5415982b207b627091b682b30564a3941eb892218ea0f1c513034d068e35a85f5153906862fa85570c9a2b720c9c6a710cd)) (q (ReplayFast.packedGroup 6 0x19fc00483b502160e3416680a3061e0efc403802d07b200bc16440a3877e02943c584e10376019c4128683016651fc1b4801705e20abc171880f0cca0344065929b05ea0d2407a828c813b134c18d84e125920e4c70582bf02161f7c4fa8264812b046c080801901c620b4194805b051651fc1b4838503ba005c17883bf01e2027417c80f906320adc2cc844b13f607d4875879d2201016e08d80e3105a040400c83bf06ca016c078832901460e1404a81190f1203cc4fd8369076a0022079c4c704821d143aa880f06fa1aa459d40a3898e14549dd87f3277a090412a82d30eaa11041a8830c812b040400c80f104660efc1568297256e0a0476083d3059206cc0df849b0ec228143ec822300ce026c73a882280b7046c080801901c620b419484d5077e0b1435080a306321d6c02d914701e60bc407f838503a2433420681f5012a06841ca40ff8986137c9dd87f3053503ce16d844b06d214541c2405b8236040400c80a30eb6038c4168319058a0ca41b283bf0f5203cc449805a81e712ec350888712ea055c40d824305e1028e1b2810100320efc071882d02361e2407f80f30f66029423d80a3055a21743a183d3037a3fd4113837b001217a43da84f305e903fe08080190cbe061a079c10100321e241b283bf014a11ec05182ad10ba1d0c1e98ff5044e00242f485d12401038e0808019023603cc07f8103002e165c0d2839b01c5040e0cf82cf050a046c08181390735067e0798139033e0c841c0419f8236040400c839b042a51fc1ef80ff0cca0de414281dd113a225442181a3001104e6080801901fe03cc08d821521321e040cf83a10bd2138a07fc0f302020064142811b042a073409c83df03a603fc1dc801706420b3c1c081f5075206ba07fc1010032046c0e68215050a0cfc07f811b020200640d281cd042a0cfc07180f2835f113487540e3877e0e9414280e31bd603d418892b683430ab41df84990936123c6dc84488273046c0808019042a0cfca3f8515034a0e042268139077e451a09cc1010032046ca3f8215067e0a1407fc103059d03ce080801905da046c10a80f3039a113c19f804f050a451c0d781a5070251fc0e88e6281e7197c0e081010032013c08d821501fe13b477b839b07be04e422280f30012094c1244139850a1adc118809d25e618a444683a506f21a341d081190f12068207fc1c1020200640278285023608548a381390a2a02cc08180e301fe223416741c18202006408d8215034a0ea4a3f82cf013a03fa0a5c5290011047626981d1063d046e08088730031040e4d783a481f7518c8c240dd83fa0a9206dc32f066646aa05bc413108e3eac2a2920e8127086400440818a22002200cc01901f5002604080db001203746e14009816e036c04083450012024c6e384bb267a30740818893110e23ec9a0410381b602041a2933d044a339205bc0db26b602061a280b70296046c0818009012604743308080823b046c08e814b0012024c0ab8e6d054104760a581030012024c08e8b27185e1fd49cc8bf4823b040c02e8125023502de77c81c103b211cc08d80090126052c1148221017e02dc0c684bd020608bc115805d18522c9c15c86a50d7a2a5c26d882926761fbc2cd811d251602345fa8343113a1adc2fa822704be091c4498e5b157508ae0e081d90012024c0a582290b662eb426d87f525160ef469c42298296046c0818009012630bc6f088fb09062a5c3ef8353105237920ecc661023507060a5811b020600240498be119f216cc115414b910a4a3c08d810303822f840a5882903f20c8c04641c182360974442928f03820894666811b110a4a3c0e082251112248c67c81d904da32bc5508229197d09b623983bd055a13d2114c009012612ec44588bd0ee208a48ee8cf1019e04945a941d98012024c3e487db03b107060e0837284bb2214947811b03820974112808d082e20d46b54225913a089212ec11b0382040c004809304ba30ac617866104e630a212ec11b1112248c67c81c119ea0d9c115c66119e508960fc811c83b30ec467941c18cb6046a0a5c103082e20d4600411b820209ec8d1811b023a134c081920d0012024c14186a109b60e541ba82db066209da08dc0090126040413d82830d42468c081920d085209b426a851506ea0b6c21182768207199c172842d03ce013a004c11b0012040c9fc82e4823705a4004c0db267a040c00480fd8bce1aaca0640dd8cb64cf2004c0db267a1af40ec8827068a036c67280db03b24cf48db87df01fa002408d8d2c8013036c99e8b9f0d72002460e83ab28fe07e4046811d09a6037472583531af602fc0e08dc08237223408140fd81b62e7c08786b903b24cf48db87450f0e1af40048c1d02061aac1198d6109aa097444b88c7108a0f9469684c701fa24e408d85c50b8245e411585550b4a0d841c193f482371af44ae82248207052c13f82e523460d1408d810304d9046e06d811b2679052e0a5845c84b31ea43d0914e82970d1496c80db02d233946df8d2d0ee626bc3c08d6103da1fc43f986671b8607d402e841f21b1036e0a580db068a20b46b78cf9020637720a5c2c3024a0b0c41683450cc2196c333808d029630ba06dc82d05e62ec417983450586036c0048259185d036e17980db064a4a9c9f484cf068a0cf40494323913a0472179c4e10586) (q (ReplayFast.packedGroup 6 0x40b2085c82d1765041e07880e9247d00262a88008820b154c00441038a9a002207fc5d1001103e62a5800881eb152400440f38a8a0022078c543001103ae2a0800881d314fc00440e58a7a0022071c54f001101b600e806c819b0e7406640d181ca3a62065c0dd0209031e04a839e808307f402040c5843a0c5205cc215175102de327813281671c649b340a38d4e26040238950813b0a645c240958cb60032048d3f5012501a6330800c80c3198436686cb2801016e195868a80af196c62281f4809f174c0044041846600de9c781e916a2099c59e403581ba080c27590cc805f0d1c29c80b902e500b68c0879d2299008605b8008802f176c004400d82020064006801708ee013a00bc017277627ec006802d03ea0ce44068020805b1204006402180421ebc1fc4021a1ee1e5c8794017801a202c0168021001a046c2358037002e12040e68477005e07d419c9121006a2aac0808019023607340208215067e435a020c11b105a0da400493cd0a52443a01ac11b0202006414a81a5031e20b440c832905e20da43e782db06f60e24162402f8f52046ca3f81a5105a195c178837b096a1002016c80d0019008600681010032046c2358037002e12040e6802f105a0ca40e8802d101a11dc178804f090211ac01090f31f4a1b540c090a3033a195c1bd402d801a040400c811b08d600dc24081cd005e20b419481d1002e11dc0278087005a203401090f328fe4f5401a84350e42166402d89be805b0034406802c805f00340808019023611ac01b8481039a11dc10a828505da0cfc020810706be51fc1d2402d805a00340808019023611ac01b80170902073423b804f1e024814010947f072a1fc4904802f238a109402b8215050a0bb41d2833f05ad015e08d8101003220b43b8876f05960bd407a81ea806f046c1c2882d070100be235843716720022016c087002e040400c811b001a12040e68477009e11ac016880d00424714a3f87f10d7e0b7c3a4843725ee00d4329801121e6072410090a2805b021c00b81010032046c006848108ee11ac15f880d009e0c2402b8021072a07ac078875b229d00860fa833921e5005e08080190236003423b804f090211ac3a887af0f5a1e8400b8021005a47fc01791f7072a1fc421b88370152471c53f8fa706121cb4030803723da015c9ee81ea806f00dc382854d293900b600c8477090200b202dc19500b500b63ae804f032a29fc284875b2295008600b806700420c9416c81010032046c006846b090211dc02787af0f5a1e840168395092247fc7d3816d0012454429f875b01ca47b493c824c80cf151c004402f83ea0ce487a40218042149c3d087ad0f5e040400c800d08ee013c240846b005a00bc1a78fa2805f040400c83950936124400687a10f5e1d4423b804f00ce0bdc01740679f4e3e6c3ae8e4d0562166402dc58f00772abc00440218a4e1e843d687af0ea2040400c800d08ee013c240846b05460dbc01683950fe21afc248849b0076195c32986850bfa0024010805b1f4e025c557405b8142026c0b3816d05a900868ff80211f46016638f936680770034080801908d6005c23b804f0f42000c3d687af0ea2120401a86d5005e00240c491ff00423f740cb829c806b0cb4148402f8202006408d800d08ee013c0b6835907fa0b3a016c1f5067243d48788f79029a002429f90ec802f1e843d781010032003423b804f090211ac2708aab28fe1e2c0fa833921ea005c192831b005a43bc01782df05d6437c1b78f78805f0c6c3d781010032046c0068477009e1eb4235848128fe0ce40fa90f10f4243d42708751071a059c18490cd056214243ad402d8866519c1c640179fba43b400488f90a7e43ba006c1010032046c071882d0652005c1658771005a0e14017947f07720da40ee800d006a00ec3d7805921ea07d4052830d0866002429491f680b302549664035805e040400c811b001a1e2c3c380e3105a0ca4016838528fe0da40ee84e1002e0b2c3b882ff0eae26540348067001223e432880a90a520ed4178921d2222045c08a844b083607d40ba91cf014a0af41668fc1235607ec01a817d02c100ee00488f90a5249648878059117251f4206400d81c620b408d8101003200bca3f836907722aac270802d070a0ca470587eb001a1ebc3ce8009279a14a41da925b02161d5c116400d8202006408d802f1c161fac3ef80e3105a0ca4016838528fe0da40ee801705961dc41dc80030d722aac27084d308a20bfc02d8095090a1df451882dd0eb2042c15f83711126225445d897511b2210c215848d078e0f241e583cd0676252425282f10076131416286a1018e206c04887110bea003431e40958eae1c84183830f086602940fa84750011016e70587eb28e21a0490580c50f2e1d5c902402f8236038c4168329005a0e1426980170596063c145802f13f603a41b4402f8f0e046c071882d002e0b2c1458313031e0ca4016838509a61dc4228823110220b6408c80eb01d24b9c464836911321fc41738421015100b608d80e3002e114441682cb0202006419482311022137c9dd80b30fe61e1c0c7828b09aa0c4c08c92e706ee0fb200bc1010032046c071882d00b60a2c194947f0d720da400b82f1063613841df80b3070a134c1e481dd012a0b1435082db063202940dd809d0f0e1e2c0348067104a) (ReplayFast.packedGroup 6 0x3244168d7e819305a43538629019220b469840c9858e1a9c31481130f0205a401380c91b9233ec1d4827122a10326353940d1dae038405f862703861a9c43381bf0c52044c40881690d7a08cc01385c5147a20b46758459074e35942f984e101921a2a090c77507c5009e03483c3024a08540068027012a0f0c0928dcf0d320efc698812101fa372404087750aae005c2bc891112f6069c09c8d7e824b04a404a8027024904a6006812102de04a404a8027105a3662094c21903be067422782710732133c1ed88f10252084c0e88095004e003441681f91b75077e04a802703bd04861dc8221004e0254090882d1ae904964168d088243088404a80270242088c10c83c3039a0efc0068399105a37c46a781ef058211340fc81251b65088e1108027012a20b465242218432009c04a83c3039a322c0068027077e02541e18d311b9e08644b88885251e33ac0fc8b611b450736155827104fa312a0dbc31d0ee605fc13e8267036d06ee7c680f51f2505c67b980f11edd05ae0b8816b01f203d47d84171a4223ebc081922082d73eac071921282b703e48b64157a22a03e48834145a23a08148c240d78d4e10f2066d3cd01831b7c4e89454815f168446a80af039615749e680cd0051020e4068408804f003435e8a41018204e4315821903fa00340fc81f500d2020c0e983c3077e1e0401381cd21b2099c06b81bb0db24422013c3bf01821e0409c862b043207f400681f903ea01a404181d3073209c401390d8827305bc00640279832224c44385f903b2009c2c5844d028a36da092c1250019030610c808303a618ac1e183bf001a0e6409680c1105a04e410c81fd0786003435e81f900d229040fa81c701ba035c83a413987320864041812d001a0efc1e180c1105a056c09c815682b7003435383bf029e1e020abc00d0432020c0e9862b03fa01a435e81f914820e7c0fa815702b644447c280eb2211055e006816b02e20c044c08351222e44740789199222104e607e81cc818302e49df8027089a113c0fc8d788107020c006862b043207f41df86bd03f229040fa8ce3073e0cd43c081d502964442041c083105a030409c408382ae0f0c0068083188605be3538ed702de5032041c157001a07e423b862b043207f41df81f5105a313c6718083089a075419a878121fd055e0ab821904fa0efc1e189f907320884265844d09e223bc44382228443088400642238432162c09cc0690271088641681f919c5055e1e1862b043207f400681f900d207d420f81390336055c09c800d0d7a0f0c1df8cad042a1dc4520878119ce1b640409108843b03ac8864157801a1af41e183bf195a08543b8815720fd030610c83c3077e32b466580c1042908660068667018507ee883910f01d63e0a0f5d26701f23f320f4c0f502063f220f0cfc5020648da0eecf9522de03ac8bb41b7836e32b205dc0bb0d15076e0338f9082cb060413c40d787860efc006878103b607040b2816b02e2260418e81dd04fa099c65680d71fc207fc7f141dd878609144168c43002e139c83041db877e0734138833483b310c40bf41cd87860efc0e4c177042907061eb81c1041607fc7c241c1885e41fa0d9c1b31f210666650819902c3365c0cd8c7a82a304e413382711911051ea0a89c102f5022e778808b08b5035606a814722da03948ba414781ea03c48b4412fa2b64564074915e824f488490880e9243104569a4880e822303a47d6410f81d247da06ad17322d603a48be40cd8e2a024a061c00d00d71af402e8a41018605a40668095011a043c0f687df03f2198406a806b0219043e061816900ba1af40fc80950cc2290404680d5021a09d4153410d98262f7c610810f025d030e06681ed00ba0d9435e810d148220140618362821b03340f687df03f2025408886610219044606681ed06ca2014061c0c309f504360358c2318262f7c5158c2080d720b460d8beb00d630e45138c34819b1af402e8a41018e044409380cd012a023408681c1022904369cc80cd812a02340fc81f5019a05a499c810d024e044406382d9028e05840a88b22828f2fac3b8814b20b5043604a808d03f22fc45eb81dd163a2fb408681f5024e031c0b040cd819a2fcc4168bfa819b03342598bfe819b025404681f903ea1af414f83c501aa033441384c9028e304c15d8bde828f0c4c255882d18362fac0ee82310d6e04340a38e8b03b6099206acb25105a2cc2066c787053e0fdc066810d04ea035460941c180ba22341b141bd8922511a0ddcc890102321a0dccfbb01ca3f120d1d24124ae03ac7e540b5816a068a0d9d17d020645aa0d2c1a503650246186830f086602420d9cf8d1f2603a47c741af9eee18d47c741a5834a45b40759174834b019c08191688347161429c41a18caa00320cfc44104c5065e32f8140832b46645378178830f44543d3911c825f1ae42fa81dd029604bc1b841758cce00320b0c14b20410576330892682a307742828c1b17fa05845f8413f8a0e2dd40ae40ad800202b409f81510276409209fcf87027e3d8a0b0c6a104d23804128411b8102033e0f08ce9273232cc09c8b5706fe05a462480cf045e341440886bd1c52337408d847d09f6079c0618ccf09a20f243b881b8827321cc09c415794821e0209cc1e119d104ce0a5910c823712ec25c817e822f1af400c41158296)))) (q (q (ReplayFast.packedGroup 6 0x1a1c12d816d00c606949f8822e80c7025407680a102ea07d434380690a1a186437186f100c502861228175018602fc076816d0142070430b8185289607b429540a1804e05b412d87a9014204b410290f2848b03b4117d3cd26021bac00e80690a5507b611f81ed2335062e3d7812c817f03b40c58873017d062e0c8816d02ea20340618559030701a404a868700c2143414740bf84f608940c882890ed203b42f9825b02da02fc2e28095279a06940c181f90186091418e81cd105a155c408869d0d6a0e9c9e3822f1885060e0c88289279a15641aa83570ed217cc2958185031609f41f9818284fb05b412d81a5017e1e140ba822503221714061824502a20c740e6882d10221a6440a83a7199509ee0c8878084d70254295416f818606440a88273063a0fd40b740ed804e1a2c0018769004e1a2c0018497046612740c884f904f603b40ec8335039209ac3d48ea884f701a43458237046608d4012816d02ea030c0e283e904f601fc24e84a1012a20042fb81f484f71a2c013816d018609f49a8425b8322009c9ee9415070e014429186e103c602d410986150d1608cc24b84a304f6096a13ec7af0f420f5213dc35b185909de86a827721a507460ea81d1189509de07290d084e7052c0e6426d83fa09a602381f484cf46148bf80f122ed09961068f70820f041c13280f501ca4972132d23501e2491a070c02301c2028a0bcc179217d098688180f1220d097e7c08f7d01ea3e0a12ed1f301d247a2083d269020e495212ad25724d603a49204253a20607fc8574251844a1e020bcd0b701d242c204fc027232e027c0bc4177866a05dc19a8ac904e2072201bc03706c509368c684d7251905be0409232801b05bc00641218242003201ec03d001901ae035800c81af035c00642499dae0032037c06f001902be057800c82bb0574006405780ae0032051c0a300190186030800c848f2354006424397ba003205ec0bd0019031e063800c82ab05540064193832600320acc159001907b60f6800c839f073c0064241a81a003211fc9bd001908e68db800c846351cc006422d952e0032115cfd5001908a65a5800c844f11540064225a5b20032111c9810019088699c800c842b1aec00642138d9600320fcc663001907be32e800c83c71a8c00641d78d7a00320c8c5e70019063e367800c82f71b3400641698d4e003209cc6a5001904b63a880a100ce040c8f3402f8ebe00ba091c447004e084410384271f460594878411d801a1a9439e8ff524fe1e3a08cc0f100ce3f2a04cc68b0c3a0262089d31f0019043e882910d01d2445200cc04f002e0062069c74700ef4bfc013807701a5042e01381948203504406cc0270096036207ec0e51efd03767c882071f5d014e182830d00a651d206dc169020101ee2fa8122803300645c3810b03ce2e8200ccbb300f60174333801880f72d5400c81f9012a2e5403d86b7023a2d04085816917410366028817a81a33814a2f403d80e600f205dd0d321ae03a486840ab9c3225b2045c4330115016e05d805a814b044c09c40a19f3e3e840748fa4807b0f84053402b801a028401e82fb106e05b42f380a50606017439e875710e605648cd878f0ec62004330809503f2179c013835d001602a48db84990922115403083f304c200ac06e80fd20fe18d485d40a1801a179c00580a500df196c36586cd04f2008c0c48e7c808f07e4006403d832220dc0b381d7007a01bc023906901d2416a023c027106e0284068816d008e0bdc055900d24b23b3c8dd40ab81d242748028ed5235502860879204808f059c10f80ab106e0344039816d025a0dac3d7900d245213a4106838b218a46ec02393a30142196c2f440d1a3ae03a48e740a1804e179c0508a7f01a23b6c26d8331057903460c7888d0eb5028601380a08157009c02e85e7076602860de945b01a101be01391ed0f5e490a01ec191106e087c0eb816d02ce009c17082eb023200f43d791ec807b009c170874905d620dc0b68167025a1c14074905b23ee40148d580db243a00f4055940900de13a445288a70aca0e2c430913d00ba0d9406c820d1c7208e485d80a1081e114c9db4119804e0d749029243201a41a48dd84ef065e009c09684fb195a04641c54191906e05b40b3819103ae07bc0f19463223a0294096800d02de081c175922883c703a40f141ef82ce05b401391ed20ae400c8848257014a0b848d2835d065e2f5c17582072429078e013905b2222095c052900523ee0b841ae80db17ae081c175921c83af45bc8c280e922ed06460b6816703ae009c09681e301d2416c8fb9177200a473c0c8911083c7009c0969205230a4034834925928c6475c055873b10d1075e013812d23da415c801916f246244240eb91cc83bf009c0bd41c39ed642a407590a682ef09d40bb823e829f053c8f441bfa43a03ac90a41a7a7164c0c2d2416f80ba179c58d4139827248ea0a7cfa301d647ca09cd25301d63f22094cf9101d645ca092d11722fe08147e44121937a07b453f4113822603940798fb8822748c407c8fc081fb34c46e48dcf1b4608546bf819d0d2e0482064cceb03a2368a035c1690d4e18a4013806b042a34246a783a901fa37b43c0877322a209c40f1406b8d4e053c0b4882d1b921a7406486a70c52044c0b4866700d612d433081f91b9e0ffc6d140c982d2) (q (ReplayFast.packedGroup 6 0x3f4407580f3249249ac0bd8005040a082c89190c7018a188402a8181036a254201ed25f009200f4001926b01ca4924025815c807b07f4002805b224601cc3798e19218e088c807820d047648ac17e920909de052459e846f08c600f4127405b800a07fc10390c72456517c17e82eb00e248248ec906d027a0dac2778257169a2d440de834c8093497c0fe804924d60394924804b00b643842d7906c80b7497c024926b0152009c3d59208809302a40fe8003000a016c924806322461bcc0398bc5218e3864024820d201e088c8de922b04760cdc17e841502fd018e002800303fe081c863922b28be0bac17e82f700e2476490491bd119a41b202dc00503fa000c054804b27ce2f148709277224641b440b81ff040e095c863922b16ba188417e8131027a06d47ff4053a2261bcc85e404da2161bcc85a403b893a125c27b8040805b068c0dc80f901e648da015c003004e02540ca8069005a00ac06c810102ba0964133402d800600b401ac139048100b60ba80c3012a000c1368027032a01a40a380ff005a1e743d787a9006a49440a5806b039900d60ba80c30006203401a8207222e07c488c4035a44a488c017c73d0e2a05648bc402d812a05d40018027024600b440691e0805b000c013825d23f900ae0ba80c3012a000c1368027032a03544068801005603fc002800301aa09dc034802722d645348ae812909d61074177819e8057000c0138095032a03540aa8243039e265407f802c8053019c0788f7080472f440e88c7e8027078c10989c8801f49640758fcc800701a40ba8003005e0644007823302d2088c12487bf1102004c051818503ae1a2a009c003005e092411182250046009c0b98013101a014a009c0470525003e06180030026034c01780270052071c7028ec1001e008c00188730026034c0c8851d005e009c01a802b05f607240ec8177066a235c095858b110a4a3c60c8095021100d60118003032200bc0138173047a200404a81ed00c100a60118003032200bc013802908ee00d40b9823d02f6084c4038801012a0f441a58406806b008c17d80828053000c061802310e6004c06981910a3a00bc0138035007600a401582fb06ba06dc7719149210a15dc1f7403b8006030c0118191005e009c01d40358006030c0118191005e009c01a803b807605cc11e8079001e05ec109880d1002018c345403b8006064401780270136003c03740358046000c00980d30322147401d8029901a0a3a001c05b03220a24009808f00521d7c0118873004e1da4001851d04a201dc0bd8213100205d404a880d01861a2c03081830a1a059c17d804d010605bc1598005006a06ac8ad8635219d023e0c8855880b70644009851d004e016c04780a1241647b48fb80eb1f4e059c2dd90508143023c02d80270322004c28e8023005e1e4c8f7900123f2454c2bb880d09f64794276814b012a3722047c7a90f3a016c0c880130a3a008c0179261249640440758fd302ce41bc17782fb23b63b3c8df405b804600bc01388db264205ca011c027016a02fc01180a101c2016c9024023817e02d40c880130a3a009c01180e1011e1ea47e6924301d64962070c05b0f3a49ca047c0230322004c28e80bf00771ea401540238322004c28e80bf016a00bc01392051ffe47ac01d91f5229e15dc0b3904f004603b487982570296025467d4023804e02d40b3904f017e481402d802f1ffe0644009851d23d615dc8a78eff042605ec345948f1102023c011811f21e6095c0a58cfb03de03840e2945d188d047e0118191043e1b5406180e106da0c7205fc0b50322004c28e80270512034c05f920700ee00ec8fa81670b76413a076c21f0c86062413c40bf83220a2403b80270ed2000c00980d3016a064428e83170f3a13bc92d924501d63f3c0bd821302ce15643bd875f0d1614340d680cf0102088467340b58322004c28e8027017e1da414480b501a706442cc40bf804e02fc3d0802b0142062a05fc02700b6009c3d78797241502d63d787972416025c8f7810301d23ea429b91f880b71e4c3d487a1240d004e0098121005e075c41384910162200411882210322089c04a8175081a2014061805b13821b64147405b804e05bc18b401382f6009c53f8013023e0644090801d09c2075c371802f02e623cc24f84950946016c320852a80271f9c0178027001e004c53f86e10dc606440908417012a20140ba8801081a030c05a80d30d0a14e4047802301c2071405f40d38dc600bc013800f0fce04844028a7f02ea10340618801012a105c0098061044602fe15a80bf025e00d404cc099211d02fe061819102a20c74139808104a502d60ba80c3012a00bc0c8802702e60a3c11e80608027075c0178191004e147c00980111102003c05a817b0d1502d60c8851f002a1b8c13540a1805e034a03bc02f00ed026684580e92111023e109817b0026004429c800f0d15021623581f6809b009c0b38390805f084c0bd804d016a1ba40178095279900be026819127fe009c0b6825b010a00ec3d4802702da0644026802f27fe021412d808f0f3a04b4902408fa4e64984074924a810b200411f406383da060a026c09500c603b40268069100207b4286404d82ea05b40318e0901da1a1c0b180c300d22034403828f030601340c281c50132092c3e2808f080a0b8c042406381da) (ReplayFast.packedGroup 6 0x39c475187e51d59017e1198003011a00dc74183af1d69010e03493f51002017c021830a80bf1ffc400809502ea015c0fa885f0d0619f401480c3031e08cc001803726a201bc7418e711d8a1a247534057846a01a49fa809502ea015c283827903e6504403f830a80af05d442f8e6905a2010c027c3e9018500a604a80690052033404488ab00ee015c02f804f00f902260318028809f00a4455807700ae017c0ba8095018601a404680890822036c0278abd1c0a411c1104089812a00a4034808b01ed00a6455807700be00a4044809280f301e4882821d1f0101e603c80f301f2440a014c02901132004116402980d24fd4455807700ae017c0ba80c300524f7ca1881c726f612f4243407789f605d402b805f012a030c03483b70602022404780a1233201da047c16901450226a18809502ea0c0403480d12332015c02f8175018601a415a9367007e014c101808f021e03d4072910e80ef071c01f8053049e080c027810e80af05d404a80570a0e07d41b68bc480af05d402b805f012a01a40aa84fb0156009c0e3800b027207d48c684bf027e02bc04485a280bf13ec1db8175014a015c03480ab038e0254054860109f6030c05a870905d2203c02f81a5012e083410580771de902d627d83bd02ea029402b80690156071c04a80a90c02030c28381f5049a200418593f5086a069404b8001087e1dc404840b1800617aa055c09502ea108c0fa40a98006026a052c8dd000617ac0bd8175018601a4116943103ce08843f793fd038e45e453f895d097e0a3c9b380e70b49028e11584c1036202aa050c06926ce29fc110409b8a0e2f1204bc28f0c02070c0d282111ee63db40748f6e812305841ee819d0331023e01f840b04060982014c029001d017e28381f508724a6c407402980522af4100820f01e643ea01ecf8301e23e02014c00f00be2af41018f8301e23dfa007c03d005242e407990be8017017400c800b001d0226283815c81071a2c30c80b7101d00a601e802901c642da01fc03f02f101f612f81570206038c882407981fa3df203bc1111f5501ce0d980e302b501c60798067222901be0208eac80bf3ebc7d680f11f61014e02981268093000c0138049029d014e02980e501ea486a02dc003004e0242029d21301e2483a024c04901ca03e47d040499f3e03cc8f340318006009c3d087a923f9007e01387b32409004e001802723fe1ebc933400f9f5e09947c8400b801642ac108908c8017082c107915c80030004005800f003e0292007c00b0002003c7e08fc901e23f32007c00f01c603cc92c400fa4ce019c929400b8002004c018800f00160862006c17b042649e402a86210b2216044e5868b0dc600340c281ef0a55002e029817b0426002c0fe820b009249e431085910b0200343454053a2ee019c8c24049a18a019c85d403182ea007c00081dd0026030c108880d037d007ea1a8175101a02240614013800600047e0809502960232006c055030a2544523400180c60004009800d1f9a106404a88f8801b180408191850006003409b814320d2403403e938a801b040c0a2817b0006143c2f58175001a03ec03e81a68027018c00081e903d50006024800100a601bc02f93ed23ae002c02d8601016244740548425003e22bc459930b278a004c31582150c7e0684a4b858927ea431480691bb11c200c437f86df05524bfc1ee81b0802702c405493ed23ae180488e801f116a110c005801324ce0334537862120d2431409d879e80bf017c037c0012486018e04a8e088093000403192431c125094024406382a602f400892ff0dbe068428e404983de012402e405f8e323824983801103425152000c00100a73ee4003c09500c5000607180070002014c0a9800b0026033431090c10402180488b40538002038c005864b00a6004c0924053a4f20702000c0e30016014c009805b00c618ac0d086490c964fd405491170002341c9f6805f0e0e474c212801f115e22cc98593c50552525c0f283dd218205f44ec406380d2033202dc1ef03f20304114405380ba07e40cb401382f6084c2c080130d1618fc98093cd003a17c2003d16f00a6180488493ed016247340548797084a007c92588b320e623e49e290570c56095c00340538c020122007c00f24863ee40339230801f003c08180e91f810136884911101d24472024d10922de08147dc403f807e03c407a90ae807f42e407290b2807b05c47b84039807a00e401f825501ea03c491b403f8072012401e8003000a00fc074804d243e0bf43d791fa809b081c1068052807f000c01f9217040e0834026403f85fa1ebc8f840398092012c01e8039007e249c054805b0f46495a02dc049009600fc49380a9007200f4078800500c6016c91340638096083410390c3223603144ee807301ae2f1202dc2fd0f4a480a01fc005007a00e4310805b0342180c02493e7009607f40ff820d00c603c49329113243e2f1417582f705fa09e48e891af23f605f41f8803f01de2284453929710ea42740d4905d0476057c8034063a7ce012c913927122360bac17b8bc505fa4754000827924060fc401f80ef02fa2284453929710ea42740d490670476057c805405ba17a03c48614039809200f40a68038809300f402d804903c203a40338fba80b704647e280e324ad01260348097007100f60fe925f007a))) (q (ReplayFast.packedGroup 6 0x52001c0010006001c406809300d20014a0a81df003245cc0ed917c800b000401a40038002001c406809500d2466406681550366090c08580188003031c0018007100a05d40028001001611f401b8113092208e2000c0050002003403481b502ea001c0018223006e2014116400d800a00040038805101a02540ba801700d6030c01c8e530019005e002800302ea00dc008c47d000d0036008843b002e07fc7b74001800a000c003817500d2030c0008233008211cc0e34001800e20340ba800d00060254405808d000a2014034847708d611f40e381b10186086c01c8011002e08140ea8fbf1f863ed40008263050e2e745cb8b83102e2052000c095111a1e8400085830396018200bd10f1efe040c88140118c6a07ec03380e91ef900160018007101a05d4002800b034a003642f800c8017001c0ba806908ee005a002c007100a0014001880d012a00c400582fd011a004400d86350f5e45d200dc7af21ad00464d690cc801700c40038805000a000c406809502ea02340d780c30876019c1dd4009800e02542358032800f02540ba80070016000c00d8011003a069404d806902ea002400580030022006c003801d034a0344010401d812a00240ba8069233218049808e05009d002600d800b001208cc00e80df00461614025401d8012002c11980110036000c003809502ea01a400e8585044e131407b80170349008e008801b000e02540ba8069032603dc010c12f01320144061401d8016084c00481390d16006c04a8069004d004600d8029012a002c001808d0012001c0ba80690022086401d801d04de0a1c010888d004633bc6568771008e107c02685950b06072c0308222804700840058003043200ec00d8009027202540ba80690096161428389548043002c001802902ea00da00ec00b000600a40ba80370016000c0348175012a00a400480110432023400e8ba3003604e4003888d01722d940238771172220540ea809d00da0d044a881f50b2a013200ec21904e2002c001882d16b90046109800302724c049e68037003a0044375823312a214ac2c2868a8037200411f8009001600bc3ab873d1002084c09c8007012a05d40348159047207b4061878f093a1574a4785a5030614ac00e86fa8017001c005800910021d5c0ac811d047d005e0d8945e8017001c00580930c0201f400d8218801705d404a80072332014c00580570432059401e400b82ea030c00380952332014c10380d48013001c04a817500ba00240248023002e05ec0059199003705ac10482070376037200bc009012a466400b821300060124011800902ea0174014809500d2006c037803b0412383a00bc009012a1d2c016804900460254004843302ea01740038069004205ac10484410746016c00b808d1f6e074c08d40498c020022005c09500124c9c8cb817500d205a40bd8e05013e002a011c09500463824004402d80c60022011c00902ea0174003809500d2008403e8003042605ec011801a804f01840c2944b0229008e01d8e828043002404a91988013008400380310012008c0a591028047017c0588031000e002403c83010042008c3d98132804743c407290ee8043001c01880b10012008c02f8079100205d402e8029012a01a40468027004200b4024844d09d611046da8daf010243b2016c06b1b92373c6458081033641e2011d0fd21f6039487c4021812a01ac400880702ea01a403b400980be200440380b1006205d402e8007005202540348071001200b4032808d039a009c010808700921104011807500ef071c17d8a63047101d6256807500ee080c275909e80ef472410b84251b6901260038095011a0bbc010c02109d60122032c06903a60754067807b008e3102016c029012a00b4015808c805b05d402e81d302ea017404a8069005a033a004c17500ba0254034806b03a6033c004802d81020192004c05f016201a40ba805d012a01ac0e980cf100200c40038009074633fc34c802c8013001c400809500d601dc0c6806903a6033c2fa87510d2e1844492890b0012021c00b810480ef01d431a920f040642ba03ad217040642d2016c5f50ea211041fd80750c22249448582ef0013008401682090c6a002203ac18d022501ae035808c80e305d402e802900e2011c20f407182ea01740148095008e032202fc0b1000e017c06a4065808e0e8a02fc0070162014c018817500ba081c02bc0ff021d014610180ba809705ec109809500d2020a01ec03f041a0352018c175012a09a2012c03d1efd007e038910f01c64432009c0130f5a1e9c00f401581fe005420f81d303aa20b46714015830e1e8488b40138062004a003c007012a05d40348025001a012c02880150166013a028c05d13820a3a00ac02502f6084c003809500d216043458051002a14aca2587bd101d01460128007042605ec2c0868b00d205d404a804b001a000ca2a86e30a560074053804f851e030a025c17b0426141ca2a851f0dc616040324025804a05a4120404380a20154111402582ea00a40128037008601440258055001604e40c78ca3026a045a021c069006a147a012c02700d200d40a3400780d24fd4014809502ea08dc119823510be015c0fa800700ee00dc00180d9004a01d40274007812a05d402b81f50d0619f400380290086017c0c7407783ea125c25084031d06) (q (ReplayFast.packedGroup 3 0x4003880b101a02540ba8069002a0044005800908ee11ac23e82f7003202340aa805d2332091c02b80451646438408680ad04ea004c5ed4011802200aa00cd19900ae07fc01f4015800e000440680c701250036003809502ea0212001c001000e203404a80690006003400a8927233206cc03981ba802b02544e8400d800608640008007101a01a400a8093124e010c0008007101a024c02a800f00d24fd4405880502ea08b400687950471005e00f8024802b000c0008007101a01a402c80d4801b024441680ca8007000c00682188027041c1f8803e801b001c4068013001211ac23e8095000e2034009808d0002) (ReplayFast.packedGroup 1 0x175018600240018001000e203404a8069001600140a0851f0db2003400781ff002d002e004800100d200d44e040098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38824 : (runProg 6 (evenMask 217) (s38824,get4 s38824 0) p38824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h56 h64 h79 h80 h84 h100 h103 h108 h120 h124 h126 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R u108 Z3086 108) 124),Z6978,(R u1 Z3 1)⟩,⟨Z567,(R Z4151 u100 100),Z7663,Z567⟩,⟨Z1353,(R Z4969 u100 100),Z1353,Z1353⟩,⟨Z2133,Z5935,Z2133,Z2133⟩⟩,⟨⟨(R u65 Z129 65),Z3434,Z7185,(R u65 Z129 65)⟩,⟨Z791,Z4388,Z791,Z791⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5133,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2319 109),Z6218,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z295,Z3641,Z7349,Z295⟩,⟨(R u84 Z1034 84),Z4652,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5292 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6471,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R Z7464 u80 80),(R u65 Z434 65)⟩,⟨Z1181,(R Z4824 u126 126),Z1181,Z1181⟩,⟨Z1951,Z5603,Z1951,Z1951⟩,⟨(R (R Z2784 u120 120) u126 126),Z6771,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7059,(R u65 Z27 65)⟩,⟨(R u108 Z601 108),(R Z4200 u79 79),Z7706,(R u108 Z601 108)⟩,⟨Z1376,Z5005,Z1376,Z1376⟩,⟨(R u108 Z2177 108),Z6010,(R u108 Z2177 108),(R u108 Z2177 108)⟩⟩,⟨⟨(R u84 Z179 84),Z3488,Z7230,(R u84 Z179 84)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4448,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),(R Z5176 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6286,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z347 u79 79),Z3708,Z7385,(R Z347 u79 79)⟩,⟨(R u93 Z1082 93),Z4738,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1761 u100 100),(R Z5441 u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2555 113),Z6546,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z478,Z4003,Z7523,Z478⟩,⟨Z1209,Z4850,Z1209,Z1209⟩,⟨Z1973,Z5656,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6820,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z7086,(R u1 Z44 1)⟩,⟨Z692,(R Z4232 u79 79),Z7746,Z692⟩,⟨Z1410,(R Z5061 u79 79),Z1410,Z1410⟩,⟨(R u108 Z2218 108),Z6070,(R u108 Z2218 108),(R u108 Z2218 108)⟩⟩,⟨⟨Z249,Z3534,Z7267,Z249⟩,⟨Z953,Z4519,Z953,Z953⟩,⟨(R u93 Z1529 93),(R Z5226 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z6334 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z363,Z3758,(R Z7419 u80 80),Z363⟩,⟨Z1121,Z4759,Z1121,Z1121⟩,⟨Z1822,Z5474,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6617,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z4052,Z7559,Z504⟩,⟨Z1241,Z4906,Z1241,Z1241⟩,⟨(R u39 Z2001 39),(R Z5710 u100 100),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2933 113),Z6851,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z7147,(R u1 Z91 1)⟩,⟨Z747,Z4336,Z7787,Z747⟩,⟨(R u124 Z1443 124),(R Z5100 u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6134,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z275,Z3589,Z7310,Z275⟩,⟨(R u84 Z1018 84),(R Z4556 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5253 u79 79),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),Z6386,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z382,Z3847,(R Z7439 u80 80),Z382⟩,⟨Z1146,Z4800,Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R Z5532 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),(R Z6733 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z534,Z4088,Z7635,Z534⟩,⟨Z1310,(R (R Z4927 u79 79) u100 100),Z1310,Z1310⟩,⟨(R u56 Z2046 56),(R (R Z5772 u100 100) u126 126),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3015,Z6912,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3093 124),Z7011,(R u1 Z10 1)⟩,⟨Z573,Z4164,Z7676,Z573⟩,⟨Z1357,Z4979,Z1357,Z1357⟩,⟨Z2146,Z5958,Z2146,Z2146⟩⟩,⟨⟨Z146,Z3454,(R Z7192 u80 80),Z146⟩,⟨Z795,(R Z4414 u126 126),Z795,Z795⟩,⟨(R u29 Z1474 29),Z5141,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6246,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z299,Z3651,Z7357,Z299⟩,⟨(R u84 Z1038 84),(R Z4668 u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5301 u79 79) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6486,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3978,(R Z7477 u80 80),(R u65 Z447 65)⟩,⟨Z1193,Z4831,Z1193,Z1193⟩,⟨Z1957,(R Z5611 u100 100),Z1957,Z1957⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6781 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R Z3263 u125 125) 127),(R Z7070 u80 80),(R u65 Z31 65)⟩,⟨(R u108 Z611 108),(R Z4207 u79 79),Z7718,(R u108 Z611 108)⟩,⟨Z1383,(R Z5014 u100 100),Z1383,Z1383⟩,⟨Z2187,Z6022,Z2187,Z2187⟩⟩,⟨⟨Z194,Z3495,Z7239,Z194⟩,⟨(R Z907 u20 20),Z4471,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1501 29),(R Z5208 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),(R Z6302 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3716,(R Z7398 u80 80),(R (R Z351 u79 79) u103 103)⟩,⟨Z1101,Z4742,Z1101,Z1101⟩,⟨(R u39 Z1770 39),Z5449,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,Z6558,Z2575,Z2575⟩⟩,⟨⟨Z484,(R Z4010 u100 100),Z7533,Z484⟩,⟨(R u56 Z1216 56),(R Z4857 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1978 39),(R Z5666 u100 100),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6825,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z7092,(R u65 Z64 65)⟩,⟨Z696,(R (R Z4246 u79 79) u126 126),Z7757,Z696⟩,⟨Z1414,(R Z5066 u79 79),Z1414,Z1414⟩,⟨(R u108 Z2223 108),Z6089,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z256,Z3542,Z7285,Z256⟩,⟨(R Z960 u20 20),Z4528,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1553,(R (R Z5233 u79 79) u126 126),Z1553,Z1553⟩,⟨(R Z2457 u44 44),(R Z6342 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z367,Z3767,(R Z7424 u80 80),Z367⟩,⟨Z1128,(R Z4766 u126 126),Z1128,Z1128⟩,⟨Z1830,Z5488,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6658,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z509,Z4062,Z7578,Z509⟩,⟨(R u29 Z1255 29),Z4910,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z5719,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2946,Z6858,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,Z7158,(R u1 Z101 1)⟩,⟨Z779,Z4351,Z7805,Z779⟩,⟨(R u84 Z1447 84),Z5109,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6154,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩⟩,⟨⟨Z282,Z3596,Z7327,Z282⟩,⟨(R u84 Z1022 84),(R Z4568 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1623,(R Z5261 u79 79),Z1623,Z1623⟩,⟨(R u113 Z2511 113),Z6414,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z389,Z3856,(R Z7444 u80 80),Z389⟩,⟨Z1153,Z4804,Z1153,Z1153⟩,⟨Z1931,(R Z5540 u126 126),Z1931,Z1931⟩,⟨Z2734,(R Z6749 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z541,Z4103,Z7644,Z541⟩,⟨Z1319,(R Z4932 u79 79),Z1319,Z1319⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5796,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z6935 u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3115 29) 45),Z7027,(R u65 Z19 65)⟩,⟨Z582,Z4171,Z7689,Z582⟩,⟨Z1362,(R Z4989 u126 126),Z1362,Z1362⟩,⟨(R Z2158 u44 44),Z5974,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨Z163,Z3460,(R Z7197 u80 80),Z163⟩,⟨Z799,Z4426,Z799,Z799⟩,⟨(R u93 Z1484 93),(R Z5148 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6251,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3675,Z7365,(R u39 Z310 39)⟩,⟨Z1042,(R Z4688 u126 126),Z1042,Z1042⟩,⟨Z1723,(R Z5421 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2531 49),Z6502,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z462,(R Z3984 u79 79),(R Z7486 u80 80),Z462⟩,⟨Z1197,Z4838,Z1197,Z1197⟩,⟨Z1963,Z5620,Z1963,Z1963⟩,⟨(R u56 Z2841 56),(R Z6785 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u56 Z3284 56) 64),(R Z7077 u80 80),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4212 u79 79),Z7736,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1394,Z5023,Z1394,Z1394⟩,⟨Z2206,(R Z6042 u80 80),Z2206,Z2206⟩⟩,⟨⟨Z218,Z3501,Z7249,Z218⟩,⟨(R u84 Z922 84),Z4487,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1505 29),(R Z5213 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6310 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z355,Z3724,(R Z7403 u80 80),Z355⟩,⟨Z1108,(R Z4749 u126 126),Z1108,Z1108⟩,⟨Z1789,Z5458,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z489,Z4028,Z7540,Z489⟩,⟨(R u84 Z1228 84),(R (R Z4866 u100 100) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1987 39),Z5675,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2859 56),Z6833,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,Z7113,(R u65 Z68 65)⟩,⟨(R Z720 u80 80),Z4316,Z7770,(R Z720 u80 80)⟩,⟨(R Z1434 u20 20),Z5089,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2235,(R Z6110 u80 80),Z2235,Z2235⟩⟩,⟨⟨Z262,Z3550,(R Z7297 u80 80),Z262⟩,⟨(R u84 Z970 84),Z4533,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1564 29),(R Z5241 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6358,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z371,Z3797,(R Z7429 u80 80),Z371⟩,⟨Z1138,(R Z4773 u79 79),Z1138,Z1138⟩,⟨(R Z1842 u44 44),(R Z5501 u126 126),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2628,Z6678,Z2628,Z2628⟩⟩,⟨⟨Z518,Z4070,Z7603,Z518⟩,⟨(R u93 Z1286 93),Z4915,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5733,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2970 u60 60),Z6872,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,Z7164,(R u65 Z115 65)⟩,⟨Z783,Z4370,Z7815,Z783⟩,⟨Z1451,(R Z5117 u100 100),Z1451,Z1451⟩,⟨(R u45 Z2304 45),(R Z6174 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z287,Z3616,Z7335,Z287⟩,⟨(R u84 Z1026 84),Z4595,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1627,(R (R Z5268 u79 79) u100 100),Z1627,Z1627⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z398,Z3868,(R Z7451 u80 80),Z398⟩,⟨Z1160,(R Z4811 u126 126),Z1160,Z1160⟩,⟨Z1937,Z5554,Z1937,Z1937⟩,⟨(R u56 Z2749 56),Z6756,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4124 u79 79),Z7650,(R Z559 u79 79)⟩,⟨Z1327,Z4954,Z1327,Z1327⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5841 u126 126),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u127 (R u124 Z3031 124) 127),(R Z6943 u80 80),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3170 64),(R Z7053 u80 80),(R u65 Z23 65)⟩,⟨Z593,(R Z4184 u126 126),Z7697,Z593⟩,⟨Z1368,Z4997,Z1368,Z1368⟩,⟨Z2171,Z5990,Z2171,Z2171⟩⟩,⟨⟨(R Z167 u20 20),Z3465,Z7206,(R Z167 u20 20)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4435,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),(R (R Z5155 u100 100) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6270,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3682,Z7373,(R u39 Z320 39)⟩,⟨(R u29 Z1062 29),Z4733,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1737,Z5432,Z1737,Z1737⟩,⟨(R u113 Z2551 113),Z6533,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z471,Z3994,Z7504,Z471⟩,⟨Z1201,Z4843,Z1201,Z1201⟩,⟨Z1968,(R Z5641 u126 126),Z1968,Z1968⟩,⟨(R u56 Z2846 56),(R Z6791 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,Z7082,(R u1 Z40 1)⟩,⟨Z671,(R Z4220 u79 79),Z7742,Z671⟩,⟨Z1406,(R Z5045 u126 126),Z1406,Z1406⟩,⟨(R Z2211 u44 44),Z6054,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3527,Z7259,(R u65 Z233 65)⟩,⟨Z926,(R Z4507 u126 126),Z926,Z926⟩,⟨(R u29 Z1509 29),(R (R Z5220 u79 79) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6318 u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z359,Z3738,(R Z7411 u80 80),Z359⟩,⟨Z1116,Z4755,Z1116,Z1116⟩,⟨(R Z1815 u100 100),(R Z5466 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2590 49),Z6594,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z498,(R Z4042 u126 126),Z7544,Z498⟩,⟨(R u84 Z1233 84),Z4889,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u39 Z1995 39),Z5693,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2916,Z6843,Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z87,Z3368,Z7137,Z87⟩,⟨Z730,Z4328,Z7782,Z730⟩,⟨(R (R Z1439 u20 20) u60 60),Z5093,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 Z2272 108),Z6118,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z268,Z3575,(R Z7302 u80 80),Z268⟩,⟨Z980,(R Z4546 u126 126),Z980,Z980⟩,⟨(R u93 Z1581 93),(R (R Z5248 u79 79) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6370,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z377,Z3829,(R Z7434 u80 80),Z377⟩,⟨Z1142,(R Z4778 u79 79),Z1142,Z1142⟩,⟨(R u45 Z1880 45),(R Z5522 u100 100),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2681,Z6690,Z2681,Z2681⟩⟩,⟨⟨Z525,Z4080,Z7621,Z525⟩,⟨(R u93 Z1299 93),(R Z4923 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z5745 u126 126),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z2987 124),Z6887,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3427,Z7178,(R u65 Z125 65)⟩,⟨Z787,(R Z4381 u100 100),Z7844,Z787⟩,⟨(R u124 Z1455 124),Z5122,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z291,Z3633,Z7343,Z291⟩,⟨(R u84 Z1030 84),(R Z4614 u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5275 u79 79) u100 100) u126 126),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6454,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3876,(R Z7457 u80 80),(R Z404 u80 80)⟩,⟨Z1171,Z4817,Z1171,Z1171⟩,⟨Z1945,(R Z5596 u126 126),Z1945,Z1945⟩,⟨Z2779,Z6767,Z2779,Z2779⟩⟩,⟨⟨(R Z563 u79 79),Z4136,Z7656,(R Z563 u79 79)⟩,⟨Z1345,Z4960,Z1345,Z1345⟩,⟨(R u45 Z2096 45),Z5899,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u127 Z3043 127),Z6953,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3087 124),Z6996,(R u1 Z5 1)⟩,⟨Z568,(R Z4152 u100 100),Z7665,Z568⟩,⟨Z1354,Z4973,Z1354,Z1354⟩,⟨Z2136,Z5939,Z2136,Z2136⟩⟩,⟨⟨(R u65 Z130 65),Z3439,(R Z7189 u80 80),(R u65 Z130 65)⟩,⟨Z792,Z4400,Z792,Z792⟩,⟨(R u29 Z1468 29),(R Z5136 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),(R Z6234 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,Z3642,Z7353,Z296⟩,⟨(R u84 Z1035 84),Z4655,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5293 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6474,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3974,(R Z7466 u80 80),(R u65 Z440 65)⟩,⟨Z1182,Z4826,Z1182,Z1182⟩,⟨Z1953,(R Z5606 u126 126),Z1953,Z1953⟩,⟨(R Z2785 u126 126),Z6773,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7060,(R u65 Z28 65)⟩,⟨Z605,(R Z4202 u79 79),Z7707,Z605⟩,⟨Z1377,Z5006,Z1377,Z1377⟩,⟨(R u108 Z2178 108),Z6014,(R u108 Z2178 108),(R u108 Z2178 108)⟩⟩,⟨⟨(R u84 Z181 84),Z3489,Z7232,(R u84 Z181 84)⟩,⟨Z883,Z4451,Z883,Z883⟩,⟨(R u93 Z1496 93),Z5178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z6294 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3710,Z7386,(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1083 93),Z4739,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1762 u100 100),Z5443,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z480,Z4006,Z7525,Z480⟩,⟨(R u56 Z1210 56),Z4852,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1974,Z5657,Z1974,Z1974⟩,⟨(R u56 Z2852 56),Z6821,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,Z7087,(R u1 Z45 1)⟩,⟨Z693,(R Z4234 u79 79),Z7754,Z693⟩,⟨Z1411,(R Z5062 u79 79),Z1411,Z1411⟩,⟨(R u108 Z2219 108),Z6078,(R u108 Z2219 108),(R u108 Z2219 108)⟩⟩,⟨⟨Z250,Z3536,Z7270,Z250⟩,⟨Z954,Z4520,Z954,Z954⟩,⟨(R u93 Z1531 93),(R Z5228 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2444,(R Z6337 u80 80),Z2444,Z2444⟩⟩,⟨⟨Z364,Z3759,(R Z7420 u80 80),Z364⟩,⟨Z1122,Z4761,Z1122,Z1122⟩,⟨Z1824,Z5475,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6618,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,(R Z4054 u79 79),Z7570,Z506⟩,⟨(R u84 Z1244 84),Z4907,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u39 Z2002 39),(R Z5711 u100 100),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2934 113),Z6853,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3376,Z7148,(R u1 Z92 1)⟩,⟨Z748,Z4346,Z7789,Z748⟩,⟨(R u84 Z1444 84),Z5102,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2281 108),Z6138,(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z276,Z3591,Z7311,Z276⟩,⟨(R u84 Z1019 84),(R Z4562 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1606,(R (R Z5256 u79 79) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6402,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z383,Z3850,(R Z7440 u80 80),Z383⟩,⟨Z1147,Z4801,Z1147,Z1147⟩,⟨(R Z1920 u103 103),Z5533,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6734,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z535,Z4094,Z7638,Z535⟩,⟨Z1315,(R Z4928 u79 79),Z1315,Z1315⟩,⟨(R u56 Z2049 56),(R Z5774 u100 100),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3021 u60 60) u63 63),Z6927,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 (R u108 Z3094 108) 124),Z7014,(R u1 Z11 1)⟩,⟨Z576,Z4167,Z7678,Z576⟩,⟨Z1358,Z4980,Z1358,Z1358⟩,⟨Z2154,Z5962,Z2154,Z2154⟩⟩,⟨⟨Z148,Z3455,(R Z7193 u80 80),Z148⟩,⟨Z796,(R Z4415 u126 126),Z796,Z796⟩,⟨(R u29 Z1476 29),Z5142,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6247,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z300,Z3656,Z7360,Z300⟩,⟨(R u84 Z1039 84),Z4675,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5305 u79 79) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6493,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3980,(R Z7480 u80 80),(R u65 Z452 65)⟩,⟨Z1194,Z4832,Z1194,Z1194⟩,⟨Z1960,(R Z5612 u100 100),Z1960,Z1960⟩,⟨(R u127 Z2828 127),(R Z6782 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u56 Z3278 56) 64),(R Z7071 u80 80),(R u65 Z32 65)⟩,⟨(R Z612 u80 80),(R Z4208 u79 79),Z7721,(R Z612 u80 80)⟩,⟨Z1386,(R Z5015 u100 100),Z1386,Z1386⟩,⟨Z2189,Z6030,Z2189,Z2189⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z7240,(R u1 Z195 1)⟩,⟨Z908,Z4472,Z908,Z908⟩,⟨(R u29 Z1502 29),(R Z5209 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z6303 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3718,(R Z7399 u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨Z1102,Z4744,Z1102,Z1102⟩,⟨(R u39 Z1772 39),(R Z5452 u126 126),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2576 49),Z6562,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z485,(R Z4011 u100 100),Z7534,Z485⟩,⟨(R u56 Z1217 56),(R Z4859 u100 100),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z1982 39),(R Z5667 u100 100),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u56 Z2856 56),Z6829,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z7099,(R u65 Z65 65)⟩,⟨Z714,(R (R Z4247 u79 79) u126 126),Z7759,Z714⟩,⟨Z1416,(R Z5067 u79 79),Z1416,Z1416⟩,⟨(R u108 Z2224 108),Z6094,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z258,Z3543,(R Z7294 u80 80),Z258⟩,⟨(R u84 Z967 84),Z4530,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1554 29),(R Z5236 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2466 108),(R Z6343 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z368,Z3773,(R Z7425 u80 80),Z368⟩,⟨Z1133,(R Z4769 u79 79),Z1133,Z1133⟩,⟨Z1831,(R Z5492 u126 126),Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z6662,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z4064,Z7579,Z510⟩,⟨(R u29 Z1266 29),(R Z4911 u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5720,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2953,Z6861,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3392,Z7159,(R u1 Z102 1)⟩,⟨Z780,(R Z4362 u126 126),Z7806,Z780⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5110,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2298 45),Z6158,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z284,Z3613,Z7332,Z284⟩,⟨(R u84 Z1023 84),(R (R Z4582 u100 100) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u64 Z1624 64),(R Z5262 u79 79),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),Z6418,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z391,Z3857,(R Z7445 u80 80),Z391⟩,⟨Z1154,Z4806,Z1154,Z1154⟩,⟨Z1934,(R Z5545 u100 100),Z1934,Z1934⟩,⟨Z2744,Z6753,Z2744,Z2744⟩⟩,⟨⟨Z546,(R Z4114 u126 126),Z7646,Z546⟩,⟨Z1321,(R (R Z4935 u79 79) u126 126),Z1321,Z1321⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z5800 u126 126),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z6937 u80 80),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3124 29) 45),Z7029,(R u65 Z20 65)⟩,⟨(R Z588 u44 44),Z4172,Z7691,(R Z588 u44 44)⟩,⟨Z1364,Z4991,Z1364,Z1364⟩,⟨(R Z2159 u44 44),Z5978,(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨(R Z164 u20 20),Z3462,(R Z7198 u80 80),(R Z164 u20 20)⟩,⟨Z802,Z4427,Z802,Z802⟩,⟨(R u93 Z1485 93),(R Z5150 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6254,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z314,Z3677,Z7368,Z314⟩,⟨(R u29 Z1044 29),(R Z4702 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1734,Z5425,Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z6510,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z465,Z3990,Z7492,Z465⟩,⟨Z1198,(R Z4839 u100 100),Z1198,Z1198⟩,⟨Z1964,(R Z5623 u126 126),Z1964,Z1964⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6787 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R Z7078 u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4215 u79 79) u100 100),Z7737,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1396,(R Z5027 u126 126),Z1396,Z1396⟩,⟨Z2207,(R Z6043 u80 80),Z2207,Z2207⟩⟩,⟨⟨(R u65 Z221 65),Z3503,Z7251,(R u65 Z221 65)⟩,⟨(R u84 Z923 84),Z4488,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1506 29),(R Z5215 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R Z6311 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z356,Z3733,(R Z7406 u80 80),Z356⟩,⟨Z1111,(R Z4751 u79 79),Z1111,Z1111⟩,⟨(R (R Z1812 u100 100) u103 103),Z5459,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),Z6586,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z491,Z4030,Z7541,Z491⟩,⟨Z1229,(R Z4874 u126 126),Z1229,Z1229⟩,⟨(R u39 Z1989 39),(R Z5678 u126 126),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6834,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,Z7120,(R u65 Z69 65)⟩,⟨(R Z721 u80 80),Z4318,Z7771,(R Z721 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5090,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2241,Z6113,Z2241,Z2241⟩⟩,⟨⟨Z263,Z3566,(R Z7298 u80 80),Z263⟩,⟨(R u84 Z971 84),Z4534,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1565 29),(R Z5242 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6362,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z372,Z3799,(R Z7430 u80 80),Z372⟩,⟨Z1139,(R (R Z4774 u79 79) u100 100),Z1139,Z1139⟩,⟨(R Z1844 u44 44),Z5516,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6681,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z519,Z4074,Z7607,Z519⟩,⟨(R u93 Z1287 93),Z4916,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2037 39),(R Z5736 u126 126),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2975 124),Z6874,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,Z7165,(R u65 Z116 65)⟩,⟨Z784,Z4376,Z7833,Z784⟩,⟨(R u124 Z1452 124),Z5118,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),Z6178,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z288,Z3617,Z7337,Z288⟩,⟨(R u84 Z1027 84),Z4596,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1653 u80 80),(R (R Z5270 u79 79) u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3873,(R Z7453 u80 80),(R Z400 u80 80)⟩,⟨Z1165,Z4814,Z1165,Z1165⟩,⟨Z1940,Z5572,Z1940,Z1940⟩,⟨(R u56 Z2750 56),Z6758,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4130,Z7652,(R Z560 u79 79)⟩,⟨Z1330,Z4955,Z1330,Z1330⟩,⟨Z2083,(R Z5845 u126 126),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3032 124) 127),(R Z6944 u80 80),(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,Z7054,(R u65 Z24 65)⟩,⟨Z594,(R Z4194 u79 79),Z7699,Z594⟩,⟨Z1369,(R Z5000 u126 126),Z1369,Z1369⟩,⟨(R u108 Z2173 108),Z5994,(R u108 Z2173 108),(R u108 Z2173 108)⟩⟩,⟨⟨(R u84 Z173 84),Z3467,Z7207,(R u84 Z173 84)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4442,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),Z5158,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6274,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z321,Z3684,Z7375,Z321⟩,⟨(R u93 Z1070 93),(R Z4734 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,Z5434,Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z472,Z3995,Z7513,Z472⟩,⟨Z1203,Z4844,Z1203,Z1203⟩,⟨Z1969,(R Z5645 u126 126),Z1969,Z1969⟩,⟨(R u56 Z2847 56),Z6794,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,Z7083,(R u1 Z41 1)⟩,⟨Z682,(R Z4227 u79 79),Z7743,Z682⟩,⟨Z1407,(R Z5049 u126 126),Z1407,Z1407⟩,⟨(R Z2212 u44 44),Z6058,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z3528,Z7260,(R u65 Z239 65)⟩,⟨Z927,(R Z4508 u126 126),Z927,Z927⟩,⟨(R u29 Z1510 29),(R Z5222 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R Z6326 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z360,Z3739,(R Z7412 u80 80),Z360⟩,⟨Z1117,Z4756,Z1117,Z1117⟩,⟨(R Z1817 u103 103),(R Z5467 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z6606,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,(R Z4043 u126 126),Z7552,Z500⟩,⟨Z1235,(R Z4892 u126 126),Z1235,Z1235⟩,⟨(R u39 Z1996 39),(R Z5696 u126 126),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2921 113),Z6846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z88,Z3370,Z7140,Z88⟩,⟨Z732,(R Z4330 u100 100),Z7783,Z732⟩,⟨Z1440,Z5095,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6122,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z269,Z3581,(R Z7303 u80 80),Z269⟩,⟨Z988,(R Z4547 u126 126),Z988,Z988⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5249 u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2497 49),Z6371,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z378,Z3830,(R Z7435 u80 80),Z378⟩,⟨Z1143,(R Z4779 u79 79),Z1143,Z1143⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5526,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2682 49),Z6694,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z528,(R Z4082 u100 100),Z7623,Z528⟩,⟨Z1304,(R Z4924 u79 79),Z1304,Z1304⟩,⟨(R u56 Z2042 56),(R Z5756 u100 100),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2988 124),Z6889,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3430,Z7179,(R u65 Z126 65)⟩,⟨Z788,(R Z4382 u100 100),Z7846,Z788⟩,⟨(R u84 Z1456 84),(R Z5125 u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2315 109),Z6202,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z292,Z3635,Z7344,Z292⟩,⟨(R u84 Z1031 84),(R Z4615 u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5279 u79 79),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2520 113),Z6458,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3877,(R Z7459 u80 80),(R Z405 u80 80)⟩,⟨Z1172,Z4819,Z1172,Z1172⟩,⟨Z1946,(R Z5598 u100 100),Z1946,Z1946⟩,⟨(R (R Z2781 u120 120) u126 126),Z6768,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z564 u79 79),Z4144,Z7658,(R Z564 u79 79)⟩,⟨Z1347,(R Z4964 u126 126),Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z5907,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3044 127),Z6971,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R u108 Z3088 108) 124),Z7004,(R u1 Z8 1)⟩,⟨Z570,Z4156,Z7673,Z570⟩,⟨Z1355,Z4974,Z1355,Z1355⟩,⟨Z2144,Z5947,Z2144,Z2144⟩⟩,⟨⟨Z139,Z3451,(R Z7190 u80 80),Z139⟩,⟨Z793,Z4403,Z793,Z793⟩,⟨(R u29 Z1469 29),(R Z5138 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6238,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z297,Z3644,Z7354,Z297⟩,⟨(R u84 Z1036 84),(R Z4666 u126 126),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5296 u79 79) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3975,(R Z7474 u80 80),(R u65 Z441 65)⟩,⟨Z1184,Z4827,Z1184,Z1184⟩,⟨Z1954,(R Z5608 u100 100),Z1954,Z1954⟩,⟨(R (R Z2786 u120 120) u126 126),Z6774,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7068 u80 80),(R u65 Z29 65)⟩,⟨(R u108 Z606 108),(R Z4203 u79 79),Z7708,(R u108 Z606 108)⟩,⟨Z1380,Z5007,Z1380,Z1380⟩,⟨Z2180,Z6017,Z2180,Z2180⟩⟩,⟨⟨(R u84 Z184 84),Z3491,Z7233,(R u84 Z184 84)⟩,⟨(R Z904 u20 20),(R Z4462 u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5181 u126 126),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2357 109),(R Z6295 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3712,Z7388,(R Z349 u103 103)⟩,⟨Z1095,Z4740,Z1095,Z1095⟩,⟨Z1763,(R Z5444 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6554,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z481,Z4007,Z7526,Z481⟩,⟨(R u56 Z1211 56),Z4853,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R u56 Z2853 56),Z6823,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,Z7089,(R u65 Z62 65)⟩,⟨Z694,(R Z4235 u79 79),Z7755,Z694⟩,⟨Z1412,(R (R Z5063 u79 79) u100 100),Z1412,Z1412⟩,⟨(R u108 Z2220 108),Z6082,(R u108 Z2220 108),(R u108 Z2220 108)⟩⟩,⟨⟨Z251,Z3538,Z7278,Z251⟩,⟨(R Z957 u20 20),Z4526,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1532 93),(R Z5229 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2450,(R Z6338 u80 80),Z2450,Z2450⟩⟩,⟨⟨Z365,Z3763,(R Z7421 u80 80),Z365⟩,⟨Z1124,Z4762,Z1124,Z1124⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6622,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z507,(R Z4055 u79 79),Z7572,Z507⟩,⟨(R Z1251 u120 120),Z4908,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2030,(R Z5712 u100 100),Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z6854,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3378,Z7149,(R u1 Z99 1)⟩,⟨Z750,Z4349,Z7794,Z750⟩,⟨Z1445,Z5104,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6146,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z277,Z3594,Z7312,Z277⟩,⟨(R u84 Z1020 84),(R Z4564 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1612,(R (R Z5258 u79 79) u100 100),Z1612,Z1612⟩,⟨(R u113 Z2509 113),Z6409,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z385,Z3854,(R Z7441 u80 80),Z385⟩,⟨Z1148,Z4802,Z1148,Z1148⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z6740,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z536,Z4095,Z7639,Z536⟩,⟨Z1316,(R Z4930 u79 79),Z1316,Z1316⟩,⟨(R u56 Z2050 56),(R (R Z5777 u100 100) u126 126),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z6932 u80 80),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 (R u108 Z3098 108) 124),Z7022,(R u1 Z16 1)⟩,⟨Z577,Z4168,Z7680,Z577⟩,⟨Z1359,(R Z4981 u100 100),Z1359,Z1359⟩,⟨Z2156,Z5966,Z2156,Z2156⟩⟩,⟨⟨Z159,Z3456,(R Z7194 u80 80),Z159⟩,⟨Z797,Z4422,Z797,Z797⟩,⟨(R u29 Z1477 29),Z5143,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6249,Z2329,Z2329⟩⟩,⟨⟨Z308,Z3671,Z7362,Z308⟩,⟨(R u84 Z1040 84),(R Z4686 u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5419,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6494,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,(R Z3982 u79 79),(R Z7481 u80 80),Z459⟩,⟨Z1195,Z4833,Z1195,Z1195⟩,⟨Z1961,(R (R Z5615 u100 100) u126 126),Z1961,Z1961⟩,⟨(R u127 Z2831 127),(R Z6783 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u56 Z3279 56) 64),(R Z7073 u80 80),(R u65 Z34 65)⟩,⟨Z618,(R Z4210 u79 79),Z7725,Z618⟩,⟨Z1390,(R Z5016 u100 100),Z1390,Z1390⟩,⟨Z2203,Z6034,Z2203,Z2203⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z7243,(R u1 Z200 1)⟩,⟨(R u84 Z920 84),(R Z4474 u100 100),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1503 29),(R Z5211 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z6306 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z353,Z3719,(R Z7400 u80 80),Z353⟩,⟨Z1106,Z4745,Z1106,Z1106⟩,⟨(R u39 Z1782 39),(R Z5454 u100 100),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2577 49),Z6570,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z486,(R Z4012 u100 100),Z7536,Z486⟩,⟨(R u56 Z1221 56),(R Z4861 u100 100),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z1983 39),(R (R Z5670 u100 100) u126 126),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6830,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,Z7110,(R u65 Z66 65)⟩,⟨(R Z718 u80 80),(R (R Z4248 u79 79) u126 126),Z7760,(R Z718 u80 80)⟩,⟨Z1419,(R Z5068 u79 79),Z1419,Z1419⟩,⟨(R u108 Z2225 108),Z6102,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z259,Z3546,(R Z7295 u80 80),Z259⟩,⟨(R u84 Z968 84),Z4531,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1555 29),(R (R Z5237 u79 79) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2472 108),Z6350,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z369,Z3793,(R Z7426 u80 80),Z369⟩,⟨Z1135,(R Z4770 u79 79),Z1135,Z1135⟩,⟨Z1834,Z5494,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6666,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z511,Z4065,Z7592,Z511⟩,⟨(R u29 Z1267 29),Z4912,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2034 39),(R Z5723 u126 126),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2964,Z6869,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,Z7161,(R u1 Z103 1)⟩,⟨Z781,(R Z4363 u126 126),Z7808,Z781⟩,⟨(R u124 Z1449 124),(R Z5113 u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2299 45),Z6162,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z285,Z3614,Z7333,Z285⟩,⟨(R u84 Z1024 84),(R (R Z4583 u100 100) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u64 Z1625 64),(R Z5263 u79 79),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z392,Z3861,(R Z7447 u80 80),Z392⟩,⟨Z1155,Z4807,Z1155,Z1155⟩,⟨Z1935,(R Z5546 u100 100),Z1935,Z1935⟩,⟨(R u56 Z2745 56),Z6754,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z548,(R Z4115 u126 126),Z7647,Z548⟩,⟨Z1322,Z4952,Z1322,Z1322⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5805 u126 126),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3029 124),(R Z6938 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3125 29) 45),(R Z7038 u80 80),(R u65 Z21 65)⟩,⟨(R Z590 u44 44),(R Z4182 u126 126),Z7692,(R Z590 u44 44)⟩,⟨Z1365,(R Z4992 u100 100),Z1365,Z1365⟩,⟨(R u108 Z2164 108),Z5982,(R u108 Z2164 108),(R u108 Z2164 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3463,(R Z7199 u80 80),(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4430 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5151 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6258,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u39 Z315 39),Z3679,Z7371,(R u39 Z315 39)⟩,⟨(R u29 Z1056 29),(R Z4703 u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1735,Z5426,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z466,Z3991,Z7493,Z466⟩,⟨Z1199,Z4840,Z1199,Z1199⟩,⟨Z1966,Z5632,Z1966,Z1966⟩,⟨(R u56 Z2844 56),(R Z6788 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R Z7079 u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4216 u79 79) u100 100),Z7738,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1402,(R Z5040 u126 126),Z1402,Z1402⟩,⟨Z2209,Z6046,Z2209,Z2209⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z7255,(R u65 Z227 65)⟩,⟨(R u84 Z924 84),Z4495,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1507 29),(R Z5216 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6314 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z357,Z3735,(R Z7408 u80 80),Z357⟩,⟨Z1112,Z4753,Z1112,Z1112⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5462 u126 126),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2588 49),Z6589,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z496,Z4031,Z7542,Z496⟩,⟨Z1230,Z4883,Z1230,Z1230⟩,⟨(R u39 Z1990 39),Z5687,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2863 56),Z6839,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,Z7129,(R u65 Z70 65)⟩,⟨Z722,Z4326,Z7773,Z722⟩,⟨(R (R Z1437 u20 20) u60 60),Z5091,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2269 108),Z6114,(R u108 Z2269 108),(R u108 Z2269 108)⟩⟩,⟨⟨Z265,Z3570,(R Z7299 u80 80),Z265⟩,⟨(R u84 Z972 84),Z4535,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u29 Z1567 29),(R (R Z5245 u79 79) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6366,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z373,Z3800,(R Z7431 u80 80),Z373⟩,⟨Z1140,(R Z4775 u79 79),Z1140,Z1140⟩,⟨Z1871,(R Z5519 u126 126),Z1871,Z1871⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6682,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z522,Z4078,Z7610,Z522⟩,⟨(R u93 Z1292 93),(R Z4919 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5738,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2976 124),Z6876,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R Z7173 u80 80),(R u65 Z117 65)⟩,⟨Z785,Z4378,Z7835,Z785⟩,⟨(R u84 Z1453 84),Z5120,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2312 45),Z6186,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z289,Z3620,Z7338,Z289⟩,⟨(R u84 Z1028 84),Z4599,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1654 u128 128),(R (R Z5271 u79 79) u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),Z6450,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3874,(R Z7455 u80 80),(R Z401 u80 80)⟩,⟨Z1167,Z4815,Z1167,Z1167⟩,⟨Z1942,(R Z5575 u126 126),Z1942,Z1942⟩,⟨Z2754,Z6759,Z2754,Z2754⟩⟩,⟨⟨(R Z561 u79 79),Z4132,Z7654,(R Z561 u79 79)⟩,⟨Z1332,(R Z4956 u100 100),Z1332,Z1332⟩,⟨(R u45 Z2084 45),(R Z5855 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),Z6950,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3254 127),Z7056,(R u65 Z25 65)⟩,⟨(R u108 Z595 108),(R Z4196 u79 79),Z7700,(R u108 Z595 108)⟩,⟨Z1370,(R Z5002 u100 100),Z1370,Z1370⟩,⟨(R u108 Z2175 108),Z5998,(R u108 Z2175 108),(R u108 Z2175 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3471,Z7209,(R u84 Z175 84)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4444,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5163 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6278,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z329,Z3688,Z7383,Z329⟩,⟨(R u93 Z1076 93),Z4736,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1759 u100 100),Z5436,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2553 113),Z6538,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,Z3996,Z7514,Z475⟩,⟨Z1204,(R Z4847 u126 126),Z1204,Z1204⟩,⟨Z1971,(R Z5653 u100 100),Z1971,Z1971⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6798,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,Z7084,(R u1 Z42 1)⟩,⟨Z685,(R Z4228 u79 79),Z7744,Z685⟩,⟨Z1408,(R Z5058 u79 79),Z1408,Z1408⟩,⟨Z2215,Z6062,Z2215,Z2215⟩⟩,⟨⟨Z244,Z3531,Z7263,Z244⟩,⟨Z934,(R Z4516 u100 100),Z934,Z934⟩,⟨(R u93 Z1527 93),(R Z5224 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6330 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z361,Z3741,(R Z7413 u80 80),Z361⟩,⟨Z1118,Z4757,Z1118,Z1118⟩,⟨Z1819,(R Z5468 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6610,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,(R Z4044 u126 126),Z7555,Z501⟩,⟨(R u84 Z1238 84),(R Z4896 u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z1998 39),(R Z5700 u126 126),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2927 113),Z6848,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,Z7143,(R u1 Z89 1)⟩,⟨Z745,(R Z4332 u100 100),Z7784,Z745⟩,⟨(R u84 Z1441 84),Z5096,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2275 108),Z6126,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z270,Z3582,(R Z7305 u80 80),Z270⟩,⟨(R u84 Z1016 84),(R Z4548 u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1590 93),(R Z5251 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z379,Z3840,(R Z7436 u80 80),Z379⟩,⟨Z1144,(R (R Z4782 u79 79) u126 126),Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z5527,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R Z6716 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,(R Z4084 u100 100),Z7625,Z531⟩,⟨Z1307,(R Z4925 u79 79),Z1307,Z1307⟩,⟨(R u56 Z2044 56),(R (R Z5759 u100 100) u126 126),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2997 u126 126),Z6893,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z7180,(R u65 Z127 65)⟩,⟨Z789,(R Z4383 u100 100),Z789,Z789⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5128 u100 100),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z293,Z3637,Z7345,Z293⟩,⟨(R u84 Z1032 84),(R Z4616 u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5280 u79 79),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2521 113),Z6462,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z406,Z3878,(R Z7462 u80 80),Z406⟩,⟨Z1173,Z4820,Z1173,Z1173⟩,⟨Z1948,Z5601,Z1948,Z1948⟩,⟨(R (R Z2782 u120 120) u126 126),Z6769,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z565,Z4146,Z7661,Z565⟩,⟨Z1348,Z4967,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z5915,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3080 124),Z6974,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R u108 Z3092 108) 124),Z7007,(R u1 Z9 1)⟩,⟨Z571,Z4163,Z7674,Z571⟩,⟨Z1356,(R Z4977 u126 126),Z1356,Z1356⟩,⟨Z2145,Z5954,Z2145,Z2145⟩⟩,⟨⟨Z141,Z3452,(R Z7191 u80 80),Z141⟩,⟨Z794,Z4404,Z794,Z794⟩,⟨(R u29 Z1470 29),Z5139,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6242,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z298,Z3649,Z7356,Z298⟩,⟨(R u84 Z1037 84),(R Z4667 u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5298 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6482,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3976,(R Z7475 u80 80),(R u65 Z446 65)⟩,⟨Z1192,Z4829,Z1192,Z1192⟩,⟨Z1956,(R Z5610 u100 100),Z1956,Z1956⟩,⟨Z2787,(R Z6779 u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7069 u80 80),(R u65 Z30 65)⟩,⟨(R u108 Z607 108),(R Z4204 u79 79),Z7710,(R u108 Z607 108)⟩,⟨Z1381,(R Z5010 u126 126),Z1381,Z1381⟩,⟨Z2182,Z6018,Z2182,Z2182⟩⟩,⟨⟨(R Z189 u100 100),Z3493,Z7238,(R Z189 u100 100)⟩,⟨(R Z906 u20 20),Z4470,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1500,(R Z5185 u126 126),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z6298 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3715,Z7390,(R (R Z350 u79 79) u103 103)⟩,⟨Z1096,(R Z4741 u100 100),Z1096,Z1096⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6557,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z483,Z4008,Z7531,Z483⟩,⟨Z1215,Z4854,Z1215,Z1215⟩,⟨Z1976,(R Z5661 u126 126),Z1976,Z1976⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6824,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z7091,(R u65 Z63 65)⟩,⟨Z695,(R Z4236 u79 79),Z7756,Z695⟩,⟨Z1413,(R Z5064 u79 79),Z1413,Z1413⟩,⟨(R u108 Z2222 108),Z6086,(R u108 Z2222 108),(R u108 Z2222 108)⟩⟩,⟨⟨Z255,Z3540,Z7281,Z255⟩,⟨(R Z959 u20 20),Z4527,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1534 93),(R Z5230 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u64 Z2455 64),(R Z6341 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z366,Z3765,(R Z7423 u80 80),Z366⟩,⟨Z1127,Z4763,Z1127,Z1127⟩,⟨Z1828,(R Z5479 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2613 113),Z6654,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z508,(R Z4056 u79 79),Z7573,Z508⟩,⟨Z1254,Z4909,Z1254,Z1254⟩,⟨(R u39 Z2031 39),(R (R Z5715 u100 100) u126 126),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2942 u125 125),Z6857,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,Z7150,(R u1 Z100 1)⟩,⟨Z778,Z4350,Z7803,Z778⟩,⟨(R u124 Z1446 124),Z5108,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6150,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z281,Z3595,Z7315,Z281⟩,⟨(R u84 Z1021 84),(R Z4567 u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1620,(R Z5259 u79 79),Z1620,Z1620⟩,⟨(R u113 Z2510 113),Z6410,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z386,Z3855,(R Z7442 u80 80),Z386⟩,⟨Z1149,(R Z4803 u100 100),Z1149,Z1149⟩,⟨Z1925,Z5537,Z1925,Z1925⟩,⟨(R Z2731 u125 125),Z6748,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z537,Z4102,Z7643,Z537⟩,⟨Z1318,(R Z4931 u79 79),Z1318,Z1318⟩,⟨Z2071,(R (R Z5781 u100 100) u126 126),Z2071,Z2071⟩,⟨(R Z3023 u60 60),(R Z6934 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 Z3100 124) u128 128),Z7025,(R u1 Z18 1)⟩,⟨Z579,Z4170,Z7688,Z579⟩,⟨Z1360,Z4985,Z1360,Z1360⟩,⟨(R Z2157 u44 44),(R Z5970 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨(R Z162 u20 20),Z3458,(R Z7196 u80 80),(R Z162 u20 20)⟩,⟨Z798,Z4424,Z798,Z798⟩,⟨(R u29 Z1483 29),(R Z5146 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6250,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3672,Z7364,(R u39 Z309 39)⟩,⟨(R u84 Z1041 84),(R Z4687 u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6498,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z460,(R Z3983 u79 79),(R Z7484 u80 80),Z460⟩,⟨Z1196,(R Z4836 u126 126),Z1196,Z1196⟩,⟨Z1962,Z5618,Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6784 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3280 64),(R Z7074 u80 80),Z35⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4211 u79 79),Z7733,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1393,(R (R Z5019 u100 100) u126 126),Z1393,Z1393⟩,⟨Z2204,Z6038,Z2204,Z2204⟩⟩,⟨⟨(R u1 Z206 1),Z3500,Z7248,(R u1 Z206 1)⟩,⟨(R u84 Z921 84),(R Z4476 u100 100),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1504 29),(R (R Z5212 u79 79) u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z6309 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z354,Z3721,(R Z7402 u80 80),Z354⟩,⟨Z1107,Z4746,Z1107,Z1107⟩,⟨(R u39 Z1783 39),Z5455,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,Z4022,Z7537,Z488⟩,⟨(R Z1222 u20 20),(R Z4863 u100 100),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z1984 39),Z5674,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6831,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,Z7112,(R u65 Z67 65)⟩,⟨(R Z719 u80 80),Z4314,Z7761,(R Z719 u80 80)⟩,⟨Z1425,(R (R Z5071 u79 79) u126 126),Z1425,Z1425⟩,⟨Z2231,Z6106,Z2231,Z2231⟩⟩,⟨⟨Z261,Z3547,(R Z7296 u80 80),Z261⟩,⟨(R u84 Z969 84),Z4532,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1556 29),(R Z5240 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6354,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z370,Z3794,(R Z7428 u80 80),Z370⟩,⟨Z1137,(R Z4772 u79 79),Z1137,Z1137⟩,⟨Z1837,(R Z5497 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6674,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z4066,Z7600,Z512⟩,⟨(R u93 Z1281 93),Z4914,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),Z5732,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2965,Z6870,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z7163,(R u1 Z104 1)⟩,⟨Z782,(R Z4364 u126 126),Z7810,Z782⟩,⟨(R u84 Z1450 84),Z5116,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z6170,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z286,Z3615,Z7334,Z286⟩,⟨(R u84 Z1025 84),(R (R Z4584 u100 100) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u64 Z1626 64),(R (R Z5266 u79 79) u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z395,Z3866,(R Z7448 u80 80),Z395⟩,⟨Z1158,Z4808,Z1158,Z1158⟩,⟨Z1936,(R (R Z5549 u100 100) u126 126),Z1936,Z1936⟩,⟨(R u56 Z2748 56),Z6755,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z554,(R Z4122 u79 79),Z7648,Z554⟩,⟨Z1323,Z4953,Z1323,Z1323⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5809 u126 126),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z6941 u80 80),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3169 64),Z7039,(R u65 Z22 65)⟩,⟨(R Z591 u44 44),(R Z4183 u126 126),Z7695,(R Z591 u44 44)⟩,⟨Z1367,Z4993,Z1367,Z1367⟩,⟨(R u108 Z2166 108),Z5986,(R u108 Z2166 108),(R u108 Z2166 108)⟩⟩,⟨⟨(R Z166 u20 20),Z3464,(R Z7200 u80 80),(R Z166 u20 20)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4432 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),(R Z5152 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6262,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u39 Z318 39),Z3680,Z7372,(R u39 Z318 39)⟩,⟨(R u29 Z1057 29),(R Z4704 u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1736,(R Z5429 u126 126),Z1736,Z1736⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z469,Z3992,Z7503,Z469⟩,⟨Z1200,Z4842,Z1200,Z1200⟩,⟨Z1967,(R Z5636 u126 126),Z1967,Z1967⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6790 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R Z7080 u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4219 u79 79),Z7739,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨(R Z2210 u44 44),Z6050,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z7257,(R u65 Z232 65)⟩,⟨(R u84 Z925 84),(R Z4506 u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1508 29),(R Z5217 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z6315 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z358,Z3737,(R Z7409 u80 80),Z358⟩,⟨Z1114,Z4754,Z1114,Z1114⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5464 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z497,Z4032,Z7543,Z497⟩,⟨(R u84 Z1232 84),(R Z4887 u126 126),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u39 Z1994 39),(R Z5691 u126 126),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2895 49),Z6840,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3366,Z7132,(R u65 Z71 65)⟩,⟨Z729,Z4327,Z7774,Z729⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5092 u100 100),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6115,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z267,Z3572,(R Z7301 u80 80),Z267⟩,⟨Z979,Z4536,Z979,Z979⟩,⟨(R u93 Z1580 93),(R Z5247 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z6369,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z374,Z3823,(R Z7432 u80 80),Z374⟩,⟨Z1141,(R Z4777 u79 79),Z1141,Z1141⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5521,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6683,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z524,Z4079,Z7618,Z524⟩,⟨(R u93 Z1293 93),(R Z4922 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2039 39),(R Z5741 u126 126),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2986 124),(R Z6886 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,Z7177,(R u65 Z118 65)⟩,⟨Z786,Z4379,Z7840,Z786⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5121,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z290,Z3632,Z7339,Z290⟩,⟨(R u84 Z1029 84),Z4603,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5272 u79 79) u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6451,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z402,Z3875,(R Z7456 u80 80),Z402⟩,⟨Z1169,(R Z4816 u100 100),Z1169,Z1169⟩,⟨Z1943,(R Z5579 u126 126),Z1943,Z1943⟩,⟨Z2770,(R Z6764 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z562,Z4134,Z7655,Z562⟩,⟨Z1336,Z4957,Z1336,Z1336⟩,⟨(R u45 Z2095 45),Z5879,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 Z3038 127),Z6951,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3255 127),Z7057,(R u65 Z26 65)⟩,⟨(R u108 Z600 108),(R Z4198 u79 79),Z7703,(R u108 Z600 108)⟩,⟨Z1374,Z5003,Z1374,Z1374⟩,⟨(R u108 Z2176 108),Z6006,(R u108 Z2176 108),(R u108 Z2176 108)⟩⟩,⟨⟨Z178,Z3472,Z7228,Z178⟩,⟨(R u113 (R u65 Z875 65) 113),Z4446,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z5172,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6282,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z332,Z3707,Z7384,Z332⟩,⟨(R u93 Z1077 93),Z4737,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1760 u100 100),Z5438,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2554 113),Z6545,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z476,Z3998,Z7522,Z476⟩,⟨(R u56 Z1205 56),(R Z4849 u100 100),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1972,Z5654,Z1972,Z1972⟩,⟨(R u56 Z2850 56),Z6819,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,Z7085,(R u1 Z43 1)⟩,⟨Z686,(R Z4231 u79 79),Z7745,Z686⟩,⟨Z1409,(R Z5059 u79 79),Z1409,Z1409⟩,⟨(R u108 Z2217 108),Z6066,(R u108 Z2217 108),(R u108 Z2217 108)⟩⟩,⟨⟨Z247,Z3533,Z7266,Z247⟩,⟨Z936,Z4518,Z936,Z936⟩,⟨(R u93 Z1528 93),(R (R Z5225 u79 79) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6331 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z362,Z3756,(R Z7414 u80 80),Z362⟩,⟨Z1119,(R Z4758 u100 100),Z1119,Z1119⟩,⟨Z1821,(R (R Z5471 u100 100) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6614,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z4050,Z7557,Z502⟩,⟨(R u84 Z1239 84),(R Z4904 u79 79),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u39 Z1999 39),(R Z5708 u100 100),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2928 113),Z6850,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,Z7146,(R u1 Z90 1)⟩,⟨Z746,Z4334,Z7785,Z746⟩,⟨Z1442,Z5097,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6130,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z273,Z3585,Z7308,Z273⟩,⟨(R u84 Z1017 84),(R Z4553 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5252 u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2506 113),Z6382,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z380,Z3841,(R Z7438 u80 80),Z380⟩,⟨Z1145,Z4799,Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R Z5530 u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6723,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z533,Z4086,Z7634,Z533⟩,⟨Z1309,(R Z4926 u79 79),Z1309,Z1309⟩,⟨Z2045,(R Z5768 u100 100),Z2045,Z2045⟩,⟨Z2999,(R Z6902 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,Z7183,(R u65 Z128 65)⟩,⟨Z790,(R Z4384 u100 100),Z790,Z790⟩,⟨(R u124 Z1458 124),Z5132,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6214,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z294,Z3639,Z7348,Z294⟩,⟨(R u84 Z1033 84),Z4651,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5283 u79 79) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6470,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z408 1),Z3879,(R Z7463 u80 80),(R u1 Z408 1)⟩,⟨Z1180,Z4821,Z1180,Z1180⟩,⟨Z1949,Z5602,Z1949,Z1949⟩,⟨(R Z2783 u120 120),Z6770,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z566,Z4148,Z7662,Z566⟩,⟨Z1349,Z4968,Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z5923,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6976,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38824 ok38824)
