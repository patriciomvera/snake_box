import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s34831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 9076689887159191650340) (lf 57349)) (node (lf 990895282651873420) (lf 138550545244212) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 1135024765116530728) (lf 1564851) (lf 1564851)) (node (lf 5973286937) (lf 1071975468972752984) (lf 5973286937) (lf 5973286937))) (node (node (lf 11208417415) (lf 3539273) (lf 8707800060372300988486) (lf 11208417415)) (node (lf 2751782921) (lf 7526983234382605828120) (lf 2751782921) (lf 2751782921)) (node (lf 11953940561512599404548) (lf 7379517383576880857140) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925349) (lf 8781541966586139164680) (lf 1925349) (lf 1925349))) (node (node (lf 1171595) (lf 774704902311346204) (lf 1171595) (lf 1171595)) (node (lf 131403384971431) (lf 7527028272577902870556) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 1098963530357309448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108407095464) (lf 8707800032884510294036) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 87421443301511) (lf 1008913530189774888) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 7527055295275178770462) (lf 105015777091751) (lf 105015777091751)) (node (lf 1712333) (lf 15570526312) (lf 1712333) (lf 1712333)) (node (lf 16577781975) (lf 129754720993336) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3359007) (lf 8707755006783841157158) (lf 1335431)) (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 7084369473998944649260) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608356753915930) (lf 81372987424776) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10268778629) (lf 3440993) (lf 9076770976141740277840) (lf 10268778629)) (node (lf 92919941079177) (lf 7895981166252251250712) (lf 92919941079177) (lf 92919941079177)) (node (lf 118210990497927) (lf 7379562420672666271798) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 1153051256106614792) (lf 7047258181) (lf 7047258181))) (node (node (lf 9530605704) (lf 963856087936163868) (lf 9530605704) (lf 9530605704)) (node (lf 368681) (lf 7527055294175667142684) (lf 368681) (lf 368681)) (node (lf 59928820162629) (lf 1062934733606715404) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 7969732112650693017622) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026202252887867526) (lf 900814488306475052) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 8265006123018195828766) (lf 1515577) (lf 1515577)) (node (lf 14564352149) (lf 1071946881670430756) (lf 14564352149) (lf 14564352149)) (node (lf 1693418338862694456) (lf 129755660517446) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 7969930289725995352120) (lf 2483200005)) (node (lf 125905692565637) (lf 1008916280780783688) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 1135019267826745388) (lf 12953575599) (lf 12953575599)) (node (lf 1810637) (lf 127552476479496) (lf 1810637) (lf 1810637))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 1135006072344838168) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 7896107289032050409536) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 129751902421006) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004497941) (lf 819741998096760862) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 1135012669683138588) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960662733) (lf 1098963530759962638) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958063) (lf 8707800033984021921814) (lf 1958063) (lf 1958063))) (node (node (lf 10330573028832560988168) (lf 819750800632234030) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543145) (lf 7527046293573482151976) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269854576788) (lf 891813889544077368) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 140753999085758) (lf 130857453863016) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1153030369411907652) (lf 1543577607)) (node (lf 100616656707719) (lf 138553498271811) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922748) (lf 1135007173332877358) (lf 140750441922748) (lf 140750441922748)) (node (lf 1585320401457315920) (lf 8707610875103090622472) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13758472325) (lf 864774695835664408) (lf 13758472325) (lf 13758472325)) (node (lf 130303739076749) (lf 1135024764042788888) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 1135030265090670668) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 7969930266636251168782) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537312389) (lf 138551552622622) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 7527028273677414498334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040681671) (lf 936833944711200790) (lf 16040681671) (lf 16040681671)) (node (lf 7852679221) (lf 135250937036836) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850651272) (lf 1008901980485435427) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495894168) (lf 7084369471799921393704) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 118211661586583) (lf 936857584546742342) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 7969741127546529169444) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 7674674288259443916838) (lf 155655)) (node (lf 10551960965571011592206) (lf 900819991971561526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466523) (lf 7084333445201925619756) (lf 1466523) (lf 1466523)) (node (lf 123709622509721) (lf 1099005862830047336) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1122313) (lf 3359063) (lf 1153035867104346182) (lf 1122313)) (node (lf 57727112241161) (lf 6346436649659320827928) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369609413) (lf 7379562419573154644020) (lf 15369609413) (lf 15369609413)) (node (lf 1925351) (lf 7969930263337716285448) (lf 1925351) (lf 1925351))) (node (node (lf 11745353871) (lf 878297595318222876) (lf 11745353871) (lf 11745353871)) (node (lf 855780147877691534) (lf 6641602571436743295004) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262142083443769480) (lf 698136016963354636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 91269531746326) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879239) (lf 783720896249823267) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 7084360459103108497438) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432137) (lf 16375570548) (lf 14027432137) (lf 14027432137)) (node (lf 7986913385) (lf 108864805060676) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597579) (lf 3490079) (lf 9002947947960004640806) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 1008911880586788928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 1135007173198659628) (lf 16980091061) (lf 16980091061)) (node (lf 1728715) (lf 7674512142180183867400) (lf 1728715) (lf 1728715))) (node (node (lf 11342651529) (lf 3539297) (lf 1153049061915164752) (lf 11342651529)) (node (lf 128104447402121) (lf 6715398552731947221016) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1135012671427969078) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549))) (node (node (lf 13959807112) (lf 138549405122588) (lf 13959807112) (lf 13959807112)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 140747891376140) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 8707610882799672016918) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 1135017067863932958) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443482329) (lf 828753601303609382) (lf 16443482329) (lf 16443482329)) (node (lf 141304224719085) (lf 127557308317776) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 1153035866164822072) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 963882476215304259) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 6715425586424339398702) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 17180983304) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957888517) (lf 3416479) (lf 24740957888517) (lf 24740957888517)) (node (lf 15772016811) (lf 8264961083723387158552) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 8265060184905422045248) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 7231862345302922264590) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516071190675) (lf 878307491057238046) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 1135017067729715228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 738675560972320788) (lf 130305886822541) (lf 130305886822541)) (node (lf 909393) (lf 8781623039076013375510) (lf 909393) (lf 909393))) (node (node (lf 101715094462601) (lf 864786796906020910) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 6715398561528040243240) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426915254295) (lf 1098979474550980664) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249050849) (lf 134156257230956) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 8781587035567761784900) (lf 2617368583)) (node (lf 127005875364007) (lf 6420169582758764707864) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 1153022668803866632) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293049477) (lf 918817891968114712) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 6420178592157042720796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 10402988040) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 810740296400142376) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 130855844004038) (lf 11007123492) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104664576181) (lf 118758396592166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 138550143377454) (lf 1302683) (lf 1302683)) (node (lf 499739) (lf 1135007172930224168) (lf 499739) (lf 499739)) (node (lf 1108004270019068054) (lf 1062958374113345606) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3547567) (lf 7969822192339821985828) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 1008913531129298998) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 8264925065921484406828) (lf 4362575925) (lf 4362575925)) (node (lf 14564270233) (lf 1108016360619688046) (lf 14564270233) (lf 14564270233))) (node (node (lf 9740205143286557491204) (lf 3539287) (lf 9076770970644182138950) (lf 9740205143286557491204)) (node (lf 31338833158153) (lf 7379454317788934766616) (lf 31338833158153) (lf 31338833158153)) (node (lf 56630687899719) (lf 1135012671293751348) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 819740898585133084) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 7527046286976412385308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679563) (lf 738675560435449868) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 114359276273686) (lf 1941613) (lf 1941613))) (node (node (lf 118209782145171) (lf 810742501865848876) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 7084369466302363254814) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 747687708499165220) (lf 1761491) (lf 1761491)) (node (lf 7986815033) (lf 129755526299716) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1089541) (lf 3227941) (lf 8781713119864653971494) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 138551351337024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7969669054559328321544) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 9003083079038570184784) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 7895990173451506008088) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 1135017069474545718) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1153029266142167052) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 774706001822973982) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 1135006072613273628) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 747682759824424974) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 7969822184643240591382) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 1008913530458210348) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655833) (lf 8265105202209998159902) (lf 3825655833) (lf 3825655833)) (node (lf 16443449493) (lf 972868789379727398) (lf 16443449493) (lf 16443449493)) (node (lf 1153060609204256956) (lf 17181573200) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 9076843020541638803512) (lf 11074117765)) (node (lf 30239724216359) (lf 138552156643404) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564831) (lf 7896017207143898185774) (lf 1564831) (lf 1564831)) (node (lf 6376054815) (lf 8707601867903835865096) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887797121270128132100) (lf 756688304778575896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7315234853) (lf 7896071238244798824472) (lf 7315234853) (lf 7315234853)) (node (lf 57730333745161) (lf 1135030264285364288) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 7674593210272011567118) (lf 6912794663) (lf 6912794663))) (node (node (lf 12147925139) (lf 918821190502998046) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 1135024764311224348) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 891797948303196180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657385143260479568) (lf 107763145932836) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 119307280490633) (lf 900815593925050414) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 8264925063722461151272) (lf 101717107875993) (lf 101717107875993)) (node (lf 103366625961301253300994070) (lf 972885282054144068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304157438144) (lf 135255903092846) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 8560262135479863541828) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 7895909108658213191704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 1135017068937674798) (lf 1630403) (lf 1630403)) (node (lf 140752589652176) (lf 8560172030501967134728) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7526983236581629083676) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 882790748243132424) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 129752305074196) (lf 7047028777) (lf 7047028777))) (node (node (lf 30238650327059) (lf 878307491728326696) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 130855441318030) (lf 13154607172) (lf 130855441318030) (lf 130855441318030)) (node (lf 16980549813) (lf 134151559610406) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164980977407000588) (lf 864790088998453300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1007679) (lf 1135012670488444968) (lf 1007679) (lf 1007679)) (node (lf 53332287348809) (lf 972891879123910736) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 8707745998485074772004) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 8781532975879558823974) (lf 1335429)) (node (lf 303139) (lf 900825483422752832) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 7379508371979579588652) (lf 4094074909) (lf 4094074909)) (node (lf 778315) (lf 7305550239107557474312) (lf 778315) (lf 778315))) (node (node (lf 9740205152083657170948) (lf 3539291) (lf 1153051260267364422) (lf 9740205152083657170948)) (node (lf 7046897705) (lf 6641602569237720039448) (lf 7046897705) (lf 7046897705)) (node (lf 12027736550504384708614) (lf 1135019268363616308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 8707836055084459556872) (lf 1990819) (lf 1990819))) (node (node (lf 9597722761) (lf 900805692213452828) (lf 9597722761) (lf 9597722761)) (node (lf 4362461225) (lf 6641611578635998052380) (lf 4362461225) (lf 4362461225)) (node (lf 1663115) (lf 891797947766325260) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 130851950936086) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782145159) (lf 864785690750451747) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 1135007172259135518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134419) (lf 972867689868099620) (lf 14430134419) (lf 14430134419)) (node (lf 7852466233) (lf 17181474884) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 99517145063557) (lf 918844288233209928) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 8265042159511796252716) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 107761266884616) (lf 1843421) (lf 1843421))) (node (node (lf 11476770955) (lf 3252619) (lf 8781713156148537688168) (lf 11476770955)) (node (lf 1044936279962468488) (lf 7084360455804573614104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745223) (lf 8265105215404137693238) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 878297595452440606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 7379562406379015110684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 972862741193359374) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 8707745990788493377558) (lf 16040943791) (lf 16040943791))) (node (node (lf 48932092846101) (lf 138551552737324) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339638497305) (lf 6641602578033813061672) (lf 31339638497305) (lf 31339638497305)) (node (lf 990910679371776148) (lf 1071947981182058534) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17249001711) (lf 134154915053656) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 7969885260326791331908) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1008923977362178134) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728441) (lf 7379517380278345973806) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 7231871349203642138632) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049483) (lf 783715955561054232) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 1135017067461279768) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 1135024767264014408) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 7969885230639977381902) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190661) (lf 1008893184392585246) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 6641584558137745408030) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027415695) (lf 10403102742) (lf 14027415695) (lf 14027415695)) (node (lf 16577880275) (lf 127554355527716) (lf 16577880275) (lf 16577880275))) (node (node (lf 972861642219094152) (lf 918829986596020270) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 7379508369780556333096) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804250415303) (lf 1071964473856475204) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 17181884534) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 1153051260133146692) (lf 13355786375)) (node (lf 31338833174565) (lf 6641539518842936737816) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336097181701) (lf 8265105211006091182126) (lf 42336097181701) (lf 42336097181701)) (node (lf 843811) (lf 7674737322161552801800) (lf 843811) (lf 843811))) (node (node (lf 1215997189164187654) (lf 138551552573464) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7449468943) (lf 6346436651858344083484) (lf 7449468943) (lf 7449468943)) (node (lf 128107668971721) (lf 972852294557827080) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542568) (lf 7674674278363839266836) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 84023517546404981246148614) (lf 918826693899681832) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 6641611579735509680158) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510223437) (lf 13959913552) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 108863999754296) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386137229) (lf 1008905283517022260) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 1135017068535021608) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 1098992668690514000) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 8560181053094384680996) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 8560262117887677497380) (lf 90117)) (node (lf 8117414155484147122316) (lf 864791188308672547) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 1135030262674751528) (lf 1564843) (lf 1564843)) (node (lf 15101272279) (lf 140751984877656) (lf 15101272279) (lf 15101272279))) (node (node (lf 13355901063) (lf 3391821) (lf 8781587036667273412678) (lf 13355901063)) (node (lf 7046766631) (lf 7895918115857467949080) (lf 7046766631) (lf 7046766631)) (node (lf 13758963909) (lf 7527091336166825705524) (lf 13758963909) (lf 13758963909)) (node (lf 1990885) (lf 9002902895471056437256) (lf 1990885) (lf 1990885))) (node (node (lf 10671480967) (lf 878296495806578716) (lf 10671480967) (lf 10671480967)) (node (lf 105015105872015) (lf 8264898035527627112476) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 1098953084124430344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 109412288176133265261412394) (lf 1153035863748902932) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 100615985504407) (lf 138549740724264) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 7895990176750040891422) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206729) (lf 15570264168) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 134152767569976) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 3408159) (lf 7969930279830390702118) (lf 1597575)) (node (lf 1466531) (lf 963875879145439267) (lf 1466531) (lf 1466531)) (node (lf 16980123837) (lf 7527091331768779194412) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 6051198663690790535176) (lf 1810643) (lf 1810643))) (node (node (lf 11342520453) (lf 3473761) (lf 1153040265822011472) (lf 11342520453)) (node (lf 128104447402149) (lf 8264916047727113371672) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503909063) (lf 7527136373262611120182) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 9003083039456151584776) (lf 7047258149) (lf 7047258149))) (node (node (lf 114358739894408) (lf 963877533110681628) (lf 114358739894408) (lf 114358739894408)) (node (lf 532525) (lf 7895990175650529263644) (lf 532525) (lf 532525)) (node (lf 44535388872717) (lf 1071941932861472780) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 8560027923010472411158) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551489900678) (lf 900827139401121836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 1135012669817356318) (lf 35737953558581) (lf 35737953558581)) (node (lf 14161584277) (lf 1098968479434702884) (lf 14161584277) (lf 14161584277)) (node (lf 1693418338057388088) (lf 135253218738246) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 8707800052675719594040) (lf 4630683653)) (node (lf 125906229436549) (lf 138551888207944) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 2072797) (lf 129751499767816) (lf 2072797) (lf 2072797))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 7084369463003828371480) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 130851414065166) (lf 1892455) (lf 1892455))) (node (node (lf 29139004465157) (lf 878301993499017246) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325524299813) (lf 7527172387765978988572) (lf 64325524299813) (lf 64325524299813)) (node (lf 130306155323533) (lf 1107970730014720014) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 9002947939163911618582) (lf 909421) (lf 909421))) (node (node (lf 10330573028832560971784) (lf 819750794189783086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 7895981175048344272936) (lf 4362543129) (lf 4362543129)) (node (lf 1761367) (lf 936849887965347896) (lf 1761367) (lf 1761367)) (node (lf 17181884606) (lf 134155988795496) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 7969930296323065118788) (lf 2617319431)) (node (lf 127005875314855) (lf 138553499082848) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922744) (lf 7379562416274619760686) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401323098192) (lf 9002758780282980319240) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11611119757) (lf 900809545872900120) (lf 11611119757) (lf 11611119757)) (node (lf 130304812884109) (lf 1135030261601009688) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013063) (lf 1135030265761759318) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 8781587005880947834894) (lf 16577781927) (lf 16577781927))) (node (node (lf 12147990677) (lf 774711505823563816) (lf 12147990677) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 8264898036627138740254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 13624729743) (lf 1044920335768289302) (lf 13624729743) (lf 13624729743)) (node (lf 7852564533) (lf 17181212708) (lf 7852564533) (lf 7852564533))) (node (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 864792845361676440) (lf 7379517376979811090472) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804116066455) (lf 972886381565771846) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 8560118003799113007142) (lf 548871)) (node (lf 10551960982613777399830) (lf 900827140072210486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 7379481350381815316524) (lf 1400987) (lf 1400987)) (node (lf 119311441666201) (lf 1071986464089030764) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 40134925950983) (lf 3408215) (lf 8560262136579375169606) (lf 40134925950983)) (node (lf 3825541157) (lf 6420223625954293252120) (lf 3825541157) (lf 3825541157)) (node (lf 13758931077) (lf 7527136372163099492404) (lf 13758931077) (lf 13758931077)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887))) (node (node (lf 1302671) (lf 810737553593761820) (lf 1302671) (lf 1302671)) (node (lf 1071961176664260774) (lf 6715389547731715719196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262142083443753096) (lf 698139315498287116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 101165136543766) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782161559) (lf 783720904101576748) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 7527082316872943042590) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206733) (lf 16510050422) (lf 15101206733) (lf 15101206733)) (node (lf 7986913369) (lf 114362363281476) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1153035864956862502) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 1008911876090257472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12684992669) (lf 7379562415175108132908) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 8707529810309797806088) (lf 1728667) (lf 1728667))) (node (node (lf 13490135177) (lf 3342691) (lf 8781713142954398154832) (lf 13490135177)) (node (lf 101716168319113) (lf 7084333434206809341976) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 7527172402059630149686) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 127552744914956) (lf 7852564517) (lf 7852564517))) (node (node (lf 13959790728) (lf 138548934631452) (lf 13959790728) (lf 13959790728)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 698140415144149006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 1153012774138593302) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 31337759301653) (lf 963864884029186092) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543159) (lf 7896125284738862252062) (lf 4362543159) (lf 4362543159)) (node (lf 14832836757) (lf 882796796832153638) (lf 14832836757) (lf 14832836757)) (node (lf 141304224653533) (lf 129756331606096) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 8560262128882793775160) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 1008918477656555596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564855) (lf 7084360467899201519662) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 6125057697579801018376) (lf 16980353181) (lf 16980353181))) (node (node (lf 42333143932933) (lf 3383707) (lf 42333143932933) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 1135007171856482328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 1135019269168922688) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 7305649321597894688782) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268876947) (lf 900809546275553310) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740197) (lf 7896125283639350624284) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 747682760227078164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893033) (lf 1153040261929697302) (lf 893033) (lf 893033))) (node (node (lf 119307280507017) (lf 864786790463569966) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 7084333443002902364200) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426781003847) (lf 140749837656120) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249050817) (lf 135255768875116) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 9002947964452679057476) (lf 4764852231)) (node (lf 6715398561535624495238) (lf 7084252369413516525592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 1135012670891098158) (lf 614467) (lf 614467)) (node (lf 141302345441489) (lf 7305793433487435923464) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112711552835717) (lf 963853888912908312) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763674252) (lf 6715326497336932417564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 738675560167014408) (lf 128106595147913) (lf 128106595147913)) (node (lf 860263) (lf 101165002326036) (lf 860263) (lf 860263))) (node (node (lf 30238650343447) (lf 819747495654899752) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 6715389548831227346974) (lf 31339772698647) (lf 31339772698647)) (node (lf 114362766901390) (lf 11141341222) (lf 114362766901390) (lf 114362766901390)) (node (lf 16443662517) (lf 127554489745446) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269907) (lf 138550142591022) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 7527136365566029725736) (lf 1007677) (lf 1007677)) (node (lf 1108004270018969750) (lf 1071965573368102982) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178761) (lf 8560118002699601379364) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 7674728331454972461094) (lf 1106053)) (node (lf 87421510402190) (lf 138550680248374) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362575917) (lf 1135002775152082988) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627905540248) (lf 7674476113383164837896) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9740205152082650513412) (lf 3359067) (lf 1153040265150922822) (lf 9740205152082650513412)) (node (lf 57728185999397) (lf 8264898033328603856920) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027664485213765386246) (lf 7896107282434980642868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925315) (lf 9076734907762302648328) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 878301993364799516) (lf 10671480967) (lf 10671480967)) (node (lf 8781505959233624260750) (lf 7895981168451274506268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 747682759690207244) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 118757322850326) (lf 7315742797) (lf 7315742797))) (node (node (lf 100615985488007) (lf 810742495423397932) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7379517371482252951582) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990867) (lf 828752501791981604) (lf 1990867) (lf 1990867)) (node (lf 7986683961) (lf 130855037943876) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 872488965) (lf 3260709) (lf 1153051258119880742) (lf 872488965)) (node (lf 99517413531813) (lf 138551350550592) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 1135012670756880428) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 90169080578056) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3482023) (lf 9076897076931306881104) (lf 1138699)) (node (lf 828755251310133384) (lf 8264925054926368129048) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852103) (lf 7896125297933001785398) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241477) (lf 7674737324360576057356) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 882790748645785614) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 8560117995003019984918) (lf 7449960495) (lf 7449960495))) (node (node (lf 48932092846103) (lf 138550008184867) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542185) (lf 1135024764445442078) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832672917) (lf 972868787232243750) (lf 14832672917) (lf 14832672917)) (node (lf 1153060609204125884) (lf 127557845188696) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 1153051259327840312) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 138552155930691) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 8264952088618760306734) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8781388844198808289288) (lf 1843297) (lf 1843297))) (node (node (lf 10537246859) (lf 878294296514854936) (lf 10537246859) (lf 10537246859)) (node (lf 7315234829) (lf 8265006119719660945432) (lf 7315234829) (lf 7315234829)) (node (lf 99135754527527676485877828) (lf 7896125307828606435400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1153022669206519822) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657349) (lf 918841536971112478) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859493557) (lf 1135030261869445148) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854109071898083468) (lf 936833944576983060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 108862657576996) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007061) (lf 900815587818102830) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 1135002774883647528) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215151126) (lf 972885279906660420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 17181818990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 8707836088069808390212) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 1134992878205108248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 8707745983091911983112) (lf 843877) (lf 843877))) (node (node (lf 25840603750411) (lf 138548665933848) (lf 25840603750411) (lf 25840603750411)) (node (lf 4228243495) (lf 7895918118056491204636) (lf 4228243495) (lf 4228243495)) (node (lf 128107668906181) (lf 891797947497889800) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 135249863294996) (lf 7047028777) (lf 7047028777))) (node (node (lf 47830836371475) (lf 900812289282998307) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 7895981169550786134046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712209) (lf 13154345028) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 135251071254566) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164998020038606868) (lf 878307492533633076) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 417819) (lf 7527172394363048755240) (lf 417819) (lf 417819)) (node (lf 6510288983) (lf 1044949473161969744) (lf 6510288983) (lf 6510288983)) (node (lf 3326217) (lf 8781532974780047196196) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 9076680881059448520742) (lf 1597573)) (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 1007711) (lf 7969633025762309292040) (lf 1007711) (lf 1007711))) (node (node (lf 10268778631) (lf 3318163) (lf 8560262142076933308496) (lf 10268778631)) (node (lf 7046766601) (lf 6715389545532692463640) (lf 7046766601) (lf 7046766601)) (node (lf 14430052551) (lf 8265105214304626065460) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 8781623031379431981064) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14026924173) (lf 900827138327379996) (lf 14026924173) (lf 14026924173)) (node (lf 385065) (lf 6715398554930970476572) (lf 385065) (lf 385065)) (node (lf 15772246155) (lf 936833944040112140) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 135249997512726) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6715326495144419672198) (lf 864785697394393132) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 7379562407478526738462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309182611) (lf 1044925283906158628) (lf 16309182611) (lf 16309182611)) (node (lf 7047159865) (lf 114362497499206) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1153029269094957112) (lf 1409392645)) (node (lf 125906229469349) (lf 963880277192015939) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 1135017068803457068) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 108860778528776) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3375481) (lf 1153051262549065832) (lf 13624254603)) (node (lf 1044936279962452104) (lf 7527082313574408159256) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166964745) (lf 1135024766056054838) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 107761669537806) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 810734798842003486) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7527136358968959959068) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 1044920335231418382) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 7969885235038023893014) (lf 1958119) (lf 1958119))) (node (node (lf 48932092846089) (lf 810743593928343587) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825639465) (lf 6715389554328785485864) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854691476) (lf 1098969578946330662) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17249001663) (lf 135254426697816) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 8560181070686570725444) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 138552827732054) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 7527091332868290822190) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 7305658325498614562824) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 878297595049787416) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 7896125281440327368728) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 1135030264822235208) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 8707754993589701623822) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268876933) (lf 1008913529518686238) (lf 10268876933) (lf 10268876933)) (node (lf 134702322458773) (lf 6715371534432717832222) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040730823) (lf 738675561106538518) (lf 16040730823) (lf 16040730823)) (node (lf 16577880243) (lf 129753378816036) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667668) (lf 918841538044854318) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992488) (lf 7527082322370501181480) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 1098986071620747332) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 6789149506826970382372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 1153052359644790852) (lf 10134610055)) (node (lf 22542605918217) (lf 6715326495137909162008) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953832472922519257092) (lf 1135024765519183918) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 942147) (lf 7969885227341442498568) (lf 942147) (lf 942147))) (node (node (lf 1215997190170861574) (lf 711654507528044572) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 25841409253391) (lf 6420223628153316507676) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013001) (lf 1044909888595886088) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 8707691946493453205524) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301523) (lf 918841537642201128) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 6715398556030482104350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223433) (lf 13959651408) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 114361557975096) (lf 7986667575) (lf 7986667575))) (node (node (lf 846763051944411276) (lf 1008905279020490804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 7896125290236420390952) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 1107999867945271376) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 8707755005684329529380) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 8781695104366632828964) (lf 548869)) (node (lf 1302559) (lf 864791188510081078) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 6641611587432091074604) (lf 1564827) (lf 1564827)) (node (lf 14564384969) (lf 1062977065811017832) (lf 14564384969) (lf 14564384969))) (node (node (lf 13356032135) (lf 3457357) (lf 9002947965552190685254) (lf 13356032135)) (node (lf 31338833174537) (lf 8264852997332330070040) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369576645) (lf 8264961099116549947444) (lf 15369576645) (lf 15369576645)) (node (lf 1876163) (lf 9076689871766028861448) (lf 1876163) (lf 1876163))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 11745222791) (lf 11745222791)) (node (lf 131404458746023) (lf 1134999475543408668) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 1107970729612066824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 9003074038853966594068) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171548823) (lf 138549739937832) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 1712329) (lf 15838961772) (lf 1712329) (lf 1712329)) (node (lf 16577650871) (lf 135252279214136) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3440927) (lf 8707800042780114944038) (lf 1204363)) (node (lf 1351717) (lf 963875879145463872) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 6124985639985762959368) (lf 1810635) (lf 1810635))) (node (node (lf 13490004101) (lf 3490145) (lf 8707908152260916215888) (lf 13490004101)) (node (lf 101716168335497) (lf 1135001674298261528) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430036103) (lf 7896071254737473241142) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 90169349013516) (lf 7315693637) (lf 7315693637))) (node (node (lf 114358739894408) (lf 1008892084880957468) (lf 114358739894408) (lf 114358739894408)) (node (lf 532521) (lf 8264925057125391384604) (lf 532521) (lf 532521)) (node (lf 59928820162573) (lf 1098963530625744908) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 8707601875600417259542) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813337) (lf 7527172388865490616350) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443400341) (lf 1107975678689460260) (lf 16443400341) (lf 16443400341)) (node (lf 1693417238545760312) (lf 17181491270) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 9002947957855609290808) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 138551887462467) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581247) (lf 1135024765384966188) (lf 1581247) (lf 1581247)) (node (lf 1810589) (lf 130851011411976) (lf 1810589) (lf 1810589))) (node (node (lf 24740957888523) (lf 3187075) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772000427) (lf 7379517368183718068248) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 1135017070145634368) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 135249460641806) (lf 7047274567) (lf 7047274567))) (node (node (lf 10182836929063844724740) (lf 864780749256523806) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 7896107269240841109532) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 698140415546802196) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944145) (lf 1153035863883120662) (lf 7449944145) (lf 7449944145))) (node (node (lf 84122774184073) (lf 878301994572759086) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 8264916056523206393896) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254343) (lf 1044936279022436408) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181819070) (lf 135255500439656) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 8560226106682844512324) (lf 4764803079)) (node (lf 127004935774343) (lf 5829873772398985314328) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441906360) (lf 7527136368864564609070) (lf 140750441906360) (lf 140750441906360)) (node (lf 123709890961617) (lf 1153012773199069192) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13758603405) (lf 900803493190197272) (lf 13758603405) (lf 13758603405)) (node (lf 846771849111306380) (lf 6198817663272125448220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035271) (lf 698134917183275016) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1153035863346249742) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147925125) (lf 878296496611885096) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 1134999475677626398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040681615) (lf 1071941933532561430) (lf 16040681615) (lf 16040681615)) (node (lf 1675403390463279156) (lf 101166210285606) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 253979) (lf 1008901980485607470) (lf 253979) (lf 253979)) (node (lf 516157) (lf 7896026211044618059816) (lf 516157) (lf 516157)) (node (lf 1108004270019068102) (lf 972886379418288198) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3449251) (lf 7231952429390097743908) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 9076626837863919976486) (lf 155659)) (node (lf 10551960982613777399822) (lf 963870381587324982) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855787295240175770) (lf 7527055302971760164908) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101272265) (lf 1099008061853302892) (lf 15101272265) (lf 15101272265))) (node (node (lf 40134926082057) (lf 3424599) (lf 8707836089169320017990) (lf 40134926082057)) (node (lf 2751766537) (lf 6641584554839210524696) (lf 2751766537) (lf 2751766537)) (node (lf 8412634141899923931268) (lf 7896071253637961613364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547))) (node (node (lf 1433743) (lf 810733699330375708) (lf 1433743) (lf 1433743)) (node (lf 1071952929991475342) (lf 7084324429206577840156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663051) (lf 698140415009931276) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 107762206408726) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615985488019) (lf 878297596391964716) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 8264952079822667284510) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101206729) (lf 2097307) (lf 15101206729) (lf 15101206729)) (node (lf 7986913337) (lf 118760409858116) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597587) (lf 3178789) (lf 8560262118987189125158) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 7527136367765052981292) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 8781316786604770230280) (lf 1663131) (lf 1663131))) (node (node (lf 13490266249) (lf 3359083) (lf 9003074071839315427408) (lf 13490266249)) (node (lf 128105521160357) (lf 7379481339386699038744) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 7896107283534492270646) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 129751768203276) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 138551552606236) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 7527082315773431414812) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 10403037198) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 7231952421693516349462) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48929945346069) (lf 1008900885470511148) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772715033) (lf 8265060166213724373022) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443449541) (lf 891803996086911014) (lf 16443449541) (lf 16443449541)) (node (lf 141304224653501) (lf 130855843250256) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 8707836081472738623544) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1008918473160097859) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 7379508373079091216430) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 7305649318299359805448) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 702645109250031640) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8265105220901695832128) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 8560027918612425900046) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 8265060165114212745244) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 828747553519894548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893009) (lf 91270471270436) (lf 893009) (lf 893009))) (node (node (lf 119309428007063) (lf 878307492130979886) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 7379481348182792060968) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426780905495) (lf 891820488761327684) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 17181802604) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 9076734940747651481668) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 7379400274593406222360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 7527172397661583638574) (lf 680003) (lf 680003)) (node (lf 123709823844560) (lf 7674728314962298044424) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112711552966797) (lf 963877532842246168) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013061) (lf 747682759421771784) (lf 119311039013061) (lf 119311039013061)) (node (lf 860233) (lf 118757188632596) (lf 860233) (lf 860233))) (node (node (lf 47830836387863) (lf 864783498371137576) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 7084324430306089467934) (lf 65424767508519) (lf 65424767508519)) (node (lf 130855844003982) (lf 12349300792) (lf 130855844003982) (lf 130855844003982)) (node (lf 16980549861) (lf 129753513033766) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 138551552753710) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 7896071247040891846696) (lf 516147) (lf 516147)) (node (lf 1108003719927611542) (lf 1107994370387132486) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 9076626836764408348708) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 7969876236634862157862) (lf 1138821)) (node (lf 104464276209814) (lf 138550679461942) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362575901) (lf 6715425585324827770924) (lf 4362575901) (lf 4362575901)) (node (lf 778333) (lf 5460875831733246869512) (lf 778333) (lf 778333))) (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 8781713137456840015942) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 1134999475274973208) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 7896125296833490157620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 1153035862943596552) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 864776894858919964) (lf 11745222791) (lf 11745222791)) (node (lf 4362461229) (lf 8264916049926136627228) (lf 4362461229) (lf 4362461229)) (node (lf 13758980235) (lf 828747552983023628) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 127553416003606) (lf 7315497005) (lf 7315497005))) (node (node (lf 118208171532423) (lf 819749694678155308) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 7527091324072197799966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 882795697320525860) (lf 1728659) (lf 1728659)) (node (lf 7852597337) (lf 134153572876356) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 7674728341350577111096) (lf 1409359877)) (node (lf 95119098552453) (lf 138551552901184) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 7527172396562072010796) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 91268592222216) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3277173) (lf 1153055658985029712) (lf 1006739467)) (node (lf 1044936279962468516) (lf 1135002773809905688) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 8265060179407863906358) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 1153051256375050252) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 7527091322972686172188) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323595) (lf 891797947900542990) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958123) (lf 8707691947592964833302) (lf 1958123) (lf 1958123))) (node (node (lf 31337759285257) (lf 138550009159724) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 1135030262003662878) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443285653) (lf 1044926383417786406) (lf 16443285653) (lf 16443285653)) (node (lf 1153060608667254972) (lf 129756868477016) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 1153052358839484472) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 138552156905548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 1135006073821233198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332690018385) (lf 9002749773083725561864) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11610988683) (lf 774702703288090648) (lf 11610988683) (lf 11610988683)) (node (lf 59926403915789) (lf 1135012669414703128) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 1135019269705793608) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 7674728318260832927758) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339658901) (lf 963857187447791646) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 6346436652957855711262) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027415751) (lf 1044920335634071572) (lf 14027415751) (lf 14027415751)) (node (lf 16577896691) (lf 114360215797796) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 900827139535339566) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 6715425583125804515368) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215052822) (lf 1044942876092203076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 135256305746036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 1153040265016705092) (lf 10134560903)) (node (lf 1384489) (lf 6346391613663047041048) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 9002893888271801679880) (lf 827459) (lf 827459))) (node (node (lf 25840603750407) (lf 138549405089816) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154436111) (lf 8264852999531353325596) (lf 3154436111) (lf 3154436111)) (node (lf 119310502109321) (lf 891787501265010696) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 17181081620) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47830836371463) (lf 900812295390167080) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407855654) (lf 8264916051025648255006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395977) (lf 13288824902) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980596) (lf 17181229094) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164998020038606860) (lf 900827139937992756) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007667) (lf 7896107275837910876200) (lf 1007667) (lf 1007667)) (node (lf 53332287348761) (lf 1062963871671484496) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 1153029267752779812) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 1153029267886997542) (lf 1138823)) (node (lf 1351843) (lf 918839888039215168) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 8264952087519248678956) (lf 12953559221) (lf 12953559221)) (node (lf 778267) (lf 8781289765007005958152) (lf 778267) (lf 778267))) (node (node (lf 11342520455) (lf 3375457) (lf 8707836094666878156880) (lf 11342520455)) (node (lf 57728185999369) (lf 7084324427007554584600) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 1135024765921837108) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1153040260990173192) (lf 1876069) (lf 1876069))) (node (node (lf 14026924169) (lf 918820090991370268) (lf 14026924169) (lf 14026924169)) (node (lf 532527) (lf 7084333436405832597532) (lf 532527) (lf 532527)) (node (lf 1679437) (lf 972862741059141644) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 6125057705276382412822) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7895918115861830975622) (lf 878307491996762156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352197) (lf 1044925281758674980) (lf 14564352197) (lf 14564352197)) (node (lf 1693418338862825560) (lf 118760544075846) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 7674737348549831868472) (lf 2483134469)) (node (lf 99517413499013) (lf 963880284506996808) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7896125292435443646508) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 114358336749576) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476787339) (lf 3424633) (lf 1153052362329145452) (lf 11476787339)) (node (lf 1400875) (lf 7896017195049270280216) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1135030263614275638) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 114358739402766) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944596496403) (lf 878300893987373086) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638464533) (lf 7896071240443822080028) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323589) (lf 1062934733740933134) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 8707754997987748134934) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573011789929414664) (lf 810743601377476654) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639449) (lf 7084324435803647606824) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070428668052) (lf 882806692436803640) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17248936127) (lf 17181638744) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1105927) (lf 3375425) (lf 8707755023276515573828) (lf 1105927)) (node (lf 96218610196615) (lf 138552827101251) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 7896026214343152943150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 7674593206973476683784) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10537246853) (lf 810731500307120152) (lf 10537246853) (lf 10537246853)) (node (lf 103915460010125) (lf 1135019266484568088) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125765) (lf 8265105227498765598796) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 9076689875064563744782) (lf 16040911047) (lf 16040911047))) (node (node (lf 12147957909) (lf 138549405138974) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 7084306415907579953182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027382927) (lf 747682760361295894) (lf 14027382927) (lf 14027382927)) (node (lf 1108019665060905138) (lf 130852890460196) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7969822186296669536392) (lf 963865983540813870) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 8264952085320225423400) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415255) (lf 1107993270875504708) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 7231871364596804927524) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 7969930297422576746566) (lf 11208351879)) (node (lf 57727112241189) (lf 7084261376612771282968) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 1135030263077404718) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671480971) (lf 878288799225069596) (lf 10671480971) (lf 10671480971)) (node (lf 61026049777679) (lf 7084306414808068325404) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 1062934733338279944) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 7674728321559367811092) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615582834835) (lf 963877533915988008) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 7084333437505344225310) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 14496784472) (lf 14027432137) (lf 14027432137)) (node (lf 16577880279) (lf 118759604551736) (lf 16577880279) (lf 16577880279))) (node (node (lf 990878240020267148) (lf 1008913530995081268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 1135019267558309928) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 140751448268880) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 8781541981979301953572) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 1153051257985663012) (lf 90119)) (node (lf 10551816850382935736334) (lf 878307492667850806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 6715398563727063498796) (lf 1466539) (lf 1466539)) (node (lf 14564384921) (lf 1071984265065775208) (lf 14564384921) (lf 14564384921))) (node (node (lf 7305658333200028598407) (lf 3539277) (lf 9076734941847163109446) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 1134993977716752408) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490495621) (lf 1135007173735530548) (lf 13490495621) (lf 13490495621)) (node (lf 1876131) (lf 1153030365385375752) (lf 1876131) (lf 1876131))) (node (node (lf 1171591) (lf 783712101566103580) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 6420241642551826022428) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 140747891343368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 90170020102166) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615582834823) (lf 138551552704552) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 1135002774212558878) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843409) (lf 15973179502) (lf 1843409) (lf 1843409)) (node (lf 1112522164304265398) (lf 17181376568) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335435) (lf 3473695) (lf 8781587019075087368230) (lf 1335435)) (node (lf 29140078370853) (lf 963877535526600768) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 7305577260705321746440) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325701) (lf 3514795) (lf 8781695128555888640080) (lf 92919001325701)) (node (lf 128105521160359) (lf 6641611576436974796824) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 8265006136212335362102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 107761535320076) (lf 7315693605) (lf 7315693605))) (node (node (lf 13959807116) (lf 1008913529384468508) (lf 13959807116) (lf 13959807116)) (node (lf 1369129474180087848) (lf 1135002774078341148) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 59929625468997) (lf 1107970729880502284) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598572) (lf 6789149499130388987926) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1253401) (lf 918828887084392492) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 7896107270340352737310) (lf 3825655861) (lf 3825655861)) (node (lf 14832836805) (lf 140748495478820) (lf 14832836805) (lf 14832836805)) (node (lf 1007723) (lf 118761215164496) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 9076734934150581715000) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 138551888470088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 1135030262943186988) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 135249057988616) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745452171) (lf 7527091320773662916632) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 7896125303430559924288) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 6789140487533087719438) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321931657363) (lf 864777994370547742) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 8265042150715703230492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121509793800333) (lf 10403086356) (lf 121509793800333) (lf 121509793800333)) (node (lf 909417) (lf 8707836062781040951318) (lf 909417) (lf 909417))) (node (node (lf 101715094462613) (lf 864786790262095907) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 1135001675372003368) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 1071957876786708536) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510730430) (lf 17181769832) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 8707800059272789360708) (lf 1543626759)) (node (lf 100617059360903) (lf 6346382606463792283672) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 7674674271766769500168) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13758734477) (lf 900827138058944536) (lf 13758734477) (lf 13758734477)) (node (lf 1062952877763674276) (lf 6346391615862070296604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 698136016694919176) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 1153051256509267982) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6641530511650192507012) (lf 783718705078321192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040648847) (lf 140747555692566) (lf 16040648847) (lf 16040648847)) (node (lf 16980549875) (lf 114360350015526) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286299) (lf 1008913530592428078) (lf 1286299) (lf 1286299)) (node (lf 499763) (lf 8264961092519480180776) (lf 499763) (lf 499763)) (node (lf 972895731106496662) (lf 1044943975603830854) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3482023) (lf 7305739405685070168100) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 1153022670817132582) (lf 548883)) (node (lf 86441664369572064459407374) (lf 1008906378532118582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 1099009161364930670) (lf 15101272217) (lf 15101272217))) (node (node (lf 9740061028098481635332) (lf 3490135) (lf 8781623065464292442182) (lf 9740061028098481635332)) (node (lf 7046766629) (lf 7084306412609045069848) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8781587002582412951560) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 878300893853155356) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176664260750) (lf 7379472334386467536924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7181279307) (lf 10403020812) (lf 7181279307) (lf 7181279307)) (node (lf 1071986469458493610) (lf 108861718052886) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118208171532435) (lf 810742494416699427) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 1135006072747491358) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 2097275) (lf 1728595) (lf 1728595)) (node (lf 7986815065) (lf 127556503011396) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1153049059096592422) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 138551350525987) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091037) (lf 7896071249239915102252) (lf 16980091037) (lf 16980091037)) (node (lf 120960373571738) (lf 82472499068936) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 110512261243017) (lf 3285391) (lf 1153051260938453072) (lf 110512261243017)) (node (lf 128104447385737) (lf 7527055291976643887128) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 135249326424076) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 878294296917508126) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8264952078723155656732) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 738675560569667598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 7674674279463350894614) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 31337759301641) (lf 1008900880973979692) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655849) (lf 1135019266887221278) (lf 3825655849) (lf 3825655849)) (node (lf 14564237461) (lf 936839992360697894) (lf 14564237461) (lf 14564237461)) (node (lf 1153060609204256988) (lf 135253889826896) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 1153040264211398712) (lf 10000375941)) (node (lf 1368103) (lf 1008918479804039244) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 7527082325669036064814) (lf 1564847) (lf 1564847)) (node (lf 6510338079) (lf 7969732104954111623176) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887652997285959254020) (lf 711652308504789016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3020201997) (lf 7527136356769936703512) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874249) (lf 1135024766727143488) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 7231871352502177021966) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537312403) (lf 900827138461597726) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447589) (lf 1135019266753003548) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 882790749048438804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860241) (lf 101166076067876) (lf 860241) (lf 860241))) (node (node (lf 101715094446217) (lf 900815587817930787) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 7895990182247599030312) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151174) (lf 936856485035114564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224555201) (lf 134156391448686) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 1153035866970128452) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 7526974227183351070744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 7896107279136445759534) (lf 1614019) (lf 1614019)) (node (lf 140752589652184) (lf 7969876220142187741192) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7527046286980775231620) (lf 1008889885857701912) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 7379409283991684235292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035269) (lf 828747552714588168) (lf 128107132035269) (lf 128107132035269)) (node (lf 860201) (lf 127553281785876) (lf 860201) (lf 860201))) (node (node (lf 47832447000599) (lf 864783491928686632) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 7379472335485979164702) (lf 65424767508503) (lf 65424767508503)) (node (lf 130855843971214) (lf 12349038648) (lf 130855843971214) (lf 130855843971214)) (node (lf 139104664461493) (lf 130853024677926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478020865789331144716) (lf 819754092724666420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516123) (lf 8265006128515753967656) (lf 516123) (lf 516123)) (node (lf 1777753) (lf 140750777180230) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 1153022670682914852) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 8707745999584586399782) (lf 1204357)) (node (lf 104464276209806) (lf 138551552819254) (lf 104464276209806) (lf 104464276209806)) (node (lf 4094074925) (lf 7084360466799689891884) (lf 4094074925) (lf 4094074925)) (node (lf 761939) (lf 6051171642093026263048) (lf 761939) (lf 761939))) (node (node (lf 9740205152083657170950) (lf 3473755) (lf 9003074066341757288518) (lf 9740205152083657170950)) (node (lf 3825541129) (lf 6420241640352802766872) (lf 3825541129) (lf 3825541129)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 8560262102494514708488) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 878307490923020316) (lf 11745353871) (lf 11745353871)) (node (lf 385069) (lf 1135001674566696988) (lf 385069) (lf 385069)) (node (lf 1925323) (lf 882790748511567884) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 129752439291926) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782210711) (lf 878301994438541356) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309215443) (lf 891802896575283236) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 135253084520516) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 7969876246530466807864) (lf 2483101701)) (node (lf 125905692598437) (lf 918844280247222339) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 101164197019656) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 3309941) (lf 1153051261475323992) (lf 9597722763)) (node (lf 1044928033423917192) (lf 6715425574329711493144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453641) (lf 1135019268497834038) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 783713201077731358) (lf 14161207443) (lf 14161207443)) (node (lf 16308920467) (lf 1135007172124917788) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 936833944174329870) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 7674728322658879438870) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 138550008373292) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543157) (lf 6420241649148895789096) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269854691524) (lf 1062940781927301158) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1139544861982818492) (lf 130856380121176) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 7674737355146901635140) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1008923970718318659) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 7084369475098456277038) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332555800657) (lf 1153011673687425032) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13758472331) (lf 783709901133471768) (lf 13758472331) (lf 13758472331)) (node (lf 95119232770189) (lf 7896107267041817853976) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 8265105225299742343240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1153029266276384782) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537345173) (lf 963877533244899358) (lf 10537345173) (lf 10537345173)) (node (lf 134702591025317) (lf 6420223629252828135454) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730827) (lf 1071941933398343700) (lf 16040730827) (lf 16040730827)) (node (lf 16443662547) (lf 118758262374436) (lf 16443662547) (lf 16443662547))) (node (node (lf 828746454143238280) (lf 918829992434565166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 7084360464600666636328) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441748167) (lf 1062957274601717828) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 17181868148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 2751782949) (lf 6420178589958019465240) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 1135019267960963118) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 1153029265873731592) (lf 843843) (lf 843843))) (node (node (lf 9961448981879698046982) (lf 138548666195992) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7449468967) (lf 1134993977985187868) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 936833943771676680) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 8707601874500905631764) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 47832447049751) (lf 900827139132686376) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 1135001674700914718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 13288562758) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 107764488110136) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 963869282075697204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 8265042157312772997160) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 1071971070926241872) (lf 5973401673) (lf 5973401673)) (node (lf 3195149) (lf 7969885242734605287460) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 7969885243834116915238) (lf 1204359)) (node (lf 1368227) (lf 918839882200670272) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 1135006073687015468) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 9002650693891923230728) (lf 680011) (lf 680011))) (node (node (lf 13490004103) (lf 3408225) (lf 8781623070961850581072) (lf 13490004103)) (node (lf 101716168335525) (lf 7527046284777389129752) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 1135030263480057908) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 9003074032256896827400) (lf 7852597349) (lf 7852597349))) (node (node (lf 14026907785) (lf 918841536836894748) (lf 14026907785) (lf 14026907785)) (node (lf 4362444841) (lf 7379481341585722294300) (lf 4362444841) (lf 4362444841)) (node (lf 59928551710789) (lf 1044920335097200652) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 7305649325995941199894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551489900690) (lf 900814494413422636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 7896071241543333707806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443449555) (lf 1062939682415673380) (lf 16443449555) (lf 16443449555)) (node (lf 1693418338862825528) (lf 127556637229126) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 1153030368606601272) (lf 4630618117)) (node (lf 125906229502117) (lf 1008916274136809539) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 8265060173910305767468) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 118756383326216) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624270987) (lf 3449251) (lf 1153055660864077932) (lf 13624270987)) (node (lf 7181033515) (lf 8264952076524132401176) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852101) (lf 7527172407557188288576) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465171) (lf 819744752982736926) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724033677) (lf 1071941932995690510) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 7969930271034297679894) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573028832560988180) (lf 810743594935025710) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 7379472340983537303592) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098999269451923604) (lf 891813891691561016) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17181884654) (lf 129757942218856) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 9002902928456405270596) (lf 1006706695)) (node (lf 127005338443943) (lf 138552827994198) (lf 127005338443943) (lf 127005338443943)) (node (lf 1153027620231151800) (lf 8264961095818015064110) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348688) (lf 7969741112153366380552) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11610988677) (lf 819738699561877528) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884133) (lf 8265105198911463276568) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147973) (lf 1135024767532449868) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1153030365788028942) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 138549068849182) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7379454321087469649950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040730767) (lf 891797948437413910) (lf 16040730767) (lf 16040730767)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 972878684850667656) (lf 963877534318641198) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 833265998702641304) (lf 1135006073418580008) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116164807) (lf 140750642962500) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 8560226107782356140102) (lf 13355835527)) (node (lf 3825541159) (lf 7379409281792660979736) (lf 3825541159) (lf 3825541159)) (node (lf 11953940559313576148996) (lf 7084369478396991160372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892581) (lf 8707754990291166740488) (lf 1892581) (lf 1892581))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 7379454319987958022172) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 1071941932593037320) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541313192) (lf 7674737328758622568468) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 118207768879251) (lf 1008898681950724136) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 7379481342685233922078) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206733) (lf 14496522328) (lf 15101206733) (lf 15101206733)) (node (lf 16577880247) (lf 127555697705016) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873428) (lf 138550546030644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 8265105207707556298792) (lf 1548443) (lf 1548443)) (node (lf 6510288921) (lf 1044953871208480856) (lf 6510288921) (lf 6510288921)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p34831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac491cc6d50df147f6368807123f948de36c82a906db13dc1b65235808604b423f817910d2202e462880aa46718a42f2522988de014c914523186a20d34206520ba4160252917c5110ad9026610d8098a3e31b5c23884e723e148b6346868f005d48ae23886af00a6137c914c5490919151e2a385390c5d488e3599222a2b711c436a84e722b5489e36484948723019424a438b87160e442065225843e09c21b6c6b30df90266367836c812f1c143944001812e000404c522389be1bda910c38504e1487e36891a4a43b119c909521b821a04a290cc8191045485e164840ca353159c094486ba35221aa90ac03923fd484e01c847ea423086c367837104ad483e10d86d104ad458636c9160a367086c0d7836b2366025a906c2f504a9482e3f9920990b621ec8df520788a20852902c5910bd9480e88e8874a3fb47f4421520185ee09528ffc4670d5211fa8fec85b10f612528fdc60722b922be1b888aea3f302543f8c89b0fe147de0e5807501610e763708079094d0e6e1cd8401073947d635886fca2ff08648bf48af843622ba8f9c445220122e641e8801917220028f8c5db094d47be00b8013033522be363806d04ad203e457880ea3db161c3364367847205941b1c36707f60d8a8f5c49b0bc9446e042911aa3d3055c32285baa24f113c8934fd789de1acc37b4eed8822104c60f41a383463bac0db8f7c834706d40dd8eec833f068c00f819e9deb3f5c7b183451de9479e10e8051048947961e283c11571478e288856aa3c304bc0b3472f8c721834336472b8e5e1a0439551df8d8209320fec64503f9168e2d1862ea3bb1d543ba410f821e00ba8edc4470729476634c802ea3af04bc0ce420183ce08028eac6b9221108b610c803d05aa08b2100c6450401474e0b18360a3a3053c8e551cf843e09ce3718272a39b18e43364851917e21428e5c6452191085e2268216a393079c10051c784420b0c01751a580ca46928e2d0d507b2059a8e1c56502510db61b6825690e7110422d47d58faa21cc24a51c18b261d728dfc6d1092b11a424a51bd80ae16ea8ddc06300e23a0a45ac6ab04621d9441988af116946e6196840ca36f0ffc20582e4a36b087c36f869aa367095c8d8c8390fd546be27b86f6a35b0a9436f807704dd46ae049882f905e46a646387ec908b22e442251a78b3a18ba8d2c469092a468e04991a190e623143f5519f85820c228cec4f30ded466e36986f8a33308648898230917b105422a47e58fca22f223ec46708f9465e4628872a32b46547b582771eb1465614782831e99464e313862d0a99464610c822c8b3f167c317518f80e601e42b5518d8da61bda8c5c3590b7146266c58d7d0f1e36028c3c7f910614616288854ca3070b0420651818eae18ba8bfc33d0d460104117517d8ee21eca8bdc4510f89060e2248182a2f31904241854ca2ef1e143e1517583ca10ec0b5820aa2e71db43b3869aa2e322944538862842b07a410a516f8f9a45b622287c4a2d7174c8b4c88d1049459e32387b4a2cb145c39a87c508061c3a3ecc7b30f6a1d5435b869a88cb087402586bf06ae0aac125446388ca0fe423147d780221f643eb4813917e204a8b1c44f0f8d458610f8383054e09c28afc6a30459450e23891429013156c76147df8fbe20228aec5910bd1456e2ec84a6a2b30cd420651578c82153a8aac47109ca1b5c2535153865a0e5a8a8c46f043a0164017514f8b2218ba8a6c6410c5d20164638804a29734fc31751498d820164246486f913621ba8a3c8c7105d45163aa8786a287176c27184a6906f17643c347e38fc620da060c1ed0181450631d85110afe153289ac55d0ab60c3a3f4c82b0cbe1fa44544821a26a208289fc6bb0e5144f613986df0dc61f1a89dc21f04e544e6097819aa19b18fc8665137885607fa89ac8cb113944ce0b0814f005d44c60a5815b005d44be11a82e4a25b0b0418741ff8c8a07fa895c6410b7144a61ec9104842f07a408b8216a22f079c88b51278e821f12892c21f0dca09ca891c42108c144862c885be90db21b43fcc8b90ff1447e2118460a22b079c88a4807915e201a88ec8c710d5446e37282709113232c44451199032227a447c8a7111d22363f2888ca217079c88551178c9244562108200a22721bc44d8834a223191c2a8510f883e43f2867c649219d443642588bf1035442e325842f040144263828726a20f0b041854fc38daa1bda7dcc6b10eea1a2c37b47018e021e543cb8f7c8e033dfc3cc8fb28dff1bfc33f87009f073e0c7dc879b1f8522c60b2848b0b811f9e3f388b0a20b107c22d510387b2116a880c3d521a50c4e2038312a1ff0884111840ca1fb0b0417550fb885a1c8c3db50f98866438a87bc85f1033232440c50f584661094172484991922122879c47308ea18ba878c48b005d43be19690ed8582109420650eb827606fa874c58f0c5d439e21381552191439621a843318b1438e1958376830707a40c18214a1c320b441cc8c5107121963f48864a1bf04bc01750dd83d2085a86dc5910b75436642e90d791962082414c8a7105143561e990d3883a116a868c42505cd433e0f380ed219b10ac10050cb885e192c0ffc1e702ae07fa864c1e703fd431e0f18635082a07ca862c1e50c9e10dc1054663815e0782330c6630c2a1982861c70f081618ba860c5170ad1) (ReplayFast.packedGroup 6 0x3f8c783917f10f6210c368806b15ae084c656836925152b5e56b92a302ee4a2e17a82589e3b3c747f48f52995b4a2c5d3816b19594a2e0b7816d17253c7675b88b91fc64a7478e8f1f2516465494f528ba53a3f8c13a928aa547084c53f529fa53e48d4950ca9117ea05b45af529f95222fd40b78be2a53b01e4948929b9eb21d1c7ae529985ea095294bc2a90162011c09347db8fb603e294ac04d24131acc2464fe39eaa3f8c0939209235a1d347ad500585ea400a7f1c07911664a44253867f1eaa40140268fe2a5271b5437e4f1f9e3e4a0a947c4212191498e22182109e47010c8ff4f1f81521bfa78ecf1d00d23c7c7918283241948d62248210901b2014406519d843e00ba7f5c33302713f6e8ce8feb05063f6a904cf5309563d423edc8010fb544f690184969ff31ae493b4fed9eb21e6c7a74fe980f222ca7f3c51501813f966cb862e9fc748bc2464ecda23a11ea463c52308f922e645c8075118e22cc7f148c79d9a22e603a88b9002e231a766cecd1fc722e40268049039648a494285b89d9b22e400b8075118e495c0e481cb246a3fa2763d11d08fd22e689e8075251e01d445c88b3227a3d5413a82a905623f6c7638fe700d248342558fe50d66478c24648bf8be617fc56b48b9a27a01d47aa88bf039647dc9318fed11720a943a78fea917309d47aa88b90e9e3b327c1c06905ea1b1c12a48b99ff21d3c7f186d111723e0c9044fed9eaa3fb4948c6dd094d498e03a929124c63d52948cf55094e19fc36e856d0a221234802cf5909823d4245fd13d00ea40149478f55117e09d47a782a525154a3e05881c91e9d401692b8f591eae1e3c7b048b980d20bd412a88b901f53fb63a7874920093fa67f48fed0f1e3faa89ec075227a02c48fb81c5246a22cc2b79229250a1b4c37d86b30b7144f603a8275227a4a0c15488b325154a36291847aa5173adc7a98f4d251301ac90651b3a36645fa941d2831ea94a1e35c848ca5071d3c7ac52359eae1e6c7ac513d80ea48d40e5913d025e231a89ec075250648d40e5913ca50b18a42b5513d916615bc36988c7026e44f2941cf5500ea0e8415a88b524c73d6425a8f52a46b0e8403a8f55246a22cc7ab84b31ea548d615a88b5117d489e069802ea41b45fc36882f52365400e07c88b904a922fe45f8ff7096a400a8d9c87b108609528cec29904fe3f8a8afc6df04dd3fe63a78ff8a27b1bdc30988970d6218e42df50f98c7219c27c1c20511970da40cf48c988a24372463c19d0342231622490dc917f132c2598ff8916b1b9425348b38dae129a458c1ad246922b614291b29157086445a48a7843e44f2380c7011f0514fe237853e914b017c931489b80c6483244cc21922bd225e359919c912b190445841f383c607ca103c1e5040d08360f2820c845708641154231843208c2114c219045108be10c822e83eb078c0fa41f783c607da0f7c1e303dd07c60f181f088f7119c23d448188ce1202433c3a321f1083e0f2820e84170794105420983ca082212cc21b04b1094e10d8252892f11a424b42558436095224cc4690931215643388549057219c415481f90ce207a40ac8671029216e45388a48fc3216c3f047f390b61fca43cc89b10f11fee44d87fa910b22cc442487f916621fa425c8bf10951f7646487dc91072324441470391961c0a42cc8cb10b12136465884c8fef231c3fb47d3918a1f4a381c8ad0e0519f6455867c8c4322643104893912e188242cc8930c411f7644a862087ef21641fb40118fba00423edc7db00211f4e3e980108fc31f8400841fd83ce07f2907c06b244d477e038920ea37f08748ef422d8d4e08b28bfc071237d0a4e149917ea503110488251438106450a866c1e7219904e60f5813885970884165426f843e09ba136c21f04d907ee0f381fa8407079c101424d843a0932125c21d0495091e10e824684930874124426b843e09aa253c471094d0ce61118338848b0874122421383d2084a108c1e904211236237848ca4af1b8492b5161810245828bbc44b22ed44960429124a29311bc8a450fb8c8e43ea29fc53f091949fe2038403072d49f62c885e485df05ec01742e985d20ff4177527b898a49921cec4e908e217641ce52298c4a15aa8d6c6b9245143be22390ee860b04d40d04271854a01dc10f91ad0dbe0c041828270a4f301dc15292209087216c421427184e20df61be840ca4ef14442a752758c5217b2939c21f070a1b8c13652718a2215a2910c21f244149be19d8144a4cf11a493345b38dc60e148a245a38b66168a936c21b05fa095223fc46708fd484e23386a12425095e10d825684e7020410f839304e549ae3628494a237087c88d5269806a06dc04a4111822200ba933c5c7092d480610d9200a4cb119c350847ea2370e0c88d52638d8e4832930c0bb0c5d48863719220a4bf1d048b1525d90d60252927c1cf249d496e8d8808ea3e3020c8f852598b4218ba92bc4710106178c25352558c8216ea929c5110c5d1ff646287fca4a30744927c0490161493605980f890af232c42b83f68aa719042a952238dae488a906c21b05024832925c6af012d49263f9885b10f6124e2348492a48f111486a520980e248249075245843e446a2e0c1c5016116f62de86230b8148269048842a4871ac48cd52418daa451291fc495247b03e44008876a477)) (q (ReplayFast.packedGroup 6 0x507e4268846a83b1b8c136541b888a116aa0cc5990271440e2209102a82f15fc336541588461ed2a09c42103fd504603e826aa81f18f49d4540da4ae22d41cb540b83160e62a04c44508bf1f2c22f54078a320302a02c15503f5500e220910086b30d643ba540184ba099c1ef53ff8c7a1f3c9d453fd883a117a9fdc63f27514fe6040826aa7ef1aec12353818c724e029fac581024d4fce1fe83f907f6096c18587b9072d4fc63ce87770f8d4fbe12386bf0d761eda88bc0e5222d4fb621787b4a7d714442a553e98ef60dda9ecc51927b14f9e13391da9d6f10fc75b53e5821a0c229f1c3cd08b5230632c885b11814f86119832f06b94ef621580e303f6051c0a9809b0152471c9de53c58c7a10b43e4844b0f6a1f0c3e2871927894f6e06f93daa7bf0b040868741089e0c3a9eec6d90ded4f6e06a802ea7b3040406053d784660aca9eac32d06c14f4e37787a2a3db18e48f653d18f9219ba9e7c24f06e9083e21d865102ee1dec1078377279b214441253cb8d7a12329e4c26d224a1cec2b753c78dbe09b29dfc42b277d4f1636d87d8a74318f49d053c386664b029e0c86511854efe31f937aa77b038c0fd82eb05ca054c9ddc6bb04954ee6222841f276f1f2c23053b584664ec49d9c7a905cd4ec6119835ea75f16442f353ad81c6442a9d5c4a30d354ea62c38670a74f182433653a582ba0d829d1c6392743183c8f6539f80fa00ba9cec58721f14e6e42d8658a73317cc3305397828207ca9cac3652727101c173539188b6100c173538f8e2214aa9c6c4450f9a11829c5c6190a5d4e260b190c8a70f1104230538582de0dda9c1c3d908c54e06301866ea6ff1b64136537d8d7e091a9bdc0e323914de635c937785ca4dd61628724a6e71adc3ba86910e494dc621f83c721a54dbe02a8244a6db096c184536b8d6a091a9b4c43f079e117a8d0c06309761b4404a91a1092d4d9e35692eaa6cb07148eb53638d6a4d860258248a6bf3fa4275818b01613fa62758fe8a0ef1ac43599076a6bb017c047535b836a4ba49acc82f0001437e03d90dea6af1b4412a5355a3564baa9a9c67304a94d4603e92a2a69f00dc8d5932a9ea33d443f6534d8da64d2e35a86faa4bb00e40dd925d23fd4d2635a86f8a68f0144095534580724bf28afc07d22bd4d0e2ad854ea66f00d499b5341867a08a299fc28d0d560d14047933d905e08ba987c055261d4aae35692aaa6771ac4153919aa67312a437b5337898e11fa99ac6c100b24ae2999c08107064892998c0550d7e0d6c125532f8d423b1a996c03523494cae35192eaa65310fc880532785961032992c03901294c8e019932180be024a88dc29f2235175e2eb862e906720cc117531f8a3a11f298ec1bb00014c6e26d853ea6331acc277853ea62f016495d453f80a614fa98ac6ab25d54aee15192baa6271acc97a53118ac618ba900c6cb24014c3e15686b5261b0d541255305867e4c12985c6b10ded4c2628e93078d5a11f2982c6ab045d231e35688c6a607144c3875301865a0e6241fc807107d4bfe35984f30df94bf67638094a5f713e437f52f98dae139c37e4ec79d8e1fb297bc6d90df94bd626f848ca5e71b9413752f180be483c8d0809085bb0d3c16e52ef8fea03425f9c52317e54bb60349004a5d700f41679190a5d3010c973c33d045d4b9627f804b055e47da802c0b520094b8e35f824aa5c30cb42238398a5bf109487e52dd8d6a13ac96dc6d70df94b660ae90daa5af05fc09c52d585060bd45e652d380ea072405852d1855e012c03b92baa59f1ad412452cd808a1ab423f833d259721c43f1822ea59301143568ec6a58f01c43689200a58b3c7441652c3851e131495e42dd85ba0912960c595027120ce419880702894afe02582e8a57b1ab48c8911308fd4aee36c86b525734894137824b21de092295bc6c104954ad63608248a5673b1c43a52b1809609125f2c3a107360dac5f252af82aa109c956c64921914aae022847ea5531b1c1448254a54b1f4422b87c6a3671b4403882f7236511ee021847aa5470c1c941c6df2275499e097810f23ad457e183915ea4b316ac92c524180de499a75bc3cf08b503ee07d8eb6a40710fc22e4fe38cba1f7444f4f5f80d6483c17c923c9eaf0cb41ae4f53866a47027a8d11d08f922e6164869a84b318a42b640fb81f622e47a98fe3054a49e47b0825909fe1b647ab878b1ebe13d635886f884b301ac25492791ec21b3424a8875223a3d6412c87891eae3d7c27a8f510d4216c423f80431dd13f8e7a98f55091e22e47a7920309fe3d5c3c98fe2a4073d3c7ac879125453fb6316856a9e0f480c90748cb891e15ba421c6890e4902e605c82ca84b33d647f6878f24f23d8207dceb71e9a3d4c95288b90952232c27b8f5100d645fc43d88430da20bd412c836910ee200407d80f9000621d488e91ff1e0e0dc492048cb917212a47a9928905063d6207dc8cb01f521b635280b5007e0b4c068886d08f93d4e45c8f532505232e10288cb04b14a9e369929ea54b02ac45c4fe39fc63d8a920cf6124823d7a7a9c4eb1ea54a8e7b08f630f721d147ae4fe39fc615ba94fc6af0df14a76225840ca52f18f43d7528b9032431a7f1c7b91ec13c7e1ac85b69e3b465c8bf4cad8c76152a45cc8b900ee3c7c94b928295af054409c48b99d6e3d3478e8f1f1172) (q (ReplayFast.packedGroup 6 0x1fb43fb80d10a523f5c6ca4db780be0a5c01880931b6e4d726c9ce0b05460a9c6c94e0b99fa1b4c9a48e0a90db14a44364e0ba2be02246c992211b4a049497d933b1b321e2c6d14e05809635a26fac38323dd375e2ae8df69ab700c431686270c56375c049800100ca01840dd8fe51ab647c46cc4dd7a41a00c431686270c5612a46db935d011e34bc03280611fca356c2ae88b50316153c7aa8525153d36de0da81bb035e35246cc8d5b00ae47c46ca84b11b2d367e32794469a4314a42404cfd8e86361a4d2c6d904dd1f561ff840b05d607ac0f687d5134a08748a8947d005e33f469082d3259d3486313862d0aa2102c0f384051a42382c6cf830b1b6e0bdc4ed80cd1211367e15187471c0933f66c283ff08160bac313862d03da07ac4d291510aa2087401782250faa1014a36830b233a4d0a4d2c7d507fe102c17581eb080a07b4a3a920d134a519c187830b043e00bc67e92cf08de14a46b84cfda41a079c481846f1a42367c6eb80cb0a4651cc6fa8e05023a51c41468cfca8cf48340f581ed28d24d0c8ce8e0b1b3e0bdc01e8db7043e00bc346947304de381413a9470a33b51a44d2862d03d607b4292852928ce37dc2b482f708e246746d7546b88e215c2a33c1eb03da1614a35802f0d0e1234a33546b88de519e3a18dd8a6873484967c7431a45483690694671a41483616782d31b3d34f669e82f905ea36e269ec62d0c4e18ac69882f722951f561ff840b05d618b40f584050c4e07b4a358d3d0faa0c249679343043a4544a3e802f0aa211c4a378d131a12345c68c8069241a12bc2588d1f055e3392a37c2d3290651a29a1c40507fe102c175946b0faa0c2469e862d03d6189c0f6946f05a64d0ca34802f08de1544a41c9a50a5236ac17a8d32a8df344c6848d1105ea0b44a34534387fe102c1758d3d05a64d0ca41858105a61a1c4d285290b0a1234a3754838d1e1a1ca40c5850ded4d0e1ff840b05d634f43ea840528d60c2496789630d0e18b4313854f0ad626949a1947aa59f51ac96782d3063651a2a3ec1eb03da51f2967c275259d1f5669e83ff08160baca35862d0c4e157c2a787d504ea5204967cd1304ee0a0c68892cf1a3d52060f581ed05a62694a3d852522a236bc13b8f548fab159c2af81eb03da520416989a528f6149423791511b5e37840178f550da201c4343822d091a20b425487d4a903157c3a68d1aa8ff46c4049547d84920874342802e935310dc22a49a583d607b44d289a9005d51eea3d85250a42345aa3dcd1b0a52373aa3ccde909ee38367068277051a33b2706cd91050233aa6f4cde9051e0a0c6c84de99b3609dc6da4d3d87fe102c175946b03d607b46908db71c1a00bc10e86871b3e0b3c13b89631a7a375c9a18de90da2348410e8d9f059e258c01e868728ea123425491a5015a33f2a3ac62d0c4e16042a753438c5a189ca3a9343091951d627084df056d34f61ff840b05d636dc10e8d9f04ee3484167862d0c4e11dc9b38551105a269441c85231bea34f42ad8de89a7b1b440388d3c9c1b0ffc20582eb28d636dc690862d0c4e11bc23885511bae37a401f86d100e238346cf82cf0d5a09dc4d491910a4620b46fa88391a7b4a642af8d3c9c1b36dc2388de90da211bc6eb803f0d0a092412682751c1a38141578cfd09624692706c2751b6e11c46f480710da211bc6eb84af1c1a51d443c8494a8eb21047c1874f1a7a04746fa4e0d88de375c2388de9095e1ba413a8db700e200fc67e82b906ae024c70687ed223a47faa35c62d03d6189c0f6821f005e11bc23886850aa251ac6908dd71bd200fca3a8d9f049209d415082a319fa381426494778d8a4692a3ac46f1bae00fc34286df059e26a42918df528e63814a388275051a1bec27e8cfca8e311bc6eb86ad059e00fc2388de912ca0aa467e84b128e151ce2388de908de375c257828f1132268c4b28835015a1fc467e8065012551ae313862d08de1544a3682d1135251cca3586270c5a11bc2a882d1135251cc68b85211a3601142388d190d4e1a1436f83ff13721edc99d919b2616345413a82a9095213e48c88ce51a3a20d403281bb23f151ce16886a70d0a11c423786df07fe189c01e85291b9a1d2c6ea89b90f6e466c9858275055212a4678947180ca4d52a36c68508de51b416989a90a52365412482a328df1d2c6ea546d9a220924151946b8e96347aa34c1eb03da26344c5802ea8cf0b44688546582da08228bec643085245f299ac6e5010a4cd2a31c0cd03e9518612d83d10571517e0ae83d703b9517635c86b70b6d1c2e385862ea8b7088410f8308a8b3191405f862ea8af18d49cb5455831e0654017543b8b2218142dc435b86b650eaa29c2c7061d514623784730a95513e3b4876f0d3551360c28214a89711240c98210a893446432e5447841a49d6410865ca0ff181ca175065a4ea15c2745d0651d1612c483f5445820e12942b75443813a04a2a20c42f0f654fb632593eca847192ca11543f81ca50daa1ec581230950ee35f824ca853192ca14543984ba0c463a0830d8622100c186543782ae07f2a1ac27303ad50162139404a86702a415d543184b60e6aa05c785281532061db83ab190150be0ab85b8a4ff49fc185542d8d6a0932a15c44f0f8950a60aa9422a84f039488554258c7a1f243385423885e4322a10c0c30a5d) (ReplayFast.packedGroup 6 0x33dc25a8d0719e535961ac8d41099e12f46838de09a87350c26484cf1b9d350e67b84c119e135063a38d869a7f1d1c6ec4cfd8fda023a1accce90536369c6a18cfd006635041ac94771b790d666a08ce906b2369c6a18cfd03da07ac10e8471005e015414d840b080a157489a8dc90fd620e44058e0109c61d1c69f805f114a36e437288b52286170c69f8d571aca229409681a91b7205e41b4913a9c031d1c7004dcb80be018469c91431a55372601980012646024c0d38d3900c24d246954dbd8e8e37aa6a0cce91b4e350c67e803303da07ac8a8829b1a823414350855f0ab634d476393229a8333a46d38d431a8233f60f681eb22a2345c3a38d23007233f26a1cda719d21d1c6a18d111a4600dc67ec55b19fa34623c7c6b90f1d350e3a38da719d20a6c0198d430ab6361a6ddc74f1a35369e3a78d789a8b181c2534d43a8ee0a6c374862d0c4e18ac7f2934f0e8e018c02f80611bd636b469a8d5f22be4a8c1c182ba9a8300cc67e4d298c5a15a2693c0b51ebd341e2b381249a0301ac91f46eb851e4caa1acc007081607ac1ff81ed0dd60d6467886b922a20b943a38cff0e0a1e546808d070f521c9a682c55b1b9933be02b91e08f1f14f404b4359853617bc003840b03d60ffc0f6879b0f2a1e3c1ac915105ca34146778d251b92368c9a7874700c6017c7078dbb1a820e149514d058536349c6d2934f0e8e019402f8e111bda159c6a14cef83da07ac8a8829b0b6a33bc6e58d291b4e34149ac932a99df1ea46774d0583d607a40d381b1036e35141c3819a99df1ae423781eb03da1c9c395869521e10d66313862b1b7a376c6ef83591bb91bae2f7800708ee1e6c3ca878f19de0a6c3754cef8c4e18ac6778d011a0e34141acc6b70eaa1ea41ac85b88dd71e3c01c932f242621a48cb87470dd61d3ca38947b00ca51cc2fd8094a8f737aca3acded0f7237ba997c039265d51ce0328496a8e351c468d8df72646159c69b54718ab6157469193231a7d51be38291b4a8db16140954f1f8c4e18ac2dc81eb03ce189c3158f1f02cd519e35c933aa69307ac0f485db03394d0e11e82e4a3b307ac0f6869723b113b635c84ed267714f424652eb8f5216da921c0650522490a967c285248706ec04a522d83d607b4916520d8c5a1b4c36b85689d9b024c76687eca37b1abc27c86f69ea31abc37b4e0b8d6613cc97b4d93905e023a6add359045933f614d9476800f001c6c247d580c206a404740078faa001c67e862b0c4e013402485b89a9702d40684cfd99fa04f6095855f0241001e1ff840b05d61f5467e800719d204f40268d710c4e18b4026855100920b4c35285291772352c3a68d529a9714a4313862d0aa213ec2ad8c351aa212bc6aa86d32616382a672cd75095e36025dcc0a3014a2ee461a804b03ce2c440188bc101422a7c0a0848110e21f8c37982311b352ee602680491c161b4c8fa81e71622012402583ff0812029c1588a9f06ba050460d413d8c5a0ffc313840919ca013402580490aa248343a58d1f0da6382c09e947b043213fc8fa80a705622a7c68a835d077a306a10cc6270c5616e209ec6d309fa4c2a003cd0f19fa1f540038bb91a9604f43a5855f1a7504f6032846905a600c405a874b1ab6375402c80571b36355410c828d045a20b441888350fa61fe43f880cf027a023a6adc4b110d9352e2ad874b1bcd348626785671bcd2ee6044812a800f0b4c67e87d500620ffc20582eb0c5a079c31384091772089410c86a7051a4bac41688350fe2352c6c9854f000e11a40329355011e12c425b8dcf1bf2015c1b28d53068a2c2460d80c7027a1f4a003cd4b0da602240188007024a159c6904007851a1a9c97588350fe220c43fc82d326aa4c8c00380d10a4a356a6c9cbb9051a1a9c97588350fe233f43ea80310ab6364c9aa932300ca157c69a4d9387fe352c14686a725d620b441c86d305a6102c1758d21096212ec6c98fd71ba1364e3698d93112e376a6c9c065051a1b4c6c992fb054e225c6d586d12532157c6994d938c4e0ffc3db822508120d7c6c9833f183d364e44b8dbc9a430a3435392eb106a21bc0188d93112e34846e64d938c4e18ac6f184c7237a37326a5c28d0d4e4bac41887f905a600c46a580d1000e4d5425486b12319352e0188d4b00ae149414686a725d620d43f885ad1a9a354c6f881b700024d7425d8d5b9a6e159c6f04d4d8da63f5a6a5c5290d621a9c369947b0dee0a3425484e526aa01946e64bb999fa1b4c16987d500620ffc20582eb0c5a07ac313862b03da2ee46ad8d9322a2015435a8239055a15447058d4b28f61bdc27c85b89a9709d43698c1b261612a49218d4b1a9e353403186a5077a3d44047524383ce2c44313862b02822a7c30885b89c17189c31585be9b270b4c01883ff08160bac3138d9100c6490c3db8d930da618b43138e0b18823f5c2a8524384ea1ac46c98e0b0da63f5c37b8d9509521a948cec47d1b6f21ac0494d938da614a42928d951fae3d526adcbb905a6022467e83ff08160bac6ad8e0d24860ffc31387b7178d356e6ad8cfc977333f43ea83ff08160bac6c98db71772356e35a919a97731b4c13782f1244a0a5c1d082d307fe10246ad87ef248621141af8327076e2ee26dbcd9319fa1b4c16980890faa00c41518db70abe382e3a68f549b6f34bc09280b51b6e)))) (q (q (ReplayFast.packedGroup 6 0x102c202811d1a5a0c2486a920d1ad60bd48c34bb9800e025c46989791ae2025c469800712f223fc13a897b1a1e147401f8d69059e4d9c41887f91a962ee25dfc0450d5a444c9b34bb9823a34b24bdc007012e25ec4698979014623fa4eacbb913aa12bc2628de2977337346ea84b91ba127566fc8de692f707ac0f6897b12fb1a14343802e92f7001c04b88d312f223fc20581eb07fe07b44be802f0d2625ec157947092f707b40f5897d005e1a4c00387291a1e07b40f5897d005e11c4003809711a625e447f82750c5a102c1ff82e505420aac5dc89d51b9a36ac362807112f625e46d5855f200a34ca5dcc4711b6a379c36880711772157c8028d3a977311c4316897a93ab11c4205840517720c2c08e8d3d13aa12bc6de4bb988e2102c202855f06122ee42578dad1a6a1b1c9764bb987fe10144ea831d08b6286a4bec00708160ffc10e869528e125e635c804d09e24cea47fc97d11a6025c20583ff1772087410f82e51bd2258c47f82cf023a087c689840528b6342417a896691ff079c47f821d1a2203342c08978977338241ff840b012e37ec02582e500622ee44be88d31c0a343c6b882cf0dd620d4437927b1afa13ec5df8ce50ab63502704c0971bf6012c5dc828f1ad137ee5dc81ed03d600bc70482990d0a234c04b800708160ffc97584fb1bf60b946b686270c5611942db52eb85060a3c14c80b1245a35a46b58d6d04960f2c9124e0988e225f44698097000e38244bb920d99ca35c2704c6930d0a189c31584fb0b121c949758d8c9bf71a4c34285890e5137e62568dfe977336044bec8d3012e001c31686af09fa1bec36986d712f704742b848d3812e001c4bd920d1772234c6f982a9254d234e04b897b043e345c5dc8dcf03d607b437494691c12012c01784711bc212bc46982991b8648842328dfb0f1237e2469c47103d607a44978977015614044698605033a25f40b68d609c132ee44bd920d28d2025c10f8d17000e1c1431686270a9a102c1ff862b05ca38247aa828f28e6012439486b70b7d51a604b897b043e345c003920d0e0a18b4313854d081607ac1ff81ed05420b94051802f0d0a1ca25dcc09712f6087c68b81eb03da343c5dc827505520a84a34874f1baa366c6f38523007e0b3c35691910956444e889847ca90712d42608dcc97731d3c003897b0c5a189c04b821f1a2e153490692a722be343c20581eb07fe07b46ea85231fda11c4017804b00920b946cd8d55059e1ab45dc547d805e11c42b5547b8e8e348a906c09712f648343168569043e07ac0f6946988e2028c017520d92f6102c2028d2925e6043418751af88e215a28a8c04b28f9382668d82cf1ea9267e6b4828b1ad925ee04b800708160ffc202897b05ca520c4cf830b1a52382413a8de90d5e483427586fc9c1338248d78d0e9c133824a34499f824e35e44cf915128f5520e093899f1af252148a89482a90b51eca41cd6b05ee361aa3dc5670e9e379a7afcd9105ea34ba704c0a3176d345e0f581ed08de0134017499f9ebe123c1ff840b12f60b946bc8097000e18b43138d171a524544704854d133e12d45f9c4ab1ba9267e6f4899f014a028c5f98d70933f37a40f581ed133e00ba704cde903d607b4026802f1c12267e4cf8d69059e02b4a39499f933e46be1678d689c130ffc20484b50966366c6ff85ad0b5e0b3c7048d5506ca0d144c85151800e0ffc205897b05ca025c357920d249646bc8c94d17891e18b46898d1104ee345c8c9874f1a3e13dc95185689a2f07ac0f691511a2e1ae4026802f0d2a1ca28a8c4ab2366348c925874f1a3d3d7e1ff840b12f60b94003862d0c4e11bc34286931ebd25ee6bc81ed03d6454431686270a9a087404b804b005e51ec68781ed03d60874025802f22a235c4313862b0a4612ac51c80ad12f635ac141827f1b0235b427f930f0b7151ee2388d74a8e707ac0f6896312ca00baa38c2e50e514d662478d28a673364c9a0521f8502487a997c3d705654a8e357918ca5271abc700c6d90df10e4626183911c01496e94985e89ebf15343944dc9812646c49004097812e04aa6e2c06324b648021c8d113118d0d6614b8dc4812f0d646c08097000e102c0f583ff080a07b43578dc905ca08741c88cff1ebe1be411a82a3005e33b418582f7267216144ea4f5f83da07ac8a8922d046a015497d821887230e4404b862d1ebe1b5c2b84f5f8722102c04b83ff1b920b9400386af25463d7a995cd131b7236b46938d30a54708740f581ed08e2139401782350df50e461ff840b1b920b9400386af072212a437f8235247f48b437b487b806600e468b43918aba07b40f583ff081637241729151000e1abc04b8d711aea00e4032839110f61fcc0498281052e35ac6b68fe58db23f921c8cd870aba35d43648390a42735c42588d749b9316046e4518798160c8c6314dc98b0a3722878c6c923493f9615386f89ebf18b42b84dc9800e1abc39486890ded369e8c380d0812f001c6d380971b91384670884bb09623742708cdcd098e378a707c0370066344204bc6af012e1b4c2be86f69c030a349b34dc986b236021adc05506b5369e1ac8d810da6001c1ff840b05ca1aeca404d0785461be21acc007081607ac1ff81ed06b235046838d6522a20b943c74d658ab6359426484bd1a09359667984af19e1341e6a083591aca) (ReplayFast.packedGroup 6 0x36141ac82191ac6004c04b80531b5636b4258803121e236e26a0cd050026025c02983590432361412780631a9e38446a98d411a7a35943f58839240209543688dea9acb00c40494d538026358c04b4d4f9a0a004c04b8d8506b208646a78d531ac71b4c0754d538062018c04987eb1072465c900917f1bd53526009862d1a91353e009809700a618b46a18d49a37a1b4c6a085709a87350c25884c31bc1350e6e684b71b9d350604b8d37823634a2075c01900361abc1ff86270e0a1a6c6de872501d61c9a682cd8506b2341469b4d3f8d5a4d6a69dc6ad25d134de31586270026025c029804f0b71341636b84e71ea12fce36b86af114b139437b44ed8dae3d421acc0891b0a0d6427684a9235a36042648d431aca34fa3c7c21d00a200ba276c4ed1b0119e688e931f01dd13b61ac80891b0a079c0f684ed08e21d3c4528031007200dc01a8df90cf21e3c0778d3b05c23d52452c74f09da0d6469b8bf3114a11c42478df900a634146e74bf386b213b469b847117e637e40298d3e9a771ae498d4d379a821d3c2768d3b114b156c6d780630432156c2b38d3728fe229269dcd4117e71d3c27682191a9234f469d805f01261fac41c92a917e535260788d3a9a830d6427684711bf2013c3a78d411aa61d1c2ad8d569a83086427686a10e9e3b1c37280930002017c0db8d410ace34ee3a38d3a9a83017c6e58d369a7718b4313862b1bae452a68fc0631ad51e3e6ca8d4f0d76234c170824d06aa0ae2276c359011236146a0878f006200e401b803509da15cc68f8d218a9235c268fc1e703da03bc1708d951a9246b42d7850889db36140f381ed0cf203bc1708f551b2a35242768d988f1f1d3c68f878f043236140f381ed1bc2150c08d80ef1a6a0b34170805f1b2e024c41788989a3f361438280df01c201440278053043207a468f87ed01260004032806300c2069c6e68d511b2e36b46af86a126b637d46df4d1f843236148a38d0d1a9e3654351822f0e520d1435b8dda9a1b4474932478f843251da363c2cd01dd19e62a185491b9d0d6604b835900fa34345f98219012e0d6403e8d0d1b0a19e43c78d1f0d8e00cca3d46c7812e017410c80930fd620e495482f704321b1c8d28dea9a3f025c02e8d1f1b6a381c0198dc88f1f025c009878f1a4234ec6f34d21897a358a686c3590abe025c1ac807d0cf234846868de71a3e36d4019921e9a1b19e41ac8d21012e01ec02e82191b7621043f88879012621ec01980351a32343468585af0d8a490468e4dbb843219e41ac8d211be61b148d280331b7537ce10c867906b2025c03d807d1b5a357c45794749a4334846f984bd1bc137ee3828021004637561ff86271b7b366c3dc87d89b371014204862b0eba1ea43e14d63899e378425484c912f637326aac6d111351e3e8db809700261e3c25e8d3b9a7612dc6f9478f9bce133c2648de11b9a1e3c6de4d3b897a12ec2588dff09da3752697cd2f241e368268dc7850bd9343e26d946697e736d43a38db8977334dc6b08d1b1b5e2ee401980b505ea40125dcd3231a1d25ee29e914890ef36bc17a8d368cf3025c03f83598112048210ccd8504ea08648a88bb917e6234c04b808504ea08648a88bf311a6025c5dc807d22a218b42b88705043209d4204862b17721b7c1ac933305360a346f38d3b1ac6366c23480650d76234c04b8d1f0046004c01980b5236a092c124835506ae0b346aa875d035204b493982f101f21ffc40087f70fae21dc3f78d4b0cf237ec048851d1baa12a48a4435985360d6210cc2750c5a468436b86d304324bec2b44219a3421b6470682750d5e234c04b801304960864674897b06ae4c3c31586270b7525ee140897aa34309d494f48d380a2234a706c2191c1a09d49494da380aa16f26cccd990b6a1e546d151878f0a0e7a091c04f0245454610c8ce897e735a414a8d80933f2fcc6f948d38d760b84124421991a635ac03b821904ea025c8a8899e91a7086413f8d6c843309d446981d5230e086491092932311086646981c903aa09d4315821919ca1abc275925b1fd108668c38219231f046404b421991a607540e78fed12f208628c3c27500e601dc03c8ce50c5a461a8a8c2e122a1461e953857097e72fcc6f348d391a63c7e0098047012d25f60f581ed12f9234e8c3918f11a537a60398fec91a749ec8d0918704ea02c4469811925d637a427f8f1ea5d718b40f581ed043e51f293dd1a1230e09d48c780b11a2e087ca3c518f8c5a463a8d0d18704ea18b435d824905c246828d5c62d2343463c04b5187823e025c04f807704ea1bfc672511390d649a2419c6ab068a20ca802c0f70fd5400e15692f89c130a0417a81af06d64d748d882529c0b43848c84dfb896212526fcc1eb03da087c042802e9bef1ab40228da9a356464233bc6b525f1086e13d809282e30bf4365900281ef086c3fe883904aa094c07b867702e21f4a690c4b71a41344e6fb92011b5d344686c84549a1302149794ce59b020a0c6b54bb985020a6c6da497b852e36a247fc1b10b8e468204bc007012e234c4bc88ff015a001c04b88d312f223fc20583ff080a25ec5dc82e5046e08d4119871b043a0abc155922d23b21a6c238845b241a27d450d8d6d01520ed44734bb9800e025c469897911fe07ac0f68bb9043a1aec02582a1055e0934017847112f2)) (q (ReplayFast.packedGroup 6 0x193431a865c9a43065c91a4d1fa2d6082a68ec40307f20b9a68cc42703fd344e328816d0415342e08590dc9a0b111c9b64cf788a21f0a679c40707f633c611982e699db0c2c18780b7273d335e212939306bd2f36288857f0a9d2ee603e91ce941319248e449e38e46459a2a2c7e9041914de29b85450c5d275635b946e86f700e435092fd0d8a00e435085fb227a11fa1bcc37b07da0de24e8c0632551252e35d82df0491238e7f484eb10ee4a5243dc6b309be4bd404288b310ef1904288914e8f1f01d409781c503411b2630085ff0bf6335a276c1eb03da1e3a12ac345045d03ae2be91e2806300c40758ce884330f6415940eb81d605c6039918e81d703ac6c284ed095221ec03c817108ee09544ea41719b0a03ac276887b00f218b40b88dd112f215aa0b8cd8501d613b443d8077013a01d403c817112f21b1a0b8c62b01d6179c202840b061212a410c8d850d9246b40b88de110ee35842e38bce82e3017425482191b0a12cc2658d351a3236b46f380b5254605c46f5487b89523c7c0f5862703da025c08f91ad0cda1b242388df9005e35e46b8840508160c2425f8d391b620bd42bd89e28d931b246f18de1097e3732364c6c91ba212cc6e746c9895a12ac6f846c79ae235f42568d7489db3c7c07582190c5a07ac0f684ed012e047c363947d1a5a101410f945b13a20bd46b546c79e3e18b40f581ed015a51f4202821f28b6259c6b582f51a5913b620584050c5607a403c809f00ee01d404e809b0612179c5e692a11aba0bd46954255a54601e412a44e98d5a011436440eb843213b4075807909d211c478f8df903da07ac01780971b0a46b408f922d094e176c1ce8409080a0e7c363862d023215b49518d808d8f025c08c8d711af207a436380a90982252c50488e302d63562363c40508160c244ba8967098221da075c03119d203ac43d86c6914b520c6f084af1b9d21ee6f480eb914a21ec0758d85081610144bc811f012e01dc0398309177201cc6964bb980ee48346b5809d25a922960758d8090f713b427d887a8d8f1b1c04b487ba3561b1e31686c68d9347fc1a292ca8d8f04642b540eb806203ac27f8ce881d7361435793dd1b0a4a8c07584ed013a1bfa276c03119d10d6602286ad232103ae10c80311b0a025c8d68359008e352407543599b0a1abc91f42558c5a01cc2b840eb99e633dc67f8cf119da12ac8d940319b0a0d6407584a9254609546948d85006203ac12a83590d8e484a12ac0eb09523614276835881d736141ac86af01d6095436b88a481d703ac12ac6c91ae903ae43d803106b208646c284711bf248ac68982551a3e35c42388df903da07ac017821d01d600e404987eb107248042b38d0481d703ac6d5425588e200c46fc825500c6017c698425588e200c46fc81ed03d6344c017821d23b221ec1ac8d852456086468582551a6636ac6ca803701261fac6ef88390f724a643678ddc84ab08741ac8d85245611c40188df9043200e404987ed0fd6447441c80eb04aa1474983847d1ebe4d4a12ac219006211c46fc83591b0a48ac10e80eb0072024c3f588390dae1abc0f381ed01de0b3437b8df709363d7c12a82530d9e0da43c38da481d7079c0f68d91177203ac6fb4d1386b2344c6c24d1580723b32689c6d70d5e127c37b4d0b9a0a1d246e78d13007251fa682c1e703da36846ec80371bee024c16687ed01de44749844bb99b2236ac01b8db7260d21ee682821900621b2404b8bb910f6017401080231b0a0d643578d190066024c3f588391fda01f46d692011bd61c1436987251a6e1a6a682c097011201fc0924bb980ba008c6f08df9010601fc5dc487ba3260d6468292230d920d646c292a310f534168c9809700ba1b241ac82191b0a137c68c803301261fac41c887b1a0a01f403d8dad1abe37bc3dc92111bd921ee3a48dea8d930d6469086c9006600d4685887b0b5e3474707930f1a2a16d43cc8d249a431b2401b8d691b0a00c4364803903ce07b41708d2101dd1b26032803106b208646c281e703da1b246918d430d8e150c08d80ef059a0b8404987eb232e34bc6fb8d33241e37626a1cd2326b1350615188d29a7b02240944d2380621b246c280650432024c3f69147223a079c0f691a50ce61b3469180ef0a3a152423e8ddd0f72377a691cd8504320b3417091911ad11b266c283590d5e025c01180210d921c14369869b1a4634de3828dd49a47025c6c28359091e34f43648d0500f601f4357870500ca086404987eb232e1c94032855f243e124c8c98d5d0b8e13cc6d84d05812e008435786d300461c1434d862d0ad615f46fd87248d93019410c80930fd6465c41c8d8506b21abc6828d370db2469433986c91a464d546838d2e9a7b36141ac92a300ca086404987eb10721abc68293dd1a6f123c9958d3d26ad341603280930fd620e404b807d1b0e48046b546c789de519a075c51d0d8d00c6009809700a2013c029803106b208646c2840b080a34146a086d901d6350c69b830f04de0a9c6a780651aa6355c0da8d63012a35443f591971a5d358e6ec92f11a65355e0098097009e00c48788d569aa743c46e34d519a7606d48fc88349a9f37346a88d971a7e36fa69bc013012e34140758d369a871b64009809700a638448de8d4281d736141ac8d410db2004c07580969a8335046828013012e) (q (ReplayFast.packedGroup 6 0x51c6a388f7ea9631dc490a54af80a2013c1ae45df8e82177aa56c7cb224d52ae281850b093a1be2a54c7070ae1485621492150f6d529e1b0805506bd4ba611c92e8a72719042a886290b7d2b2656494a684930924025835c95932b249c950d3889e434aa53cac9194d14c623b8530a94b1ad43588362a947126c9aa4bb182de05ac5d854a18276080aa4fc6910d121e1aa4ec6050b2244ae241912aa9371adc39348c390aa230aa4cc6e30f0d52563dc94948617088410f830aa92f145c8a7424986ba51fc124549586020e5a708c7391c21524e35786f929231a24393473f832606340174117822e34cc39f948f81020c22a46c407061d177e2ef85708e7f1cfc187548b8a2237ea13ece411c6a09f471953ed8c96079c9f6946b0e0a45ea9c2c77b270952262c885bf0b7618148d654878b3218ba8e9c77123a552164129483902606fa9d5c56d0ade145c9d54a4b9496293c017547f86ba1afc1b04df5865a37d2a3ec13b284548561af86bb24294d961969364a8f714846db51bd8a2246f2a3cc32d1b99518e05e840c850f0a1ca318e36a8ef05a40df5475878623c29dec6d3277943de87b84549a3f194468f54678e6a519aa39c49b0bcd51c613e8f648e7f1cfc9128308a7cf061c9f3546b99ee45ec36d92f2a7d310941a593e8a8d31f143e187351c1d519e39d944ea8cb10943b7871f0f61518e14d82812015516e24e856ea8b31d0492f86e30eb151062578e78a85f0cb41ca540b879248faa04c4a1275d4fa616c840ca7bb085403d90dca7a318942b8429d884a0a729e4d19b0df24ef636a87c6a763126c2b4429d847e1ac41af427984f20a441428f4c84f338d413c8e32850f0a7414382851c810a767b5829d1c694e7e4268816a72f0b148ff5323842a4c8c86e5349a69201d40d0539387622b4a66bc23f19ad1f069e3941d0f814e2603b9224a39f01dc8e7528380ee4a0a194c32926f704ec1b251db889e476a6f6c6491bd94db622690eca6cb065c1cc536382d60dda9adc16904293b1e3228ec6a6b3020483253578c9249da9aad2850bcd4d4e21983a908a94d3e3e88f86a47f114491f5349865e04bc1ae5341880e0d9299fc7850f8d4cee20a841316294cce32187b6a65708cc17451db8e7a1cdc8ed532382f6043a98fc6bb06c94c2616491fea60f100c3e3470f8a2e1cd438752fd8936140a97ac3cb065a350a979d0f30fb14b56321842925a94bc63bb925e9f071dc47c152ed8652350a975c77121f54ba60ac835ca5ab1dc43db52cf893615ba965c22323f1484e3a09212a5870b1420642ef83020bba8ecc0ed23b1044e0bd92c0821f044c08751e98c0e16448f44111822a044295ec1eb065e43b295ac5ef03bd4aa6a0893c8a54709447b252a182ba0d7294cc64521e54a56040826ea52705340af802e95930f0c1d58ac8a4f7101c18552658ebe1e82802c6412009496e21b83c31a22344a8e9c42723a5490e0ae8362a4831c14173523f914e01f486e522d82de06fa45cc40707fa102c45c4a8595be05dc542522b880e0ff41af4cb988e651aa5cbcac9197205b45cb522186621d7290ac35f06c2015412449ad935a26c434d5213889e045c89651ff8a2e1c3a8fcc32f005d476e21290ed21fe0cc434d4def8c82120c6f785b6a3b3192410151bf91a60d92707c7831c1d46f6320854a8eb30c2c8da830e8bbf458c31786e10eb2177c3c348b9a1fe22e420651b7886e10cc5cb51a1886a46821bcc24f06f146d603e9224a35f3dac7b987891ee10bb615e82eca35708cc15b51a18866317a8c7c331081945ae0bb8206a2cf1a0c33f8786a2a311cc8d74f5f884a3d7a8a5c23f05d144f66889174a0ff33cc876507780ee09aa802c4830a9502f605e82ca9ff308f41744f83890618442de4f5f85ce3c7e1a5840c9d9b11443e34ec782c6080a708c73d0d35383e3bf869a9a9319146a44e0d8b2616da704c2c52605381e308942e9bff19441064dfb8afa45e26fcc737260537d6224840c9be705a49f44da1884e36826f8c1770ca2082a6f7c6290a9537b6212816301da080a6f5c2c121a137a624185bc893f127c2b74de786520d826f1c2330575378614693549bbf34bc9de4ddd80824cfa1bdc4af06f537161408dc49bb7018c7044dd983ce51626ebc063259d375625d92429ba30a3c9a74d31808a4b0a456c0631159267e2888d3090f7365443d42558d560952452c8a5133d0e4601b83909b9b112ca054dcb8b2241fa6e4c1052885371e32894648fab00d43ea4dbf88324e5a6dec425276136ee0209340918f00f44634db9808a4af245fc5fd117d1e9e03492988e071e9c3814d578836355a5e6c63b179936de02293069b6b020c9a44db18d5e41da6d7c423281136b626392149b5701d49b24da588564dea6d0c6452711366631e93d085bb014416e4d9785063e0a6cac4711bf1364602c92b49b0f192ca204d6b855e4d8a6b2c4f7252922d604288b49ac701648df4d61889e1cf412f91069abf18cc6aec5790cbd355e31b94629aa718dc22a90f728c5354631a84190bfe197488c94569a9f45248d682e49a9343248e480b72265350e214815d0ee20d8269cc25b23b534d6288857f0ad934ce2268117042134c67fc854c9a5f038ca024d2d8c9e17cc0bb85d3218a185c93a4d2b8fa2449a694c16b218934963e8917a9a47) (ReplayFast.packedGroup 6 0x56d66df92191a254e9619683cb27493ade20f8eb6aa631154a988862ab671cec2b453038e2e4c0aad8c71d0eda1edaad7c41129b956b63e59176ab571bbc7bf55a98c9a17cc32e55a7883207caad0c07d1349536e1228247002619fc9124f8382ba3e0a703c6451c0d0dee032837a9bab00dc6ea5457882a56828b5c43b22d54c261e894da8227052c0894df9859237e212ac04104a93f963588fe48b371064a2b4337866e166a39cc7392611102e20580310e220ffc1754ced806e3d52185c30b19d903de03380f6a76b10949da4be582d22f92933c07b24cd22c623388b09a5b1dec6964d378d1634daa06c083281943de20a90f699af1ac466b45db8bb6562aad2c6351259568e20d81f4ab43106c6194159847a0562acfc01d002603ba96bcd57184143de87b81f48293052496b559d886e344aacdc08123ad22f621b88bcab331374309558b8106129a816d5590cbd3a5e029848c9cdf41c4737958b1d2d397e8168e970506397aacbc6290c4a16eaacac41b03e5564e21487b6ab2310041fc835e9d5314a4754558d843a5632ac7c64b0f6d3b1e3088508884f109c7634ad78b2a2b5a2d4c3310b5137d60f48df49aa7106c6a955898186422e20a81f4a0e3562483884b12115563611082e6ab1712bc73d5589897a132482c5535884e4a4c9659534ab0f1c4401855858bfa246aac1c6b10d6a0d7a816c281053640b2ac0c429289e1edaabfc6470a953f867f08e5f04ee393a7f0c28d05023f82abed55b135155ee9d7957984e61792abbc1691e3d55d621e8f1ea64711449918214aacf10041b252d78b2a4b5aab0c21d2ac11fa632787e904114c8e2288ecd289a060cab39322aae752bc07755718bfa3302ab7cb6d1aae2bb2070c0e1005d2b5e1978ad6a6c31aec9b052d7865e4b5a93ac64f24ea0822ab6c77306bd55ae31a8633169d16a63b591c08b3f16a42cf55699d9a114492b8214aacf1a643478786aacb012c8ca5563815a04a2ab0c21f0565557e40c8d56aabb10f46325395884a4e52a9dd53b07820eac5ad415982b2016aaadc41508262c5aaacc82104153c7e327927504150d3e1a78f1ea53b0cb494e55578bfe17f454855558bba0852aa9c40707fa0d92aa8c07b00fa50baaa7d11d243955363198baeaa9718cc66551f9a1fe47e4206554985f20bd47b7554787424992aa2c6f30f494cbe119932e9413039450455438c9e10dc2a2554188660dd2a9fcd11041954f621e8d9eaa772d741d78b90aa730eac5b555378be62e7aa9ac203005e188c09c54478c9e10dca2355338c5215c2a98c85b0cc154be2ff87a2aa5b19342e75323830a4c8c34b868d0f0d04f6054813c840f10f40f28206aa571444073858122ad549e0548128a2cb190c8b287af0f6a45cc1fc873b0f8953fe2248d0aa9d7042c4644829888a53ac414912729fe549c4149127063653faa94c43d1a25549e1908c10a9ff2f1418b8bd0976307a45d88210a7770bac02a93ba972f02042f349f98c8645cc3d94829888a448c22287c322da1cec39a882913fa27e45cb8c9e90530bec9c184450f86449ca6b911f0eee2ed45a98cbd15c631f421c936329fe214c30a882922e953fea7f9362a9cb17ec0b694851a252e5e21194e486e719146d242fb8886342a103d0d7109a215c10382fb06e52a165428b96aa2f10eca8b51098d5e44229fec44527f9549622287c28d7f1afc3ba4dcb8c8a372aa91c095105e464219cc3cd07a60ce25d8c13508192a165d88a84a9c719142dc53ed88a2079c21790ff27d90e361ee8f86826b0e3409a533fa67e538aa90c60b28e5547e2ad916c84730ad415980af0ded04d609a951c814f0f5c11c80a7056554763ad8338a79b10ec9e64115822a0c32a6dc17d29b54ff61e993fca3b310ac8ec434988220d22a8dc645229d54663bb87a0aa2f2094428936386560e949b155158a2e1ca2a89c3a5069154466708715188d278e21689e2aa1f10b4206550d833a04dc31742ed844a0bb2704d0fb0e461ee43c08e0922e5542e22594fd0e6a1f1aa84c7190e3e383aa80c45103d243fca8087b4aa0f203c0bc5505888a53aaa81c3a506ed540638c946aa9ff213c40c8dbea45b17ec916510da21a36faa7ec69b1c1e1cec3e353338ebe4ccaa7dc3a3297547868f08eeaa9c353eca708c8ea9f70edc1d38ca6a3c347bc8f054f986560d1aa7bc25b088e441a2cdc59b0eb953d620491c0a9e705a469953e3887e4f8aa78c3b521ee36faa77c21d043e0ad2a76c333073153ae20f8460a8ef17bca3b54e98f0a497aa73c16d037d4cfe1db83bd15a51d8e225933e8ec310fc1e6845c8cfb1d843b1867ca9cb190c3ec54c78ebe531aa71cc8f07862afaa70c3ab1909117e211845ea92b096c682830d080e5252a6fcd8d10ed49eea6f8d049a7308240b494311a721ee493d54df880e34e2a41d483103553761db8454a9b70ccc69c54d98b2a164c19c54d7879a118a9e7c777279d535609f81430fc1534e0c5878523f553461338308a99f0e2418454cd86661032a65c2c121fa0b9c02894c98d6a092aa63c225068d4e4e2449392a98b1ac437c868b0ee9530e35a82e8a98344ac3149178a97f062c8fd54bd8db246d2a5dc43308a937c621d8df0a97320640f952b780b24ada9e6c1770ca20ddc9e6820aa96f1ac43ba54b585d60b9ca59c05125c5))))) (q (q (q (ReplayFast.packedGroup 6 0x11c423785850a094366ace90d91351586632790c5041654f621e89cca8eb24e418e8948a65f5864238846f1f163e6c2578fa8a53318c44f381e721e5467e237953d1f3145c625e8e6c9a3722144514a63a2e21152527c03121e528b6aaf889e942311c423a818b1a3527f60f3864921e5279e31a8633123d26c68ba88212b7123b62ff85f311d926b615786fc924f03942a648f191e2249c4c0c1e72531256e072842691e326c4b1d8a2d14c6105447886930d1a1a14016802300361a5c014831d064a0c8c4f38981135a02a4b1a8a4b0c6e07cc40c885f2bae256c50883b704b64cbc4fe49b1ac7628b4531841511e211cc237947512b6217c40c81f303de18c431b80c3149e154439183231361256e349868d0d0a1a5c18e95d708aa26a44f38a110862256c1928323130226b4084825b233d58eeb1d8a632c871f2c414563b94c629063e5917c91e32904478813b2c7604ec23a846f0c8a16fc34286971b42508c3ba54e388de11d4a71563b924e0504b1d89fcac8310bc1015203878e480ab1dcf7f14c53ad620e8eb4ac5f1144a26551988520d827bfc46f08ea1dc47bbc6430b7d29663af9518948358ec516962f14b23ddc3088a409eef3dfc238846f1eee0edc1d589fd14220cb46a18a629eff1a3434280ab015229044c086fd0de60f047bf4a59ac5e18440ea868d0d0a11c42378a410c0e29641e889810dfa1bcc7c78f9f2c7f12c47204a5994221a34238869708de29643c3877b1c8e3e5c2588fa29eef38dc7bb84b11ef158f619583a70ef64f32b1dca63084658ec9c1938713020c6c4f3563b8f96298ab1cc5812afd58de1ea8daeac6b11cc237872301ce4442b19c3d90df158beb1a962f2c6558d609d962cac5f41c4520813b0d1a1a14238869708de16f43ba83d72c5d58ce8388a41027658c605581e0ac5f02ac37c8506ac5b11bc23a962b8c8616e2b0ac1e70c9643ca679ccf31b793ad619683c706c10e5619683c7087e0e52758ca550d261a1400d846f005203bc39689b9019a355c7588eb510321484b0a553d88e23e94a9e84af1f8d58a66ab9627a2321982b12c57914713d3e377952e84f309e47a74185946a11c423785ff0be623e452f8dcb275e06140c5892d02d2258450b8415218a4364aeb4583ac4a1a3434285830ded505e31d94168b07160c8e6562388e611d4b1146c783ce1b1ab12cd9920e2291c238846f0b061402b11c1e90c5d4e4620f9390ac4311048cf5071a0e2588c25c962109521a34342846f0dee3e3ab11c46f2c4211c47c45621a0e212b426284712a7a3e7aaf0c6a72bc1587e1688358ac3b0b44af15071a0e254f47d95071a0e212bc2378f8ca92b112ca4a507188e23e72268d07109761344263905aac3712b425c8e70a33301148cc561788e211d42f2560f898a39f2b06cf8d1f3a12c471f4e9b8abe3a6aaa7c57b2c1e246a75fc64f087640b2363c63f21e519a62c6872e899711c42378ebf09961b1c6ba84ab2c25132eaa7847308ea19a426586670c5d132e238953d099519a623984750cd218baaa7cebf08e23e94b0b84ad2c263ef275fd54f08e211bc7cc8f891ae212ccb068f8c9d57008c00d81d50162047c08e82ab054a3aac75f8f591ed60b3caf1561988e211bcb0c8f89096a3e3ab0cc4ab09823e7ab0bc47108de3e642558fa4aa7b12a434686850ded5106264944093b7254ca9e89daa68308cc9a090f4ac2b227c3305613ac0235e4b068fb0ac231c947d556078a06581c280560f8b0a580aaa7d60f2a9e11bc3348d7121e5583e2378f8aac1b199c879560388e211ccb01560b883a1182b04c57308de11c428085030d1a1a14b0345258a4a3e42b03c0ad0df1581632794eb129d580e085856aac0319ac6c6866521e5553e2378f98aa471a84264954e87031a9ca91437d87020df2affc7050e120c3aafec67f0d121ca2afdc6af1f85574603b924ea74b017c26780929e1f01847874da980ca00dc6d44f0f806e06bc1488094807f018cae8886b007d2efe3b893a48b9310846a445c78a462efa01fc6a5007d132e2658fb31f4e12d47ce45c58b8a3c3c2e48fa28b8b171c2e28f1a8f273ebc3c98f7aabe71a9caf955f9a292039c6c844cb89963ea425c8f9a8997132c2598f9eabef15cc2b748ad8da212dc45655f58dde1bb45fb47cf8c7a1f3aaf9c2d1051646426cac0591b2a4cd2af8c1d501615796035926a807f00fcaf255ef80ca00d40da8094a61b015498655ed8da61beaaf5d2490129487688e86a109924872aa7d5d32a9e1fb2af4cc8119420e9c64455e78066024aaf2c52908f94c962649324abc71b4413b87a721c20d623e7c4230f9d57861689190abbf19942eb55dd8d7a436aaedc42103f50a5613e829505123d32091c0490245576645a8555229d533e20394ceabaf0eaca5d55d582d645d41d29484a29b14448a651998d5a4662118c0410d5608c2a91c2d1051a548aa59c3572965170603a80490b8120f63d38d4b0ff220f2ae8c0332ba1086e01b821aaba7018cae8c2810125573e15788d2ab9b0cfc8354f65868a3be27a7cf4f1eca09ec71b55cb903207daae4c6410aa1571e2108200ab8b18a431285b6ab871074ac8845cab8319042db5199a3321202adfc0e705d156f638a8bc6ab77108c3d855b98bfe1982adbc16b08763c7a3e7c7cf0f65436e31c860321b5) (ReplayFast.packedGroup 6 0x6e011801b08e5008e22f858311e218c431a86331b4a247cb1a892c8037111422f841f0d1a1a1400d845b1346008c88083d90df2092c8ca898688e7160c47882fb000e11cc327894f12c111ce17d898d0f9625844c687cb08e6160c478865f113a435c222800711f217fcadb8a3901e2297c3e38785142d297e47c8dc714bd11ce003847108e615cc2b44a55a1ae2274ad449db887e276a527c3c722a528f62ff80288eb3581c2064307888a1f1a011c45f083e001c346802308820b0488183070eb1008e22f868d00463adc89d4a39800e32e2510c441220d0bf67b98fd105fa3b124f6c0e305c926e60b58ebe8de30f1c6d7469782763dfa22fc58311e227b434b85730de2268c31a86930d0a1c9c4dc88f908be27f640c889f2b71117e6ab95a314aa030c22f49ed9302001c8b687cb1259276e1e39300938b3f6c145947093471f2c4c64997800e006c99146f18de20f6405486970d1a1a1400d844521aa0934a4082ba8de31bc44c6c00722d91bc63e586f092ef043418649658b0a1a5a378c6970b0a291c342868d0df61a4c3938007130e1bc47e087431f7d254e3088502929f1f2c8b649398bfe1972493d41301dd24264d187151471236e2bc8952914b12d42678e6a8b07160cb008697800e454219cc44904290c1e1e79280805b10749014029ac4e166a003c02911e2001c2b988db0bde11c4239802d0c6a0c1c2b594eb01e20ce422286970d8f1f2c88f46978af2295219cc5790671196629185211d590ce64a9944714410c1e00385730c820c1a016c02911e2001c2b9802d0aa2553c19c88fc8aa311cc2378926867300a447880070ae6236c2f784710e82478c4fe80f1121210f46cf8631060f43ccac39450805b00a447880070ae6236c2f7847108e61d042b594eb253203c42bc89da8053236c30680070ae600a40038573284a291a014c68d0d0a11c423786390dee22948794007800e196401688db003611cc2378029060e1b1c19c855101de162c65643398c7a58241ff87b4860f53ac32c8307005a236c2f788f10cc2227445490d710ca1a5c19c899d120624cc31a84152bae43144d49543063a0c944cb8169074203c44c6927b12c90ce6330889f12722064191847308de245c19c841b0c6a44440fa4939946a0c8c4dc4697800e196401689fd2c2a1a5c7e640078cb20c1c01688db000e199c332c6430fa10ce648b899d1aae2882003c023003600a487981e7067203bc00343398672253c3324659805a1c4432c8a4e8ccb199450d47ab8afe5092332c32313451966349868512721ca22a8c6930d0a1c9c2a8863b0cca1a5c7d545518d261a14393847308de43cc2a886971b090c1e4c0802d11b61a4c3468685060e1f343e5872705f619648798d850d2e0ce4b094659925a190431888f10bde26e452a89610c9e28b432c469793721c5452a430791b60c1c2cf86432b0e505222fc47308de5722183c02d1302236c2f783070c72190475888f0860f0c1c9d488f0860f00b4879898111b617bc6fe8581060d0ce6239846f0b12152a183c6930d0a1ca4a0a8eb0805b3aacb018eab2312236c346868508e211bc4e2802d06721bdc37c84ff095209d47c58f9b1c7a04a401c806501260c1c3f58f1d1ecd0ce66bc87aa805b27142278eab0d1a1a14238846f08be25dc28286f9083e0b040168697250235e419c840c92ef107c1608685003602b44bb811902e20b94940834f049525de20f8d791479117e20f82c1089e1a3434286f7265e00b434b8a470f96117c6fe90a9081a1bbc19c8976938b3aac8c488db0d1a1a14a9e89c50dee541499787cb148d2716478953d0bde198423984710ad61a4c34289c52c7605c487995051f521f2c3a586412c21271644e90d701e21a3434286f9138a4ee44b049c5888a193c106843d087627b44e283cd08bd54f623984710ad603c447885ef0cc2227486b94750c9e083421b953c8f5743cc7d88fa90fa21d2c3d58faa9d5716148c4868d0d0a1bdcb0b88db1d56167c3e8919f148d3aae238846f083e1114a82845b0f96291c3768f8f1f3e3aacb1f56178d1a1a142c296138dee581eb038030a223030c888538d883e4e32b04c63d21e5581e3a58d80a313584c46d4ea99f163aa47d5502d815604a2758ceb112593dde09d80c303e128f6b1082712501277e2d887b68b3f11cc237847524b2167c7bb494f8d1a1a14238846f0dee4832280c47108de140249cc6470e4d249e324892691db108422d48dba0e21a3434288db11da1bdc49c90f30c8e291a476c8db0afa23b249ccd8d0f724622476c8db127223b47d349398d1a1a14238846f0ae6581c2b9907108e611bc52386472afe561c87948db8b0623c483888db2c12589246dd61911b6157c476c58311e241c4238846f0be63ec43dc961711da28f4280c5010a05236e838847108e623242b5894f0b0623c494c961908e611c42b5907111b617ccb2248db8e82232446d843d0b0623c4327847108ea179c0b4902c91b7160c478847108ea24e42f985ff13be236c50885e7138a05a475f56198b0623c43a084711f4e3e742af88c90cc23ef444e87b921ae585c7dd96471272277c2e689ed0f965862b23c58311e2198444e90d720e2591c4a7c585129d591e2c188f120e2193c21e820b0b9a59162c28a3c8a031a34342847108de140405786f8ac77)) (q (ReplayFast.packedGroup 6 0x1a5410f82210d320874a778991296e23e408c8f811eb63db47e483091d820cfc17a89bc9217108420e8019005611648e289ff0d0e1a643ba821d1de90866210841d0d0e087c00c802b0d3208744c182b3043211648e2877523f2087477a890aa3f323d44ff86950d0e05043938ef08433087c10e821893231a5447c8699043a3ab47c08f5b233e52dc4c8833f1f91343e391842d2b19240e481960c852b0a5413ec27d1ed609ec7ac4bcd8152558226dc6870032343c26d931b179a1232708c65102da38428edc41929e1471e0f3842f21fd467e16982cf1eb5467647a89ff076a28c28c4c32b2a0545ce3c087be88df111c160830f03ce10ac2068333066a11bc06c80e9005d45963b892d89cd7096c8a94965861e25941844963ac3639aa15ac2b5138a258a075c49b01d5438e0bb83a70ef610ec8714d119a22082a8a8c15d21b544ce1649302a263160493b512d8e820c3a88fc16d0bea3c7a889c5f50cb9444652f87c2a1e743749ee8970a1bf1e043be869aa15317d469150718e821a4c92f446f858211ba7edc2c1225a11be18490fd08de0b927bfc55f22f53df62ad85e49dd71f34a924eb18e224b52677c5bb19de16da755d0d72189390686e80070429384621b8e0fa90a082a704c63d0f86297c3e24e078e761cd434d486b898621aa702c03704f6018c702825685bf0b6416f840c9bbf1b543ad869a9b534a148f54d6d850248026a4c0390986018c8ce4d3785a60342680c0b7009e001a65cc4c7263932b686e83f9239132063b8948925a92efe070939294bf1b6c3da87050fb1291e03492008e5b258438287670e5928e66cb91b126b928d638286dd0d3500ce02f8033011d196e32795590cb5289e28b87350ad91bee35786fa94374a743c345358a6a18ba003c00721bd285e00395809423001c9654a0b800e54d2503c00723f127e600389f893eb001c94949f3800e45924f3c0072a11277e0038e088e7f001c39f42ef800e0bba4eac00729f92736003950a9347001c708499d800e519a4cbc0072755263600394688223001c088410f800e043a4c3c00723b522e600388b89303001c7074971800e3522185c00706152596003946e92c3001c4ea4957800e34da4a9c00728a9252600391309287001ca27493d800e44ca499c00727b524be00393c4925b001c6ef4923800e499a48fc007238d246e00391728fb3001c3ec469b800e1a6a017c007005d245e261947a922701840d7808e89c3013403c84e1094e21dc246490f80aa4aea484d113266d240e4818e3b095a38e2481c4c709763e222e4c0070b9123f664c8715183d23e6357872691e301dc1549250918f1b64154938890d7231c43595e68437018c10d48e7854a57c246dc4b71b511a5e1688df68d27084c2f1856e8d0b0ed486c45a38b22180c2db4203840616e42dd80530d7a14e424645838a2216042a8c5a323091406003844705820cb487792bd03da102ca57802f2aa25342276c40707fa0d72070c00701ae038223ac00701ba489a239cf0b1c6e06a47754123800e048c01780d302cd11c62388a8f076e2a32238c3bd07862f5a237c0070d7651ba0c2c00709da025a001cd0100064692011c5850a15006e00d8e4105023daa00dc29b050638d2003c01b11522194003401b80461a142378957030a160c47886611a4615cc46d855111f9001e342846f000e260447e400788de1a1423983231266006c00384152bae51d4192894329ee24ba237c47108e6160c47881850c6a11bca234471930206142c188f108e60c8c481846f288e279cb1a95a488df03c451c40238046181c23a84710bce05a40c2858311e21a14239846f0a0216e4b16863112c21a3621b8f1e8a0311d423885e7030a008c342847302ba071c3498f7d076e24f20c2c58311e2008c342847308e211d42f781850be6255c50889430bce25841d586432c5a43cc0e38d6c830b17bc0118501030a1a340ab94e2830b160c478864f08e610dc00384710c6a061409d90c7102e206486b889f041a197c07895f6830b17bc2c188f1003658b40c2468d8b0623c42f989228a03160c478864f0bde008c239847108ea28442f38169218a435c42e889d0d261a5c47385010ae6197c3468f832b49239e2f790710b0623c42398a0b0996561234bc02308de372a349c58311e211cc23a84710bce05a4862882510a217943bb8023142211bc34b8dcb0d251a5e2c188f108e611d423885e702d2431486b889d10ba008c508864f086e41c431a84150cbe11542b9850119011a4e239890f10ce244a346c58311e2008c23784751c0e279a342c9970045199643284cb882a575a239c02308e602ac238846f0b0a254a239c01b143641c4011860700361a343428a270dee260400d8a1b0046132c47886ed08e6252483885ef000e11bc23a8917146a348c31a8643113a227c45090d710321f946f88a07089619942168bbf13e6569c09d85bf0ebe4fc2332c0230036267418b8321139a25c405494608997006c2658a1a8b3f4a2c44f44738036001c8bd86652c45117e20883b508a9008e011858311e1008e34689650d0a1bdc329802320e2006c238846f233e48342cf87d08047006c4b28a1b2c0a239c2ff8a4708be246c31a8d510cba008c4fa445f8d261a14885842f28464eb432580e512121ca44ef8fb48047227c40c8697218d) (q (ReplayFast.packedGroup 6 0x107cac687110062088411184450819006613c821904420874010958d05d24344216842b1462030c494819713d210d418c80e700320e844c18bcd2339008613c8219004200ac0cd802680571c4401882210446543c013c31d13d1008610c802705c61c4401882210446008451840278432088410e82e5043210b451840218336103200cc019004200ac01390f712ba18d4525468f885627b213cc21f04421a3a10cc219043e088413c868f889e4f92267c4bd099e3e942ad8fb08d0f00f46d39190833711440cd435daa923b0c17b8eb8833723d447c843107f21b1c3478687043e088410e844f0f9209e468793ad05ca030c1ae872f0742066c05482b70dee161409480f10ea60c7434f4753928a28a450e864f041a20846af435d92da0c744b3419b80560084225819b11ea0fe4363844f04f256343d48221043a0b9406193ad1a1e1ef43dd88f90862087c1d0835d1e123c6417b89c90d3f24144ae89d686bb1b1c1ee833b07c209e468782cd0d1e1a1c10f821d0d3e0adc37b8585115e0d7446c8f731ee238d43a980371155236617b8fd11f9e391436783710d5638121aec35d11b122be10e8f5d0e923d5234fc687043e006410e80ad05621234457929b06b208ac7c7869f1f2922be4168839235e01b49008fd1115e3f0247ac8f90d8e24d447a872f089624fa4aec63721ed24fe8be83dc926b23e40d3868f0d0e087c10e8f751ec623d405482b71c921bdc0318037011e12a46e287eb1fa63c747d2855b235123d634786870df23f1c3a786ed1f6216144ba477584ee0a3c817472f8d1e1a1ca7789912ac11b1e21184450f96363487f469587460cac1a4458d889e10322c5c4450d8d136e24d8da886bb24d40b589c086a71bb41b6435188520f7215ac7911ef508e620a863703e507be2f88d22832f16343018197047216344948223043a23d41a983c30e5e0ad41af835d0b6a04ec1a8841508aa217c40c91f903de030c8a0435186a6105434a8687136a11546a9885f14a220640f780c30b161c9c2a942b58b1a08e43978425136a0ffc11c88f5078616341a989291aa621dc528419784721634343801900561a6415a858d032e1ddc31c859124fa473426d918b0b45065e1a882390b1a24a4343801900561a641a9819705690d4e21b843312ba384450941978742105422a885f103216442f4816906a60f240cb895d1a2218544ff81f30ebe35a21a9c5910bd218e411080210056066c0f4875908a218bc91883532b2d0d461d082390b1a24a420a8019005623d43ba813b02ce0d443c28759142624fc4ae816b0996344442f861529711dd61d086870d32436c3af877506a623d4010802b0f0a1d64509819b09964ebc43087e50f42126c3008a428e5f1a1c00c802b0d320ad63ba816721b508e62c689290c1208e41d082b507960f5c39786390b2205748a885b90ebe262c3bb89ff882a115443089830fca3ab24c5c6390c123c1493e472f8862513449f42b58d0e1a643ba86090c72168c86d81c7275e136c8e642398472163434386990eea1a3c15a86f70c72168c7eb872e856b182434386990eea1c0211cc21f1eb610943478687043a08e437c8323056919b630791cc8b1b16348c3858d1df627fc34386990eea24a400c802b11ea059c0a0866d0c1a37a2336c68f0d0e290c37b86ed1ddd163634386991df61dd44ff892914a218dc3368dbf0b1a23d2336c92914b63bec4ff86870d321dd4336895d238a0fe41db8817103621344098df311ea262c0a0935b037d37ce4ff83b70306284c10a8433065637ca336ca510c6e0edc20a84372b6a23d42c6881910be26a22c6ca510c6e1054343801903e604ec31c860f0cda16f42c6848ca38b1d644ae963d1426112c87f91c52b0e563277dca5b12524714212875912ba10dc32891c723f2205c86b959d1be2082c47a8a1302d23bea8fcca510c6e1054110821d03ea030c17251c7a38a1094110821d01ce0b928e2c323136939ae1e48e6aa30f183ca0b4f5b844608749504f0589b64e9a77dc21f044608741e5942f07f24a82756c6ef0f3d3a968cf8ead05a60b447524d31859e34c277bc64f22e93bd62fd877b0f411d660f487589dd310546c34e118892087c1118197230d361e327863508aa43dc42e88630186435c42d820d0cbe03c42b98124927f10dc219893e9ad304ec86d49bd8bf638424cdc7c91b0d262e47a85fb14b51d6622890fe88b3192cb20436d88aa4f043d1427984f2262c19189c884f30c5c18e899a8433111410c91c70032009c01082210446108c206809701de189c01887110f6e18b4347827926161624241957e84f30864110822308461d6210cc21904f226f44da8d69083a10841b68ee908b223d21b6c279137a35a4210841d1dd21a3c343821f0d3208740ea83d90eea260c2de836d232935a64da82190442088c206821d05a235a2774c0190056073c0b342b5843e087415a49bd937a087410f89c504ea1a3c34386f888b308744ff8459125126f613c898329de1a3c3438991815a1bda13cc21904f2264222cc14108b1264610e89b505a23d8a22cc2d11dd109e610c8221044609e4206821d1ad20b444da427988b2264410e821f04f1264622c95611305086601890ff043223e613a868f0d0e087c10e86f92329086610c88f91305242e77d8f05067e3bda47cc41d1216) (ReplayFast.packedGroup 6 0x14c7b08eaf051a0b3c05a803301f20bc468482a71f0a00f46dd882f26b900ce05a80350ffe20043fb91470fde033c1148141006508b60008ec51de612547d7931909de3abc01d82d31ee608b46b291491c8e3d841c086a71f7508b61698f7326323abc05a84ef0d66147429e8fcb1a6e1fec41a87431fa257b413a82a3045a3d82169d3191d5e13bc35986d1001a3d844bd91491f961474169883d04ea57b4279c7431fa112560008ec500d61acc779883f0da6125427988331ee600344d68f6090671acc41944f3800215cc0944495891e362c25484f709e6391c7dd8035243e06dc7b980910fda1fac8a39197092a124c33985c50102458498b8f851ec20a2c973483f800215cc465483385524bda000cef3000201ec039807f00fa3c6c7238fa31ee600347b08035025a06a402e8013050223fc7dd88331f0a0ab497f94c90da60cec7e88145107e4802419c035115a3ebc01e8dc51a9a3f42000c0011ec220cc7dd84f3229216746c5914c93a357c47c248339b1600047b088db10663e8a46dc05909be22cc43b9312906700047b087f91c8e362c98b8f7305023bcc0db803500c612ec90547f9855e13dc37f40019de600347b980011f5e4c642ae8eaf1f460e047dd86a7023a391a353c2cf00820a340db80651bba023c7ea87ed228e36ec7f28f8487030b3c02092371c8e0a340328e0b054e3e1401e933880033bcc0068f730ae61b6410f80410d661a9c7dd8001095213dc26f8e4702563e8c14681b700ca43c41c08ddd1fa23f2c7ea87050a92246c39240018d4e3eec0008e4705521bae08695a0800315cc0208089051a13340db812b000246b43f68fcb228e5782353c57309e648dc723812b051a014c8d6887b1f963e8c35382d111b512ce0d480f7825a20ca01ec1bb036a3eec2d78ef2801b362c0068fa3007a391c07b8f9711c61bac7e243378e9e3eba12bc55b04371d1c7e840f781ee086c7d740f781ee3b140068fa30e92159c7e8421b81ee3b14006855d1f4503de01e8e4701ee3abc023806905ea00347d1807904ee086c7d7874f1f8a1b5c275825709660d6441687fd01f202cc3a68fcb00321abc9858a35066e00ba259c00d1f4600f472384eb0dae0b447a88fca84af3ebc3a48fd0843700f472380f7023e3aba07bc0690d5a00347d18277059e4d9c05a882d0d0e20e4291920101ed00f60068fa3006e12cc7cb86eb1f8a1b5c10d84c709863eec7d791430aba3c6c7628257007a3aba10dc6eb1f8a12cc7cb86ad006e018c0068fa304ee251475782571d8a15747d7821b1a9237dc7e8851d0a420b349258fca8dd700347d185438e8e1d3c07bc0f71fa112ce031800d1f4609dc2598fc50a8648046cb8fd10ace3b122a1c037107620e48a38de10dd657842548eaf235a3f2a259c00d24463e8a12bc2f5001a3e8c13b86ad04ae57841ac8fcb059a12cc3fc8fc52496150c7e88faf0986086a3fcc06304ee13244e888391bc1150e0068bf31f4512ce28e85431a923eba12bc063105a20d441c87f124024c847e884c301ef156c7d7403d808a0bd413b9367016a03dc416400d84ee01c46ef8d6d001a391c25b84b109763ebc7cb8fbb26323abc6a68fd1240220ec8a385ad262a3f52006cd6d001a3e5c2558de8801b35b42548ddf0da201c413b804d1aca147401e8faf09663eec2d685af1faa3bcc0208255105a20c441c87f90f4e095c762811900e63abc16780d1001a20cc0d380b105620ec47c24df38abe3f426b6cdf31c8e35b46f44df3806e487a6efcfc51be61d3c6ef8fae9be73f1425e84b51c8e37a601e8fae9bbf01c413b8ddf1c8e3c746f0c0370fd6024a6efcf1d10d21d2c7e5897925563e5a6b6cd6d1b531d3c7e24d6d84ee4a247628d6d02323aba6d3c5b51fa935b613b91b31fa2171c7cb84f7258a1b4c98a8d69a6163f5201ec6d104ee047c08e8eaf1d8a0b3c01e87a7107a578c41d851d1f2e451c6b288991f8934fe41a886f2555343e2f585c517e9086e10d8cd7a3622752640c79b1f092f962c9914c9337508c4cd85b11b312f360f385910a8e372a29dc42f2b1d14ce246853b0a66469a531c35725c5002601c800925921fb404a4a5b898e4972528c66b09f2184a527c1eb1266102a525c59b223242a2521c44707f60ccc19a89331fb528c622382c10612099c2168a31126607aca664a31885a111c160840b22b23f6a514c3b7004d262e2c89472835b105442e885f21ae206486281ad03e51d663ac898a943b181c8b24a138c863202342c4110d0927fe0f4936c93db010c24049e98976586a4efc4c12881275e20094ce93ab018c6b642238446377a4e4c43f149d168e31c85a291e313fc47849c1854a57424dac4b52bc9264632395b084630d1411848b9880622e24c6c9df13c5262e0f4946a9307113ca2c4975849e2f924b6c44b13a9259e1d8938492af0ec49164117889a045a4a2c03d1bc124d61488d3e92531abc66b490588764d8a47cc42d2a0123d61eb92e891b3112c4c646998d32255a457c483230922ae2c088771fda07b40f584a501c200bc24591929043458c89990de8ea714442c0856c8e5f437c3e146c786462be234fc423088a0882171c5910c0a51ca13cc16928e508863e59111129d08660f3887683372a3c0cbc323151100ae3e89176804f298c32e40218f92382200cc2190032)))) (q (q (ReplayFast.packedGroup 6 0x362c9688f6100de3abc0db8ec5024e13f437d8fcb05aa086c7cb85290086352c3fd883523ea08c47ea41b78db2457c7e887491f5e13f437d81b680df047c08c8ec5008e3ebc0dd806f1f4613ac37f406f9e36019c10d8f971b164b447b086ad0db24e241b4807700123bcc24784ab038a3eec27f88e700de02c20e2c5c5116101be6c592d11ec2002477986d91f0a076c03784ff23ea3f520ddc04704363e5c6c592d11ec21b649c4807700123bcc8b08f8526be3e8c255828b259901be10d8f9709560a2c27440098db2087c00485c300de391c4788077271201247f48fbb134a111c2e281c51b56248c86e406f80de3ebc10d8f970072130c0dd8f1b00c208b47b0930f26623e147ea81af0d5202443f6911d08fa14842918fcb1a823aba116c28d00de3ebc0dd8f1b00c2086c7cb84c300721b6404987ed223a245c94f8fca837701bc7d786d9043e086c7cb8d8b025e458404092951f0a243c17882971ec208b47d191f11f7606ec1698ec51a020e4475742d384363e5c261803900be21ac04a8eaf0fd6013c3fe924d005d08b66c58081121e3d848b08f85052e086c7cb806f1f5e130c01c8065012607e696487ec80df002436c821b1f2e01bc72381f909f213947dd8fa30b8a01948b08f85052e296c27a8fd483f307e497d8fba83f301bc723821b1f2e00242e188b51f4612c436c86fb1f96087c6c585c522c202047c2890f09ce0a5c0dd8f611d8a356c116406f8012170c47884fd1fd23eec2e085c4801300249878f6100de07e472384fd138107e610d8f97008a458478d8061016e21c43f992fb1f76131c0d8828d012902de10d8f9725f63f947dd8dad1fa901be10d8f9700124c3c7b0806f134a342403b8fa31c8e12c4146838280df086c7cb8009261e3d84356804522c23c6c05b8e47138212a42758fa300de4acc24940b79f5e086c7cb8009261e3d84356804522c23c6c36c8d8b00c2130c1698ec5236a0bfc1be828d128a024c6fb8eaf0fda0b3405b804f03f219e2169c0f11a79002616986eb02521bac762800905a6391c273c6d91f0a086c7cb8d8b052e139c7d18085121e15547b084f1098e49647dd44f18df63f2c02f821b0d2e3e5a273c6d90df63f2c10d8f97096200e499087ed0fd6451c8cb961f241e3d849a68fd080130b4c7238f85043e086c7cb8d8b095213c47d184e709ca02149228fbb1f5e243c1b4829703763d8427985c71d5e32e468087eb1e36202c030800902f113ce10d8f970d5a391c0dd8ec500be4d12278cf8505a6391c14b84a90707391c032821b1f2e00e4924809285a7087c03b8049134a0bc416985c1025e12a4275802f01fe3e8c0598ec500d60e0a169c077134a0bc436c9389088e362c9688f6100923e1410f821b1f2e3c6c9708399066600bc05982d3095213f42758faf1f4601bc1c18ec5016e3abc14585c6870748f424942d38092087c03b86d927120ccc01789a51b164b447b088f11f76086c7cb80b101fe290c1698fa3297e3fa2169c48f095a17ac5fa8c93044e30da10dc2d31c8e086c7e28383246e3dca1c1c3830002086c7e285af1f760b4c72384f709e217042e285eb1e3600347b0930f1f0a09fc4ba44f184363f141698e4709df0abc24ac00d1ec10e0e1698e471b16238c10d8fc485a7000410d8fc50b5e0b4c7b0930f1f763e142da83818f323f52169c00100ae086c7e282d31f4621ec19b42d3851a00042d78fbb09760194247803705a63c6c2e281b12bd50b4e0068f730002086c7e285af1f7645847c282d31b4d0cde0068f7285a71aac01b8dd5067e0a4499e42cf9e363404762422d9a023aba10dc0010b6a3f5410d82298f2a3eea10dc5af0001033e33f848c807b09d414c89d080073eec6408465000500d68bf8f7280071e547ea400180063b1400080339f8a1d3c7d787471be5000e0008fc50066000c72384f1066d000e01984a900063d840068f7300023f141478ef30082017c9908dd1006a1fb47578fcb228e1ae42a4889904aa0b347ea872d043500d6000874b1f8900ce0018f6100023f140198e4700be1d2c7e591ad1d5e37443a78747097a3ebc7e8855b1f4500ce026803500663aba01ac28f0d4602d416786870e9614749438fca806746b43a58fca800700047e28ef30d82000c01d80351d5e391c01e8f731b2e210443c80331f4626d47d784f10a7d00f636080591b160a8403b88d325723f2c36f84f280071b0402c80f11b16000c723803d054201dc6ca92b91f461b7c7e880cf0952349c75788d3036f1d0c7e540cf85424524afc93f4807b000c72386c100023f147b98d97107621043fb887900663e8c4da8faf09e225e48a4853f1f96147475780b51a6d00ce0008fc50d82362c27086dd0435000e360805900023f147798d8b053600cc0da81a9036e3e1478d8fbb00063dcc6cb88410fe24e94ae98faf095214ca001c383053e446c040826b244a3e8c17886c3097a000a019c29b1b1628e47b98033007a3e8c99a84dd053e32047dd403d806612a414d935d0fd6465c02f926a80670a6c9ae87eb232e28e47b98d8b229200cc7d1874b136a3f2c29e8fae806721dc45a40019de6362c0008ec5045a3e8c4718e47006a00cc7b9800d05023d8402c88db01063c6c0d4812d1bb61f547c287ed055a201493794c88067362c4718e47006a017c042887b11b6) (ReplayFast.packedGroup 6 0x86c00180330bde142c2ad8506801b00e4a914003806600247e2803d1ee600347b0805f1f5e13ec001403d806600247e28d8b0e8e1d2c3a78fd11f963ebc7ec870509f63eec3ca8fd50d6e25843d487570e4a150429a4035807a00d4723403d80120a6c7e2403580123f1403980351f9600fc7b98077007a3f4413a80091f8a362c46986bb00964d84757824b2572252c16c82990dca3e147d193e906fa349c83b83031d8900fe00482831f8900f613a80091f8a362c14d8283051e0a647238f731ec23e14025894b04e100d613a80091f8a086c7cb829b05060a3c14c8e471ee63d847c280351d5e21b43a18ec522be3f4201ac4651faa362c16e82711fa200247e28033006a3ebc27d8228806b00243a28fc4806700cc723821b1f2e00247e2921d10ea1fb410d8f970066391c01c80091f8a0a6c3a393211fa23b142b38fa306f60194362874f1f76125c9928faf0b86069c309866b1fb100ce10d8f9700123f14350846700663dcc03b803f1f461b1401e806f006a25cc9288ef30086024c43a874f0e8e3ebc7e8811f0dbe457c7ec8eaf244a09bc762866b00d602d424b85c30c2650dc0ea81cb08fe2bfc970887129aa2f62049c21b1f2e01bc0198f7300ee00d49288ef3008600246868fc4806b01bc0198f7300123f141508f61054a3e143cb8fd5006a16c4779406f80123f140198f731f7601bc1528c8080df3eec037803d00123f1401f8d0f25a6320201ec0091f8a00f4039c28f1ec100f60198f7300ee00247e2821b00960a6401e8f8508ca27042de406f80123f1410d8f97008e012c7578d311ec100ce0048fc5050600fc7d1803325123b12019c0090065017e0048da8807f00242a18fc4806b00247e2821b1f2e34fc149400980123dcc24a803f00de00d4723821b1f2e1ad402592dd1f46017c7dd84ff012a3bcc04981d508ca02c437e8fd500e61b4c7918ec51e0e3f42049c0351c8e017c7dd92e51e3613fc01f806f0012024c7b94095806a391c02f8fbb25ca3c6c27f803f00de00247b9930f01273e141cd836b04fe2f8a02fc0931de64c3c02f4093806a391c03780931f5e13f437f4093806a391c03792dd1f4600fc0048f7304363e5c8bf8875223a11ec29085231f96573c757405f9f0a01bc9988380807f01bc10d8f97095200fc7dd84ad1f461b5c02f934b1ec101be01a8e47001213bc7b9403f8952017c7b086b5007e4b6c7d1403f80123dcc01f8f8500be3d84254821b1f2e12ac7d7827f001200d4723811d0d6a57b417e8f731f0a4b9478d836b07360c345e4403f80123dcc24a80351c8e0ac410d8f970d6a4be47d184ab25f63eba01ac0091ee6086c7cb80351f0a00fc25884c71f463eec0068f610d6a400a01fc0091ee60a0401a8f8504363e5c0048f73007e025477980b31ec20ab4037806312121a9404940b380c61ab413d8908812b00d47c280091ee64c3c24a4093a54e3f2a037c0091ee60a047e8803f006a3e140048f7300c6017c7b0930f1de6335c934403f80123dcc24a806f1e3600d47c280091ee6018c10d8f9700724c3c1568ef303520a0404a87ed0fd6447441c8f2313aa3f547e894b3254e3abc01f8fca80df00d47c280091ee601bc02f8f610d6a0ab44ea919b1fa101be7dd91f11f4600248fe8f72806b00247b9806304363e5c01c8285012600d442087f110f2375c04a8fbb035e3c6c8f8806e8127086c7cb803900123dcc25884c709863e8c7dd8faf23e2157478d8ddb1d8900d60048f7304363e5c01c80b71d8a00d46ed8f1a806b00247b98063050a086c7cb8039016e00d47d180930fd61ff4762805f1ec247c40418fbb01663bcc4848673113502ce10e80091ee60154097802f01660bd407c40b7806a3e8c0048f730ace27547e8403580123dcc142806304363e5c01c91a3001200d2037d17f1f45017e19b800984363e5c36c800904ea0aa415182a71c8e3d847c2803900be12a425884c709863e8c7dd8faf23e2157478d8ec5035e4d743f69147260a35a202fc05f1de6086c7cb800905463d8435682a91c8e00e41538f8504ea087c0378fa300ca251475781b70fda44748a38db72be60d6428e8fcb059a02da0dbc21b1f2e00e49908f0f059d02de92590f11fa101be10d8f9700120a8c7b081f900be3bcc10d8f9700120aa47238039054e3e141518f6104ea087c9908f0f1d8a3c6c2ae8d011f5e171c757405f84363e5c00482a91c8e00e41538f8505463d8413a81b500be20d43f8935d1d8a01bc7d1855d1f5e130c49a406f896257ba02fc2911a7500260db806f1c8e086c7cb80091de6010c0e28ec500be02dc43887f326ba024414684b1098e3d847d186771f7502de0e281bb00de391c0048ef30db2086c7cb822d1f961bec05b84a91f0a24d47b08d41024108b60378e47038a3b1402f81bb036e002477986d904363e5c6c586a5266e3eec27c91f51faa27b47918ddd0a5212c47b08eaf1f46014404292ba838b06ec0db806f1c8e086c7cb80091de6010c2ae8fa30962019404887ed223a3c8c7ea86b11c0106ee7d7806f03763e1472380091de6086c7cb84c3126a3d8435a8e00837701bc72391611e36018410d8f97098606dc0048ef3008602443f6911d1e463f540dd8eaf29664aac7b041bb84364a347cb41b780de391c0048ef3036a06a47c291611e3501be0048ef30db2)) (q (ReplayFast.packedGroup 6 0x25422a0cda102d2280449d89ef0a8248d219cc169128e0ce45024541885e508c2a082288cf710441da85f988da11ac01383ef07e23f8a16ec421239605b4326846708d6445c16e89510c8a18cc88a80c30bf219ea16ec16905ba498a33dc65d1a3614b216ec2dd0a8301fc23384691f1216bc7ce44f185fa1504278867b08d211b432685d1111a228432e86330d0e13d44a89117128d1a1e4af8443146519ee17e846908da19342e8888d11421974319854109e2224440a867b12be02cc529467b878606fc09d867b09ea254233dc42f25591506278852b8a82036448a44f188d211b432685d11122205441581e50a56082c1f885250c6218cc2788915123a088449544f1841610c4278928f027606fc1d088ec85fb008449282fd12b214ac5158421088a00849db8a6085fb008422882fd085e298233cc1cb03f9110e210844305f919be17d895e8bf300842bc89588b8b05a490345438042256427ad2072216508c1c188c889e313d45194021804219bc27888e10c1e1712278c0210cde13c4a75894689e3150c010866f144a19443348a190bf213c4448882b1a2610f44e58a330ceb1f24893466f8f9a18e4338866f22de547c2ab846708d23e246ba91a68a87180c2a180210b8b36645194549910e207c6ab45438f9a4e022a0c2fb11f5149623684690a4914f623384690a91008629e80210a8253ac4a845418a7a0084529853d0b8a366229ec53d0bde505a29ed4170a7a1504376866908a219d42a14677a77a1bda33ac8c90ace55a22a1c46708d23e747c48f9f277a225a29ec60f0c0614f43e489e30646150a339c7c922f915063348021146e505c334860f11ca150418e894d042e274a32cc42909e518fe288914f0b2207b40f585b9031212949d745b9843600bc24585b88b93122c017408f8cf6003c00580050cea051440287df0fda22dc047876507821e922e2c5ef0042183c30185c511d1171e4e189dd28f226fa2e2c52b149117060bb8df122d217422bfc435086e24da2a1c9ab11aa14ac498453d91ee2974295895e89ab20340bc402189aa008419193bf136d13564cd8020866f1d7c29d4021804247b426a853d0a820cdc2b994248a8317bc334852b0c0628ea29ec02123da135406c85ef0aee0cdc29587c90c6e10dc8ed860322fa27da295c65109e245a4ace44d58cd2008406c841523da29142bb83370c06496c52e4337804247b419b865108d2135447b88eb0c7a150c3e48587211217642eb85610f7d13563048a5d099f1f24a074337a3da0cdc30788f6866f1f2406c80210c6e47b42f781e50cd2119c236846908d6363c3ee889310fa2214191852b063a1d2c269853c81b30c74191890727be2402010c021099e13544644021899e008449580d9136e085c18a89ea81b318fc21590cd01b243240748451066d133e4af802111f610bc2a084ce89ab1f247bf942480430084334857729d62532010c02108a2113c267c31d126d00862bf85ef0c6e19a4233846908d617043e480210b8a1f1421684290b8e2204443852d019a268426a84cf09a5171e20a8865103e355c4ca94fb132517162bf81bb0b8a0c8c49845c588961f243e287c30db611a4a12821522863e922e0cd0b12bd15fea758d9912bd15266b98d772446360a2a1c40507fe00822a0c44f004114fe4ec93df134d14f64e993df134114d6243943a8a670f9c4b34525892e222c2e84523890640140db871d1c1a0e02290c6512b3a17ec412888d09e1141e3c291ea8a030dec2dd86bd287513ee05581dc89eb287ca13891489e7112c01044f188da11a40b685d089c31b8427044ef86e23812274c2d7069d139e96a8771237d1396196951889c736fc9cf9188892f11ac23687dc892b0eac1d883a7157102de03f88b28127024c05b449385260852110c4450846191c110447f8afe478a100c02f02ce0364100431388020c4a23ec109061911ee2bf927084a71c14a54406b85ea01a41294019803201aa23ac019146111be00c8a4e84430064110440d80321a7a1c8c0190e5d0e3e00c8820871300644554383803234021c0c01914690df600c8e0686f7006486f436b8032297a19bc0191c81008600c8020860700645df42ff803211ba17ec01921e50bc600c850085df006423a41238032048a070c01901c1001e00c800685bb00642e442d58032285a169c01914150b3e00c89f8855700644fa42a5803227ca150c01913cd0a6600c898c8527006439f429180320bba147c01912d90a2e00c89cc850b00644d142718032267212ec019132d095e00c88d882230064088410f8032043a118c019130108b600c92f2845300644b8421f8032345a10ec01912a5086e00c894883f300644a141cb803224f20e2c019126506ee00c892e836f006448d412f80321f6207bc0190d3500be00c802e80db01b49084041808203da08ac0f1041d03e620287c4816f196475340b381ca19240858cac812b1604072935681273aa432c852480ef109494e40738fa23f32037cd911b4501ae4a4913880bf2fbc5ae8ebf17c1012e12e8114807f191c3db403d871e0e242064035825a019c3e9400980ce02d43ed400380123f1410d8f97000613047d784af04ae3e8a019c2ab0161000e0048fc5007a3eec019874f1f5e138c7d186c504363e5c0018e47007200d48d2403d80123f143a38fd10012) (q (ReplayFast.packedGroup 6 0x3ec05f8a570bf61a6a05fc0210176249432281e701f617bc2c8862f017e055c8f48dcb0d7a055428391dd0bca146c10183f90ac21f1a28dc0210176249405f91e91b961af40aa850723ba164407d85ef23d5141e01080bb124a432c05fc0bb0042164407d85ef11de180451f8507004202ec4928645017e103453040bf8176008449280bf2846298205fc021017623bc05f8959141e0ec40b580fb0c0228fc49281e70c8a164431785ef08ce11a40b183dd0a36072c2508f788a37007428d913922ba3cb4242837a817f02ec01080fb11de180451f892503ce19142c8862f240e14d400a80bf0bc5055601080bb124a03ec2f7815489b7087410840d98afa401205dc0bb01b224542fc80bb01f617bc2fe85f309b624644908107020202ac2c2849b0b22086c97e850923d6078424286d52c65136e2fc80bb01f617bc2fe85f31232248405585850936136c3be92fd0ade12141be40d9817603622fcc0bb01f617fc46644e18f720daa0b0c4830b1257142a640bb81f6058405d90cb0be6297205dc1610bde17e46e5848709c206240bf802f0b2219140f3862f017650da2fcc1610bfa372c8f486bd02ae291422c85f91d2d13866e5815723d21af40f391fb275e13840ec45358c8a065410e81cb0a6905862ff8da10c8a079c2f788f711ba508c88585fd0be623944758591081a058431788e1119e02ec33d84110c9e10dc0e58d1109421a7e0b493ae82ab05540a4940505de062404d81d882c316440a781610bc6376410e9409005d178e2c8864503ce084c65692610439150e3af8eb48227079c8a794450a32072a087c6071f7903ee08980fb0042043c5308a570bc6150a34dd0cb11dd178e010864b081a28ac21b85250a7e27ec208845510c2204c2f1843708aa21843f280210b221a1c3af87a10f4a1ddc3768a3f0c0a47aa343c4590c96522429d45e383ce008409d815711de06fc2c8816902d618bc507852b8f0a14ac3b1453f82c6284c22c452580420e841d583b70786283c4fd947911dd043e08985e3021e18c43198525081a1a1c50f831d064614fa343c5e30432044a33dc3b7078623722fccbcd02ae11622e3c5670bd9149631981e710ee294a087c5e3022614942e38021021e257c16e87d11b1d043e2e3802108d2481c3e8810e8b8f114c2bf82dd0d0d15fe23384691afe35cc6bb84dd0a7a1bb452245258226192c20685e30226149432581e708da11ac27a894703ca193c7f183f11e3e05a486588e12b6e28143c287630b2218bc295c5610bd914962f181130a56149417e864f09ea0c74191893727be24c2292c3a107560f041e185c711a2237c3c2844b0a4a39ac98088cf0afe55da2e3d429022514ae2f180fb0b8e0bf432781130bf2104433d852b2bae11544a08697a9d215fa295c1e710c6216c33085790a5519ee27a81128bf313d449d45c787420eac1e083b7078627bc4b488dd0f0a062ca18831d0b8d178e07d811314ba178c512864b09ea255432784370bf20bf43198a4901ca109c4fb841129ba218c42d86610ae615ec4578a3a8bf30edc1e189f721ce23aa2f1c1130b93192c206452b90ee2542292c4510f0a4d921f9c6e90f450fbe3e887c286730c8c4d742dd88da11ac0f2864f1fc5060e43b838903da07ac6b881070b91044e06c89150b1624aa087ccf70bba178c84940fb804211b423482dd01f624943268113122a149447d9207030605a448885d1021e22441f783f310aa1dec1bb83a10671149607d8113122a079416e810f02ee24441e783399b5e24aa087c0fb022624540878021124a193416e852512561f2c6d78e03039a359a089c0fb00422494326833907d22444087844b086e11b42348f1f0cba0bf40b4889d07422224a96877702250ce607d88fb01f6043c010892508a21934236846905fa19741d0889d111254b42e8877702d20dbc4888113a602044a087c02101f62494326846d08d217e448a810f02d21744448882b218a14aa087c0fb004224942368469067254b44488865021e481c47d410f81f617e40878914867303ec2fc891512560b743bd891125ea24341db8339030623ea19cc02101f624942fc891505ba18cc48e892b067218c43268467086e26a442e886321ae216c106866101e215cc2bd891901561844241851127d6142c81b856d0e3a0f448cd45f981f624ac2a0c6310819044e1db890c821f03ec01089250c66247449583390c9a0b741f4843712224bd4a6e890c81f7150416e80212826055c68c90cb226e07fca1b83fb07f20374069810f01f6294c3198a6081f70084530895f0c9a170c51983e9142a044c0c381d7023203ea0c3c17d030e0bba07dc9b71402047c05492b101f6089c4c2411387420bf2087c113021e0a4410845c1821e084a2a0d43f05b90fa623684690b810b7616e88cd004223bc1f488f70c66509c47444f18b5a41821f4c02111de11a423683e90eee13c21f4c02111de11a423683e909e354b444688a10c9a19721f4c02111de193447b83e90ef6237c3e588e1004223bc17e83a1076e237419691d287d30084477864d08da11a49f688cf0f86112c2e088de8207040ca2542dd89e205b416e88fb02de2444224935a86731044209890d25d6240217ec46d08d619742fc889d07d60fa442c42dd89e205bc0b682fd0c9a0b7419c85410b8a257c33d8633284e) (ReplayFast.packedGroup 6 0x449a007c91f280d002e122937d00dd00165168d5e800353ac000820301f200142f98954800b03e4000808f128e080c05d80050bfe132c46794d312810016000808f128e02ec101885f1032431c42e884d01f217bc31a81e3001e002c002846d08d211ac2ff85fd0b22233c4a694d323d6126c4a08777275e10cc1d5816906ee219c2c280ab07ea051442c88050caa1fb40488e7881f3000413c80f912a909e605d8001011e251c20a82030c6a078c236846908d619346918fe305fa227445483f10742222443285d12a5a05a43bb836f1282112c98094dd127503e6000820304f203e42bc895084f3000405d808f128e1054101866111522194265894129a6233c1e1869708a9097633288a8811f162c04740f988ce060a047c0010cdd00863c289da8003000405d82030c6a00842bf82dc804317bc00082030c9e023c1f883eb01f229742c885fd148a008413c820a80430004101864f017618d441190d7103222740fa81f30cbe030c09d85732982008207cc5f30405023e10185f3000202ec0f182030c6a193c0478a5d0b22125c44f85ef0bfa29148958020811f02ec0f182030c9e18d4235846d0c42207c000813b2b4e28040ae85ff11ed00866af8a52800302ec1018635011e0b746bf8021011e02ec101863505ba0fac327865d113e20640f9813b08ce11a429e8d731aee16b42ec8d890f120002047c0210b22190c2f7808f04f6517412e87b30ece0a243df917301f10a261b583810bc909ee2c886430f5e1ed43b6825d87f20ffc1c8870b0f89023e13d84370042023c2f782030c9e02ec31a81e308da11ac2ff825d1046435c3ee885d08aa1e6c29e425d8406193c05d86350512197c2b98021086e164432190c5041a05a4078915d0f721df43c2833904ba537219cc5910c8602ec10186350672132c12ec85f103207cc09d85bb0eda097219cc64313de287446f4289886e00842e180bb040618d4007800b000a227444f88a921ae206443290c503e65374aeb84d5028909ee01085ef0c86080c23385ff0bfa103450c88e104f615e40c18a1e84f70084321840d29a6281410180bb0c6a3afc0b4898a811f080c05d8415083217fc3e5864311c228744f840218176080c31a808f04f60b74010846708d235fc6b995991aed09ee10185ff0be623aa047c2030c9e02ec31a858b011e289420a843704f60bf42fe8a3b0156361a13dc3ab076e283497a89f6811f162c0d382030c9e02ec31a846d08d217cc1f495a905ba227444f88a111520fc41f5888910321f94432952d03e609ec502845529ba1e341e0879113de25ac04787710152340a13dc58b040617cc05d863505ba0fc41f595a91152219444f881903e604ec234846d113a2224a968f1f02d207d46cf88a310fe4bd419c94dd25ea1ddc101846708d20e1c1e8896f09e209ec50c86f30af6134a13dc46708d218440558db31bca374c67c827b0512137c95b8d9c89e311a427886111bca497c68444f188d222d46bb43878eee080c1cd84f1143215ec1c344f18c2213ea1c3c46708d2286445a84d30f22370219cc0c30eee05a407883eb07e2069c007800508d227c40a28455100a0e841e087910fda0e6c4b489130152098467d8cf522aa0492101c0210a3600845308643070e1d7c2838a2b09e2080c52b80bb086e0ce42928a0e8673112c0108a610c860e1c3af8507145610dc05d84f1067229346a989af085a1edc150871f0f8e3d4c1be4339870e1d7c0108a610c86141c51590fb0671141e21187cb0f6513c601083b707560f0c29a89fa870f0084530858b1456141c27889fb070e14841d583c30a6b283c97a88ee870f00845308429086e10d4219895913ca283c6fa925f1a660b1c1968387294e0a4a290c02114c2141c27889fb0b1628ac05d84150406295c29a8a0f25ea23bc29085fb08aa256443088130fca042c3d282130dde05a44bf81bf079204ec27245358042080c52b80bb0a36149620a81770ca23442278c02114c2162c51585250e8213c2292c02114c2162c51583b70a0e02ec20a86430406295c233846d08d2149429a857d08961f1c3bb85c712b210dc86c865108aa23bc42e886111121f942e7879f0bee1bbc51f897f090a0f4481c45c7804229842c594ff0a6914960108a610b1628ac1db820314ae1494225877f0f8d15f60108a2b076e0cec53080bb0a6a112c12b828f0516171c38c87170afa26bc52689590c6e033421b90f68b8f1edc1fe91fe8afb008453087ad0e12042c5d84535804228ac1db820314ae1496507877b06564f3428dd4eb12b1141e0108a610b1628ac3b6877113f61d9c1be83b70406295c28389e524be50ac3bb87a90e720a3c507832b279a085c4ac4507804229842c5831d145513c618e89e4845b165c91042038042298411687cb1456080c18e925f13c908b601082030f8610141fc87bf14c2119c23485910c861ecc3da862f0eda1d9c1c084f1246503e63e280f907f208b431787070f69080e0108785141e29842c58a2b0866149432185910f0202ec10184e10f720ffc216870b135e06dc1bd8d530f5e1c74526420380421e145078a610b1628ac21985250c8616443c080bb08ce060c5268d53135e10b40aa81b706f61c7c3db41558a2e1c6486140bf8c0e02fa07dcecd0b22171c10940bf8c8218fa05dc0bb0042298401080bb124a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4e18b8a9c83871614967415f862e2db20a6d4eb029a18543198acf173a26c4651414d838610f4327865f113a435c1058169113e20642a280f1085a05340af91750bfe0b4c0f3864b0d46138424a83dd119241243f784c920810b4e39d8735166636fc4588c7e82bf03c4561873502be1ee4397838c82bf1cc40b4800311920dc4455414d838610f4327865f113a435c105854501e21892007c4590c961a840af814d094a003c16946258e7218940aa838c8e7305a4832912506b918963c0877d0e71070e53e8b910bfe0ec4adc889f1142206440987e50c4a22dc1ee88af01c60cdc22c813b037e070c0b4808911920494823935106e24022464c55b240922de39d8735116309c4397822d0e711cbe3dc946506f5189644f881914fa18949d688ae866f1ddc3c0877d0f4213c419b462591421f944098a7d17220ec42ff88b10c4a038c3e38459080604ec0af814d27b206fc0178169020e129439748b191421f9444f881915da2e4453e842d0bfe0ec431287bf0f8e100420188b1046643d486880c30f524dec0f848b194fa2e441d8826b07c24a8c5ae46258eee1e043be87a30f4213c4376875f1736564c2c28625276122be5768dbf171122b618d8b5c915704a47d692831ecd226621a888691273b9417a902a9123355c6df8c1691174b5c59948878bfe0f0ca98488186462c1a43ecb1b0bc62c6243dc41529751ec6214876f0f6121e611d836490eb06fc0de83a1076212541e2808927ae2f823edc49b0b0a1f6a436d4a50df11fb60f3951a852f449443685e684ff09fc80782811cd109fe14b827e8fd303c40b487e88bd718142f542839f520a0c7b346df84d634243b186df252a1fb2436d1252af121ae8a48d4f05cd219e20f941a90c31564410485987be09ac14348578afa548242ac91f05c91ade35b836489673c0c7a290b509663a52421c6d10931210616292408a131814284465ba40a17940b485ef0cb5071e0e481c700b615f241fd17704d520f619f8f6482a7107c881815285ff588413382fe906738bc1408f08869f0d3c172482f8f0a2722410c643229d207e5ab8ef71791136e2c8962a843b08440c784db0a32087240ac6af298520362038139123d202e19884f0900b142428186b3233520063028fa68fff126c3f747fd8e8e3eb23fdc02916091fce2ec855b060d1f7e3ef87f324091fde27690f48fe72ee415c86d50dc116d694385b50f6d17e63b187850bf20df229ac2330a691f7e89287de8fdf15bc94287ed8f7217b23f0c49b24511f7e37086d705711f6e2b7856b0f7248ca370c2b90dc20aca3ecc4c71b711f5e4539125172d1f567d982831ed11f4e35b87968347068c7108e37037238fa3dac67f10851ece5bf8ebf18b11ebe22082c1083e443c3c495ff0e491e7e3cd90a50e8e42aa3cdc7430e96429a3cbd37705d11e56119922b21e91e463198adc84d74494a0893c704d650749ac42538f120bac129872484ff09fc732478985d61aec17247658c6631da3aec32b0282544a3abc42d0c8609ec3d98719036e1cec8b946e58dca3f1a1b7c79d06de1e923a2c64314391cfe38c871f130e0dec8b1473989e24b5206dc8f501b51cbe2f690650c46165c138873b09e2564a396c15d29391c861bd87be810716442f2808322b91c6e3298d2a8e1719bc8a547078c8e0b52382c5fd16911bf6142838e8df70e443fa46eb8c6a2d02372c4af1f491b8635a86f68dbb0f7424a8f868d8b3ee42de46c38c86145c28c81b7043616ea360c42d0c861d8c39a873b0d5706dc3db8f5309e1055621686430b221df43c087b909e2055435546ad86fa0552355c1b70f6d13262b085d6897b12f426484af2c7d13267cf84c91c7512f67c48f8f097a38e2353c1eb290d18fe2888569133e0df206dc63f01b600ba2c6c2c10b191a9621b95ae81db03b48ec4687836e1a1a2a2c64f0a8903b60f3864901da14442a844ef8d9e1ab4277452b833214aa351c64b085609c439d853b09e2138411646a1a0ca15c43be87810a2e13c416a4697930e0c2a1c6d177071a125634a84950d2d1a6e0cc8191005d0e368bb838c8d2f0f0c1db8ab6873f457c1cf4695892a2b0c1de8c7e8cfb53cc0df467b9b964f2c8f4439f865a0e7a337c7210e3603da31fc63f005d195674589df22e2415a10ec195043a247c060463f923e3f9a30ec5970eb917e62cb91ea8bc71044a7d45cf91522194ad7457d831215f22e3d3c7283a0c1a2bfd3bd253d15f60bf802e8a7b0b9417486af26e914d627693b306c5148611990f505d21ea4915449d893a56ca28dc13b0d29141e1a287a489f73584278c71f0e3203da26fca851e151356216849787920cb46de92c30ede1da4147446d8f9a118a233c4670b79054e160815288d7441c1c5c38b0eb65262234c41903e9119e9b994b487df1ddc1f741538e82260c51040e982a603a4aed43f9827200ba01ac3151625000600080348013000400443f5800219f21f8c00129a90046000801087d300043f0439180021f4a1c3c0010fad0e0621b843517050dde2ce914c868f1bb43d1409381263aa219cc66b1f190bf66f1940b2355068695e90ef03410bb631a8b5085bb0ea489e428984b60f34a4a80f11a7109e62ff95b6840710fc1e688ec83c7545c8ba40f98c3a186c42b82ed068d02ee1e18026811f08fc1af406f8f9a) (ReplayFast.packedGroup 6 0xbd46cf4253888a2352046c75906ae1ee400686ff0b2218cc007855f0ab6232436f808d11ae06640c888dd0cb60fcc5b2841f038a094c48f9565024102360b485e50dfe18cc8f791f7011a196c00d8b64811b19844508813113a435c3198ab50f66207c0468287074207021abc759001e00343b185c70dfe111431983570faa0f7c4e2885908b6107c95847d58b4e2a345ac95b717a9169e3fd8a9486af1f5400686ff0c66003c3b185c70b220d5c46c835d11be046c08e81070aba156404b862f0b4e12f45af8a912b6e2f8a3eac759001e00343b185c70dfe198444e90d7156a237440f8357883a1644222845b0506006c3ea9195023a1fcc8a4835706aa4f442df400d801e0bec00645dd83da55cc04b400d801e16443ac8633001a1f7c46e88a70f7217740078759001a1f7c46e88a70e62159c47583cd1d7a0bd445548eb8eb2003c00687df11ba3e9c453873b0bb6159c3dc8731088a3af422d82f507f60e6445548e391c618cc21e8d9f0cc2228c3f395b7062e239445b88ee91c70c5c55248a7888a1d8ca2288a711b33eb417b8f668fbf491c00747d38466071499587d30f29003600785910eb218cc46c87f311c6491c00687b90bbb196c2b8ca870a5b2e3c0148af687e70c5c5b48ae7005229d2006c00f0eb2491c471859111b21fcc33088a10fca11143b187c70eee17743ef83a107e614b408d811d0ab22ee4205862f0b4e1e8c3a38f931ede0034722452d87421f1c3bb866111421f9444f88830c664f442b8835d0a1a473c4538121003e004c06181670a5a11dc93285be87e71f1c3bb88eb023604740838559012e18bc2d38317154a198445087e511de0fcc25e48ef983228f458747df888a1d8c3ef9105088a23aa3efc11d0fbd23ae3e3835d239e229cacf812091d31c5455248e78e2a2dda472c7151851238e22290d511b9238658d8d57180d236646c924711ba237c3dc8f7c91bf3da417b8fb691bb2ad459388db8052315246cc2972af6156c3b148d7888a1e143b188d5905e0f1c980873b252921ee3b187c7213e21ec17b8bb92045234628c9326919f2ba40148b78919b17fc2fe8aac8483071427882eb05d20b1448f824101ed196e21e865a91971c4445bc6ed05f21d42458c5ff14ed21ee84f82f91dc120fe81382f51dc51d662c5800e89af1f2c2788daf2a8e56ea09ad5551f79003e00781350eb2135a403c57b17491d6618e876489af003c329802b09ae53ac3ac85ff0b3f32dcadb8bae835706ac2cf47ff8af62d0a36fc6df107d16d602b85b48a4b10ec29241618c820582273c42909cd06b631a81ac89af147426b479b8e9a1e6a3aec4190eb914ae314852a892710949f044498892124a3f7c2c11a091f862238e6a8d531aa44f6434fa5020b04220840b083e0d3a3edc4371a211a4e1d88ef485e31094178407b8d263b32007c00f09ae01ec09a857b063a31b203dd4eb0eb217fc2c8860523d61e143218d7d1f7a2084a4b87db0a3201ea3acc4d7026a0c74557472f8202041c0e546a3886e02ee2ff80ba8a0318d420a802686a30ea443d4135a9d604d4007865300560d44aa58579173a09e465144d78af2003a03dc49b05c6181403d80190a0217921a8c4d7001d044e21794450452044a09ac00f026a15e4632413586a2003c26b813522ee135c2bd8579197e328c2ff83b122fa18141ee904e826b15cc2bd8579173a32fc21e85ff09361a1c318863516761644171860503ce10bc29f85e5026a1f6ca4b81550f76518a343cf1f1b3e05a407887fe86a3003c343917722f633dc26b84510ae615ec2bc8cbf194617fc08582110e6a0ec43f085dd209e0d443ac46878af615e465f810b0c0a1f6a26bc579159d0cde31a86331641053620a90c7035626a2089c1e70c96525c2b7811309461a1a007c14d066e193c00784d70eca197c44e90d7156a34a4329802b18c1003e35184d7155e053419b84370c9e17fc44386610826104420a889d181a313c59090d7041608340b480f1001d1a8e26b83370c9e18cc32f889d21ae05343518d29086e082c0b488a910ca1cbc39c8785089610dc22f8323180a4c0419283c9176d1ce61918c068e5f135c0a68337086e193c319865f11522194351845f113a435c694820b02d2550c078838d1892221c20a800f16351a8e26b814d066e10dc32786330cbe227486b820b2a860c8c54b88d702d218cc32f88a910ca227c40c80f12b5e2a9c0078a69218e422c065812d0011003e07186a3001d0cde0a694eb09ae2e1c53b832316ce0cdc219838d16f50cde1918b672b7222a443288a10fca0c945ab83c30bfe221c22f841516f20cdc57444d7863a053219bc2330d460cdc983868e829b0534329802b029a189426b46c1959e45d46514625aa96193c32f889d21ae2b548ba8ca88a13201c00844d7829a0dc6a758ba2829b53ac0a68c6515562df4319864f0cbe227445190d70fce45d462b87630e620dc460487150ea20c8437486ed1796318c24d8585015a14221b8c64f0c66197c44e90d722ea0e3462b414d8c4a53ac0a683710ec61e148bb82d309ae1a8618b8c2c89af193c21e86331abe151444e88a301e2435c43f820b062e05a446485ff0ffe4814615848f0dda34f426b4625829a0e363c286c086e31e1418b86c116d90536a75814d02be0b4c32795b9113a435c8ba83171841)) (q (ReplayFast.packedGroup 6 0x18cc5618a9d08760c842a28a8f01e21d04025c42f089e012c8b14695801a15e40e186330c9e197c4548865113a21343d98ab905e62b0c19586950876151407887410fab458c9e7830c8f6710dc19195af15311e4e319864f0cbe22a4432889d21ae1e4c0028a9d218a0c9445e8a890996550c0b483a1153603c493d479394ce0c8c535477d95aa08061918aa4838715e432785eb0b1600340e182f30401177e0a1813f0011070e55286330cbe227caaf8a728373111c8dc4021801a06e401081c2826b1d6409a40219152219444e884d00420bcc0dc800d021a4f7c92f8777029a0c441d494bb049e0f9caa0414d86462daa010c2f3004206e40a6800d0bfe0fcc0f38633113e220c2bc8ba30c96442c9d680c316da1c54297850d021a177a312c105005d06e6319864f12720534179864f113a435c8ba88a910ca06e421b832308be17ac614853f182906e60a682f3113a15e445087e500420034312853f0371012e18794530efa1e040258407059222e415581f910f106e632790d722ea125492f87410eee1774a9786ed194106ce1918b0a835b10540dc81ad1352205c0d98eaa8373431c20a81ad037226a20a6c021001a17ac179814d0f26070a3d7c32315cd070e2bc810d0e8219840e181348f27227c454881910ca55bc1918ae709962daa0a6c6330c9e05346ae47598e8217720a6c64f0c66227444f88a921ae206443285ff22ea222c3468323029a2c2a39fcd570dbf0c945aa46c58af256e235fc32316111a7e4548865113e206444e90d70c6622440a690c48d2f2c341908afc8d1f2b9451e8b588d0f10b422782c1257a1a1c313803108161c4406f90d10f6e0c2c11f876905091a1e22782c10e7e4b7c86880df047e1a5a32dc633127102c622382c122ee1d8c3e8873d085a11d4082846f0b1a45641998240808f011c058430187724792010c02105e60034100c44111da368410042f3a9d20032100c20107bd04c69d681308403110447681e70b2219141a7862f280204146e48557061904c621081e70582038c180858d0d1e0bcc3d795db026208d408282008bbb04340e1434f8842571c8e882ee8603038c1a742899b7e355c60f4021801a0084144858b15ed0a269ef94ad16ee09e62bc89fd1aad00f60028b768043003431980210bd609e42c5803c84f356b43278441162e45dc6af889d0642435c1448b04807b09e459b40218c9e003422086330bd6008401e85ff1aa256dc32e889f114220643f28d57182a1f2c6d783d30f860e845dd877727a500f632786330bfe56dc0028c28804356b432786330b8e17fc32e889f1032355c60f8763004220bc20e832d078e020418085dd007917ae9ef800c8b8f193c6a8452b821a11d2230c3c721a50fce2bc866086af028c15b42f38842038c34793bb2bb5048e318840d2ad5003e6df8c1a801b003400782fb02462abc5c082f3001a003c17d812317022abc2ff95b718b656b463b4123801e0bec00681230c620d5c179840d2a990d5e318840d0f210bce30a8631001e1034ab584212b8e4a3c3f685ff1b42474409d8c9905de57542958cb68247003c17d800d0246162c5d74123801e003409182538b162b72091c5ff0c9e56dcaba800f001a048c2c58cb68247003c00681690f0a1d8cad6825305e6048a17bcb8b1aa22bc2129ccb7169e276c6a88c988323313c6df8b20801b15e40078253032200342c282fb11622002141c5851f55094e0c88759001e094c17d85ff150d094e006800f088a16142c8860523d621ec3dc90a283230a0c3ac81910bfe2ad20c8c2830c661d640c88252833318cc12941918c66003424d858505ee05a40cc819124ea03c42b58519005e029409442f78f0a17aa141c00d050618cc327865f113a435c21e854501e2082c0b485ef056b1614a5142838c6610f400685850d0e3ec2129cab52b6e318209ac5fd0bfe29fa046c8db15690036319800f001a0bec09a808d0bde0ad42c881690bce547c7d8408d801e1114006808d026a0bec3ac825305061182129c65b08c504d60069176811b003c00682fb0c6602342f788cd0b2211148b691770fae0ad434f85670ab6224a046c00f001a1d6404684450f86448c9fe9505026a094a141c41d083e094e46e88e307e50236a6b800e801b18cc007800d0bde233404686ff2aae094c2e3828302d20bec15a4283a2ba4ebc3dc82830aba0d72129c5910f0a1d8c2f28d090ab60a0a046c00f05f600342c888cd0bde1d64319800f011a1ee42f4816904a60ad62fe85ff14fe3afc56242538bde003c466808d0f7216442f2855b079a1e4a046c591088a1d8c3eb808d11b1047641f82f905ee3b42046c4450f8e1e043be8763248e0d7408081070aba04749d78019011a0adc7eb86c4811b452435f85bc801b003c00682f30dfe02343dc800302460d5c7d48da107be0ad2091c42103ce094c1ab864523a2453c94791c90aca14ac091408d884211143b187c71b42023232dcda107bd0bce007842103ce0bcc32d864523a2453c8e482ef0aca510a32dc2f306af155c3f642f3801e11143e3800f04064354210808d83ce19141b991d10fda525ca8e88d0801b003c17d8357001a1bfc2c886610eb2003c046865b0b8e18cc1418f6716ca1b7c17982f50a891b7e44e90d7103e2ad232dc7b90dfe18cc12988dd0dbe0a0c7b38b6505e6) (q (ReplayFast.packedGroup 6 0x9fe143923f001a17fc31986530fa233dc8bd949f22ce1b6c07b872502161d543ad821302d2333c326865d1142204c13f823319e64e541d090ea84ff10941f08bf106c21e3c13f429ba6920aca143c00d27be067c2128633038619342fa83050cba56dc0b7889d11422df44268813087214ec3b8828712ae259c1198328838718cc2bc81c2850f2d741d683e11e1506ae14393bd10d9066617d93df148200340cf8633035617d4326865d1142204c222842503322e640b7829b08ba0e841e981c10f822d941408f2a853706ac31985f50c9a19740cc8b9902de00340cf88a11026194c230829b076215e4184429b9732067c5b283ad053607042b9828125523c9a230c19f07420f4c0e08b651e26022441986130b0a4aa2184c1c11e623cbc0448a511bc50a6e1d681c11e623cbc14d8a511e6506ae17d800d148206ac5d9402985ba00342308028860b315c0108b9080530dcc31980290b8219342fa82c1089e197444f88190ae256dc45781e90212084c184868f01020c14a8745c1805218cc32685f50cba227c40c857102de22843f28813113a21343eb923f07ba12540e080890b82312c3bd831b2a5e2f5c37482b88b8305bc3bd859b231210e458e457198fe166c5994461a7be0dcc16e858b001a11840cc82fb09af17d42bc8570833318cc2fa8021033111869dc81ab05f62eca16ec65305ba135c8778d8d21de1184237810508ea1f4226bc4d705ba00342e086c084c70cb422583c904c517062e087710efa4b521aac35525aa139c20582de8b831094329853b1bea0e7c161832d0b820d94692876b0ee60df21cfc233073d17060b28151052617021cfc4251bea0b0c225832d03d24b0c11f823d04620a4c766839f04251e860108ba28d830cb4212844b0c66319c66787a103d24b0c360831b17da098e6de81f90f06098c8a947a18bfe112c5cf957502d21b043acd30105424b52360c3c906362fb226bd37105bb4f7c1b982dc88930ef43d042dd89ae1b043e186330fae0c0423883a10fbe1d6416e80df01aa11223acc64311f21c7c3d4875885bb190c216844b0f6e0b74175876d058a08c23efc6330c9a17d432e889f10321a3a3ebc64d0bea197444f8819115e1e84010859b16391f0e1d0844b22091b0600686c089af0dcc26b47a197120084625453b8c662e8c0108c6a8a5b1df429d44d7801a135c29684d70bea18cc326865d113e228417d87e510321e8434747b39ea60a2a3d0c7b30ebe1db43b387a10eee0a2a3d9c42d0c861edc3bec71f0eb31c64362c2a11ea60a3a347c633168236fc648452d85f600a659e8c8d0bfe15e401444d78c661b0426b864d0bea19744508813113e2064457802104a6312c0a08b1c89af135c2bc85f5083e233c29687cb0ec20c6c34744d78af218cc32685f50cba228401087e50896135c46e46c18d8a18cc44f88a110321f94360844b0bfe1d6426bc7cb04ae1f0c341867f0eee135a3acc63316a236fc64e46c1967a36fc646465b909a259a155c0e3079208cc87a84ed05860aac04e826127ad17ae6ab8819113e196a226c43501750e6620383fd06c10d4662e835116450d4e1e491d285e70ef4171d47d04a50b7617582e9080e0b0c11a82930731094e2fa94e683872e7c4dc8ca4835b08cc3ca8f7706c50686a4781a0835718cc65d816b0af23afa091c1070385008621e911e801b00340108123159e17ac058c323153d012e2bd8660801b003410b80b10096008400682f307860b749d681ab0826104429f8c1a8357065422a888710ba435c129864f0fb645d40b4857b05c632aa0cac433086e2e52089c2c71a0902c6006821702460084058804b001a2e743278ccb05e60654adc85730e82044a058c123004200340588217173902c602580e30856048c01085ff0c9e02c4651816b087656dc1d886312942383a058c123001a194c0584131882a18d43278437035a197401381ab1e3d045e6df8c8a80f715ec65f404b801a008409181310212348416e811700960f0c226835310c6216c084874100f615ccadc444d882610545884353a9760c8c611404b83d22cec2ff86350b22190c317804b1032227c330857320e1012e3218c2d083636fc0f98c8b02761dc496a804b0b7d045e0068131022e0b760068653024634aa098c00d0042048ca7485eb02622e745788b95082a10cc44382538eb2201a098c1230042193c0ca81310c6a2cec59a8b11086e104c16e4195913a435c36083230329087631a95b68263193c49c41238042094c00682170042048c09885c9175d04c60068021024604c422088ed021a08742b98129062249e492f421d8c9e56e410e889d21ae45d41a94123801a008409191270f962eba091c5ff0042048cadb800d29d2449c3e58cb686a7172465b421d8882448c10187cb042331041908bfc832b2dc48ba8c22831f320c2cd8b34826b2bc46df8b8a801f003c5884117889a04241088195031e348416081c5043a10b489781168043003410b802080971ae4a8a40218042012c3be8a7d001a4f7c53a8413026a53a492f87410bba29ec3bb8a7f08660eac1a9477d8096008400694ad150d1a56afe929e8387027c094404b8042070c2bc800d0bd61df434a94e900951e4e54e8321151d012e3c986330f66550c07887410c96113c8b1830f00961e0420382c907c207e490a47b38f26) (ReplayFast.packedGroup 6 0xaac5e7408d8052023431985f50c9a197444e90d72b3a114c32987d1224e0c745c3408d8052114c00686530fa2449c18e8c7a80bf0c8c5b34035806a017c014800d064618cc58983c32b52227486b884d2b3a2b9c18e832511022be4699925f0e8206ac0b4877708fa0de458540358052105401a805f0c660034046864d2152227c454881910ca355c6df823926a604ec0b181a1042e06320d0c08d0c9a42a444f8819115221940b1841526a6355c0988b6b16ce06ac39f418d91c2301421483250ee22edc1e493d482c710540c6408d882a02340858213063a09e40b141938af206840024163981e497c2bc888708660c441c98c24811b04c40df88190bfe227c1f9403580be00a4aad8633001a02340b180350c9a113410b8b26806b114c32980351a562c8a0b1c4530ca6058c32690a9113e20646ab81931a56304a0c9d55b031b18cc226416388a6194c0b18d2b18f5058e18a8c44811b556c319808d02c619342fa865d113a435cace8af682c72bcc32786a2811b023422986530262058c854889f1032355c6958b66811b556c3198435011a00d432680ba811b04c418a8b7680bf00a4006808d0c66017c2fa864d0cba22a443288a10fca204c44e884d085a0c940e181e908a2484c18e82fd05c60f0c43e810b042605a40c9818d0382071404481250b0a09fc58f42fda42618cc2fa864d0cba22a4432832511421f94409889f103210b420a823921164d4c09d80c305fa094c5e4877126810bf684580c31b7e484c2168c490786042c1098169032606340e08089024a1614626827f8dda54bc3d287770ebe3b347a9873b0481070e02f86330bea193432e889d21ae567418e81c327be2ba20e1c63300be15e418e85f50c9a19744548865064a227486b959d113e206420a823926a604ec0e1917d27be09fa0e1d3df119d017e9ef857900be07a4228831d164628f4adc81c318a1017e18e805e85c72bec26a82891635094e216825285370b9ca6387b6851310cc29995d684ff10b45ab8b7b079214d2129c771065a0e7c1b241c391520c94432842d06a2125c5e7408d805200340e185f5011a18cc32685f50cba22a4432889f1032114c32987d1224e0c7459383250996422c5e98c6101860f2412b87730f29023622986530af234ac04641c396a24f7c2bc8415113231ea084c1090fdd02360468199863a2c9a046c31d0119058e5d9813116a1017e5c18131164500f63a0846b24bd00a6a758633007a094c0cc827f0bfe070c326865d1142204c44f8883113a222486b802902c615e4144871500be2e440b789570ef604ec2e984590c3e508202fc633001a17fc326865d113a435c1448579033e194c0b68dc71be203c4182832100be109c56b943905dd0a265b68df11841058e0cc825304fe0cb40b1842723a60f2427341c3801a00f4129819904fe00a461781c3065a0c841a98bec84ff094c01e8199005218cc006827f0c9a17d432e889d113e435c40c956f223e00846e38df107ca03c4445917d0512355c58e832115fa0f24a4a4289865a10a458681f303ea04ec061877125aa13941b283c926c2048213fcb3d173e30bc32785ea84a700f40068289199d00f617d81990052094c5208da1001a1cac31985f50c9a197444e888921ae194c01e816d1b8e37c4078827f24be1d043bb85d5091e0a6c2b7819f0b0a23943098f46853709fc31985f50c9a197444f881903560a6c6ab82dd86422c1213fc633004217d4326865d113e206413f8b26807b00f457b429b8c66447c1f285f50c9a197445087e5113e206458b8bc703e61bbc1e2813b0a861e9213fcd571825094e0cc8029148200346d08bb30c9e31140028b50837f2bcc6ab8b72833353ac0148199037e18cc13f864d0bea197444e884d04a62db45c483bd06422d7418b8b7d021a497c0d5877717220c440b7837884a718cc0148199037e09fc32685f50cba0a6c450881305ba508c09d8253060212540d5847085bb18cc22482e2853709fc0148199037e0a263298d2b0a750a1e2b78777091e175213fc029033206fc0068c2f03860c845f681ab062e319a0d5c10d035506fe2218421001a172439581bf04fe17242fa86330ca615e4143871511ce008460942879f563ed42c28612837f10840df827f90e61d04086830d28020d3a0dfc00d0bfe31ec3198bb32b6e32ec18d820318010666a75819883431c549c54199805218cc0068199034219342fa87d70cba227444f90d7103222bc4488dc72b6e03c444586970357096c18841a1967a2e7c327869f1abd0666014858b0c6600340cc85f50c9a197444f8819113a435c26b80212b6e371c0788289164e0c442bc8b37162e2cc412d83210b4d06662c586331766193c6af889f10320a245a8402985ba00a40cc828708a207a400681ab058204240d08212835700342ff828708a21094319923f04fe0ca4326865d1142204c0d582330b8a481c14d83a1038206fc044813b05fa4ef41b0884103f20c249ca436188a24ef47669145293e459c1118364835718cc326865d11421f94409889d109a0f841b0816f03562f2c21c89570d26259c09d875f1bcd06ae1d681c1037e022409d81aa86c3315c18d8be0865348fc2ff8451084a329463385792b720ec418d88a117da204c119810b042605a443a81c10276022417e877125aa4ef4184c80b06c9)))) (q (q (ReplayFast.packedGroup 6 0x2f42169c651086e26a43ed885d02e6435c0048dfe855714240a24293838a4afc09542898aee09fe376875084a70c7416941c3820e510a0e0c0b70ad905360a681c104a6070c9dc8aa283871f2c0e14279888204348964253829a2b4c129831d1565094e0a68ad306464f7c55141bb820a1d042c2849e829b07049ff81c1037619d40a682d31555053633a814c845320149d8421d844a53e2109c7491f810846216871f0d621eda100ce6f09a2258a0f4c50b0dae140a0ddc1c10f9206ec33986dc8383070457141cba53a0b6427641c3862e449c55941c183821f349c68aa5062e449c55a41c195aa080456a93df063a2ad20dfc797080e1ada0cac323152d063e1918a74829b0c8c18e8a96821306ac3c9410382da02ee0818dbe801f00f46d094eb0112003c014800d017617d402e8109029a04d4578414d8bea18d485495b7115219945ce410999462cd40988b94817708a45a54089807a290401ac0351b4200f201ac029001a022466f80bb2ad600d44548865113a21341448cca817700a40078cb681130becab5800d0052003c04485f50b3d022665985ff2b6e053201ec03d011213d40078029001a162c24a80bb0c9a17d40848c83165a322c08bc4330a01042632681170656042421985e30cb62172084cd51167502ee0e08b4a811300f404485c90052003c0068495017617d402e810919062e2c09ac1630c2e56da084c109032a1a1422f8b9510ba0cac32d4109973a58f465140bb99662eac64a8cc702d6193c20887da8113003c0068029011219342fa82f7021202ecaea81179aa22cd2084cc83043a2cb205dc1412c7a2cd2044c1c3169500f6a75803c80bb05bc0b68b94807b00f4007800d033e00a43298cdf0c9a17d45d7816d0176332c322834f1b4a4a3c02e8f130e5604ec2d786131e2e3c34254809f11fa38bcaea8d150642308a01ec00f00520034ab58cdf0bea00d444f8819026a56dc0c7400f811200f40074089801e368400780290212045c04481e8837b192c071852d08b21d9c3b681910b4a1ab2044c00d0052003c0848117037e05b40e586170bea1934044925f03561ddc68f85d3086e22246458beb11760ef47a74089801a00a40078109022e06fc2fa8211104a435c409889d0cc202240de86850646306a0dec6a118c902262b9816d0bea038c22c813b037a0224397812484235674aae8d12839700a40078109022e072c0f4cb9d06464eb45b841cb801a00a40078109022e06fc01a800d0052003c0848117037e227486b959d1916228440982f2837f331c5d58c95086e193c208845f10ba435c10680f1110e15cc51381910a5a30f41908bfb063a06ac63941918ece1db41474117821217240074109801e00a4006811719be04240068029001e337c109811799be045c31882031b4a084208bc035113a435c5d780211b8e03c41018c7705fe0842084d54d2a9602ee3428c98801f00a400681bf0322003c08480bb085237d419681e90896045c854889f1032072c863813b064a0c8c1298bc1079206820e5c89f103218d408484291bea0cb40e58c2d083607cc09d92d50ee21c2498f87288397042419681e9089627fc26a8c6506362faa08bc10903d2331c225832506462fec26a8c3c821310a46fa87cb129e0f1c67b870d0f0608c40fc87b10d7648aa007c1bf032200a4006858b001e02ee59d832506460c745808b1102122c82007c6350382193401a889f1032045c6df8415017610d4627832506462f6c084800e838318d46638c950786476c2cd81410bfe10d440d8c73102619f20c8c1bf005200340c886f103962cec5a58af1086e0f0c32685f502da567488f8e0f104a435c30b8813111a22742e985d103820c94adc8779096e4cb20e5c44b0052003431a82292152227444f90d71032072cace832516c20c8c3b883c9035a2dc20e5d0a9113e206431a832d08522e7488f83e503e604ec3b884e506ca0f241aa8beb064230b20c8c1bf005200340c88b4b15e22cb43428b3b0a822cb43428b3b0f9600848938b20832300a40068635032208a401a889d113e435c40c8dbf039508a666381311755064631a81bf005200343e581c3006a227c40c81350042449c0c841c39756193c6a88c94837f00a45a78029037e070c665832517fa0f2418e832318ee0bc462041c3aad600340148cdf006a227c40c81c2842700d444e90d7175e567466541cb9916567409a41bf85f655ac006802919be06fc1e3841d00522ebc010887318ed06feab5800d0052337c01a889f103206fc0e1cdbf193106fe0148b4e83434b543b8870906be0b7c89f418d8c8652c20b1c43b0ef6347a0a6c2fb1755045e08b8b3a82070504a4140fd9856355c59c408d892a0f74785403d8206231407e82290cf2072c1fd80dd05de0a4c96040358c9a444a014d4eb006a00a4319800d011a00f40b1864d0bea197444e88a921ae2134432959d0512053418e805f03560c8c36f41638c6617fc1e1818d0c9e10dcadb802702c6104c61281ab064a2f0a0c6c32316e5058e0138413063a303a01ec42f03ce18cc0b1864d0bea197444e889f1152435c426884910ca5674144831d031a0b04227803d0b1906361e1832516f62d5c07182ab08b22de409d845f07da0d243af852c82c718cc9ef838102c60c745c141638bfe193cadb80bb08220c9418e8c5d18a2) (ReplayFast.packedGroup 6 0xb4e96a877113220b4c3d942e18b020b8217ecb8d21b2326a0fcc64707960cb40fc9593242a0b4c3f041f98852113c3b781f885af17dc1a34271a9d62bd2116c101020e00bc070848b0a99016602c87170e3a1bf41bd87690459016632395931bf21c1c3b7873d071d015e21486470a22160413486a70202041c070802f24ee15344cf80570e2e0164138837b0f7e1f1c3d4956684d3191c2888581245e478c3538a27094a03842a7899f06fa0dec2cb8d9b0c5d07e63b482d7050a454c899826903f100fe22784291a8652344c886470e6e1cf42708285036e164c8e0803f0b7e102429b42e19322191c9178a270e7613841be81b729ea2f9216bc64709c244cc1184225821a0892169c7170e3a08c2167c3c313790a9607281e70b0508963a08752841f0894a75820e844b114c28e8115034e089456482a5086e0d5492f87410eee0c8c6138c1d059e310c2ee8c390a7e1804376933b06d90b3e92d83e7279908961aa81ab04490a96152835508a6147408a843708220ed422a885d109a497c3bb89050646309a152c35508a6147408a81ab29d21a145ff83211885088e31b91da82f705ec050822285371004148c40706622592136c21b03b1045608a826d05224f7c63a4291863a3322139c11504e653ac5d64273822a33240a68273275a2d341528cb505360a9465a93ad169a0b7c66e8291082a575c42f88490c860bf40aa83810b22181ca2e815b23d61ea424685b6854b14ac14fc31d18e90a6e16f875719b90a463a28c9684e70454136ccc9064630fa12fc107005d09460c381d6846f16140944229821a06062c2902c82f7342c903840302f6060414881c527b1089619283231789088e903810b02f6060410ec1c50241083e1918b74827b08a4634411585a60454668412f885a0b0417390fd089e4af411f830b0e7a1cdc4c3862705a90456169814d04be4f7c0c893ad167e18dc0978115027a4b541ed413d994e2fbc1d786ef18d20944107867f04da088c80591670dfe1acc17f4115859253ac5d08ca7275a2cfc21680a9022a0e841eb8c8f08320cac09e86430f6e1db43b381b706fa1f1c2018d1d05360ab414f88470dce21342518236827b4eb459f841907420b24a758ba1085a190c15287b70f7605543af81b7277a3334871884f109216cc10e82b6822b02a49ef8115191e08cc679876f059d045605482c929d62e849ef8ca7275a2cfc2168419074e045409e86430f6e1d7c0db82730eda449416782f7044a3334a7c941f21c509ce32183a706560ae415982d70536211c36b884d05ee08de8718ccc827b0bac09e9306822b329c1d3832b083202a49ef8c6929d62e8421e8777022a093c5dc827306ea04840eb884f018604ecae54115874e0caca758ba105720acc36a82370dee0dec2c28ccd022a04a2097c2d3029a097c9ef8c69025e08a618d8bee841f329c5f783af0dde31a4128820f044609ac7008ccd0ef64142111cbef075e1bbc806900b0ef608a437f420fa83a48e4805412f8e3e4f7c0c880a9025e0f5c11982ce825f02a438c871129d62e8465393ad167e18dc2168c8f29c20d8406180df01aa0b843218223025e083c666857d23f5083e195865102ee1dec10790e301e2213c42981291106223c2b985850a5e330c30f85f70ba50b3e15d82cf056504be3dd812f0dc61b5415b42238c860b8416d871100621c7c38c842d2a1e536431782230f8e155c8e1422386f6088c1c582b686c30cac3888031015253ac5d08121025603c42ac820f10423332047c32d085a1e0c11881f9011d0b26162870e84bf097c695839284bf0e4c61890cb0e2a0eb43a0810d089e549c1b080310622514c187858501de013c029825f0592190c0db95d92a6616fa1f2c1ab075b0c845f7439fa9d62e821c9cc31070f0c5c634422984523332179c61103c10b4e16982f306f34f7c18e8c7c86a3026c01742f385a65444395807285a70d449ef82d2853710b414d42cf8db20b3c89d42d3a9d605341bc82d3070e0c741798c530e8a31e2114c5850156182c24d923304510e1e18e92f518a50b4e18094eb05a646dc1db80a9063a0bcc63c895d01860484095840b10c10e06321842d0f6e0a943af851b05f90b4e18083b729d610541e8831d170a10dc4ae8f87071a032c1694379a75a0ca2167c6f7024716140914191889610b40c887c50e761cd4167419183221cec39a87b9085a190c3554191889610b43e382a10c861edc9cb819086c302a4090435186aa085c1aa814d06a218dc1918b75086e04341b090f707560f0461381ab17890d86061836086a7134c032835286c30c9409080a917890d7e361856c86ab0c741918c1086a70e1c67e4351a1960c8c58a434f87a249ea1a4c28528550ca618e8b2485c72cfc31b8c3105c6355c18b8715103a31a444287410bba330c2bb852f0a1a00c441042718e6a09c41be830986f608b2182c23307ae1fda13dc42d04f61c641674301864a0c745e842c385864f6217fc60b0b0a02ac97e42fd8c0e190c2c8815509b616ec17b86bd0f521d9c251837d01ee145c86142f78c0e49f2120c261066a090215ac60b05690bce62f82df17090bc61f483f4857f143c3998713057e1c0a171cc31019a2cfa16fc3ab0a490b66131832d058a4ed2108d3bd04221be2169c0c313c22e1463c82d307420edc1e08c530a42)) (q (ReplayFast.packedGroup 6 0x422c061853c81b710dc32792af164e18d4280944707420eac1e0832301e231845e98c13065a02a49eb8261084a036a16ac74500650b2e0028c08826b04d4265888084e31d145c3403d899650a45744033806631540198aa7007a08840198aa729d62de46258131163231542178a090079072e01d8008832b31ac1918c12826b1ce462b40b982ee3afa019d4eb006602e40198a41156902e60449117017217fc5208641083a2c9c31a95b718c20f1c09a80e708161604a9585110aa2072a09ac5ff011202e4327911714822c9c31a865d113e2064adb8c61078e0cb4320841d1826106cad181f3018604ec75a947f0ed61604a459185051631c47e185ad017b15ec376909a817308845c3403582da17fc09a4033a9d600cc05c8035156902e601980bd032a37b455a80b9170d06560198c6a817b00cc4ad8c6b00be065405cc131164d00ce019800d05aa003c5588a77155e09c4319868d02ee06541928aa915160f2416c917c8067191c187877125aa1c4438b803112b600cc0ca805f02622c1c209925b00ae2c8a019c42916fa2aac6048b1d0c9e17fc31a841b0cba56dc44f8c5710320cb494e81f3017202f4165813b024e048400a801d06ca13942c4803284e3170c13842d5955600a463240d98a220362164d17d02ba10941eb8534854308ecab6429f8be655c2139d48b167109c62ff85f31561099638580f684a318d45984239a86e055c12842158c8216e20e7c0a1039e0fe2108d52b17ca19ba103c5110c82455c8ea9184837b05f4a7641a5890645e428985532936058207dc01700260692041c0a5013e00ba01fc03f041e020a043c0df1ff1020ea7580fb22fa1f2c07d81bd010609cc0d3803f058210b422786871592067c54280871ab20f847af918f09f5020e041813c810f067c26f408381f645f401f80fb046610b43b892d501060d94200840706620cbc87a84f1038a099404e93bd056d020e01f80fb25aa1c44018877104e6069c18581bd159208cc09d816502a2081c1a6821101aa0b6c0e2950f013a1ef43dd91c109e2099415b86d7010e4814041800710220d7440c8c6918ea08e45924087834e067c0838086842303ec0a88165007e43d448f809d0669081e96a87710a4236f40e28331013a13c413293d6827b0c0409e41bd81f600fc0de82c50ee24b5438f86c4837b00fc2168077037a33c4225803f0c4e18b41088d812bea16140de82c9093a0b520dec7190e3e0a846cd828e82cf004c0b340fb807e4ee407d93df007d03ee0de821518d233241858273007e329c59f8637034e0f746478b3f028210641958439074a069c21681f3102e206c426884b0c86259c3ae8ccd0ebe16443db87190e3e0dec10380fb02d233bc2f780ba840f2e840b58d6f040d088e36b856e842b09cc18581bd23420c7410a40838b22020ca3b85ec842b31d4592822318a506f60de8c69073e323c13981a7267e00fc21e830b167e0504a72838d199906f60de8273034e4cfc01f838d061609c41398215063a314a10ac2150c6e0a7a10ad1db086210d45c28c79042a17ec0b480ba837b09cc0d3933f007e0e3421b820504e606f4194841524b60bf41118cdc837b06f401f4335820e0482139c335007e4ee41394355815651b21a3c00125dd0a6614c91fa841f039c391820e866b191c01f830f81ce1c8c898430ba75a00fa17fc1d701520922179c0ff28a50b8e199814b25810a962889638846f02ac179420f8c8e44c20fcc3c7065a560c37c8e010daa27220f1c5892ac504560568236811b0ff41b5403fa9d600fc1078c31011a58dc01f820f061500fe01f82a5011a083cb1b8ba0807f0a9404681e32806083c01f8bef034e04540fc805905c6329c66683a11be21dec41287e51f060b5c66142e383f201646538ccd075e1dec97693cc807f069ca01811507ae10a4227877102ba0d9c6a1803f080e102407f8105140d078e152808d2c6e078a15ec5810256070c07042a5811a0a942c581a7044a0452152d64303c7083c1c3418da2ea078caea88230f160cd2046c20f011a06345208c30831b0234520818d011a083c5d0831718d20a941128cc8854b083c653843b15a61c541528b3f1aae205c86b82e31a263332152c20f15a6329c56482a50c9605ac21d85fb1be253940b188230276187c2c78617084e1dc444185bf018614c2152c53f199906360468429065a0a941e387cb0ec20632152c20f05fd023615e820f054a0c3cb21808c866b21243ae408d95a62e8465383a502d6509c59f814107ba478404642a5841e0c3c15e820f054a590c5698ba102820cd41128c68866b191c21e85110b020ef4a728ccd0ec61e1413486a7020e159c070863f22620cd46cd91810c390a96b21820f057a191c1528b3e857b083c15e830bac8630c215ec14d041e0af4187830b2c862e846648ca70c6e0c5c21d816b09c64bc4634430b841e0c2a187d643191d0c2eb2182ff862e0f9463442bd829a083c1b083470616172415e83a5194d0af61078355029a0d1c2e4836105fe329c20b844f065610ec0f2874124be04343ea830f0eee214415e81e30c360fda17fc20f05fd0d8664785c9165d0d565d085c915e90d1e107834706aa2cfc21187cb0ec20c845814355841e17241f2434785fe0c2eb218b3e85ff17241c342a5885e0a94956420f8646083c61f822506a9) (q (ReplayFast.packedGroup 6 0x1cca01871a85ab058c61442c788662e6205ccc21185a02e461742c580e60b04a018b9c80b310cc20d95d70756218c2808d5310b619343308059044a2eaa02cc57300b2201c3a0810d259d0b062bc9628852318d458b40098012367a133c4530e35090e6f88825111a34b2116c1770fb506e65de8bbb09962be2039c07306764f7c01a41a1889e4af421280e70342102c2c641a1884a0b0407380c104c20bac3c48291005d04d600685f30269066e56e8aa51aae29ca0a8cb3304c63082039c24302a2003c395865315ba23a403981510486003c3c8822d02ca56a4543889d21ae37c49b88aca82cb003c0068ae082a3290412182c5065a0cec01a8447001e10a496a87710e2200c40dc9217058e068439483c90d2a1aec0b2836502a200bc133919503350b1611682431482368416a85f3001e0c3c16a864d066a197444e90d7061637c41624335831e29f2194ca8114ca355c53a41f183d2142c37c86b10d5e37ba06bc635289207c2060c2c701fe145406b80c08523041414842438676089401a416582ca090caa9430f8c6a18cc53742019cde080426889e92c1d0b56007800d01d60c8c550428b8b5203da131c41b0c6a07ca058c0b1159d09861608425268508b619d8217006b08b401a8263005200cca7586f11b422a1c169828b2b5210f4326889d21ae082c0b4839515ae0f1c20e8317154a098418d8a9484c309843e9428b806a00a4131822d0de236841698a5505150b4e31a8a72851700cc0148263006a08b4a7586f1150e10f41e3841d0c9a082c6ff816901e20e544ed832d0b02289c8f1823105423422116c263148200d401494eb150e2b2c0b1cdf102ee435c44e93992b52185c32b816284431904288822c806b00a4131803329d617d420e82d3087a05b401086171a3e1ddc01a843f065a0f1c110947f05164f5201ac2d3004218d45208da1006a2cda145c76b05150b4e5208445001e17d416a82d284cb1e0c3bf826485ab0f1c20e90d503f22d941e295aa85a7170c0cf8b9902de0ec418b831b16ee2d9407383d3046643d43ca8f310b6213b2131c029006653ac169826305aa0c7456a42d5863a0b5437587a0861729f46f88ac284c753ac019802905a60c2c18e864d14fa4bac96a8acf0e32357c44e90d71be20c6c5618263151d0c2e16992eb001d0b56867800e85a700a401994eb05a6094c6d082d4860315ec66242d585aa0bb618e86ea85ab008406d42d39b4200a401982d505da10a412982d3001d0bb612980210c6a0c7401a8b3285ab53ac06d8032858b0c8c54d4221827610f432685c3004205b430b8e0f1a3e0e843bb93012b36454a014c03329d6015c16c822123e62904162851d00522b82162ca4105aa0b1488b82ed01ce10f41808d9f01e24fd2110c03300ae0b6411091f30a3a00a418b8aa0844300cc02b82d904420c5c61e422184420c5c62243018bfe2b8216ac301175647cc16a430184422eca16cc05723e60b6217ec3af16c90b7e050835085b70e0c0ef42d9801a060e2c085110c82060c1c488770d4e11dc08380e123250b560148a82858b003c56d42bd8bfa2ce2155c5fd032a32fa14cc5fd032a2dba12ec0a90579072e31a8af6826b003c54140578066368409a8057063a2cf46678635087a193c0e585ef0bfe0a7c321877125aa2b447c1858502ba331c2dd85bd0af200142c984850a8a30bc1be80f128b613c20e5c4290c6a10f43278d9f01e20b8466380eb000a0c6c61782c917d903ae0078ad080af00cc09a8da100ae0c7432987d101d617bca6f800d0bfa33140cac591093616140558503090e215c28c81010ad503ae32987d1006610f45a086351b3e03c4075810f001903ae2c080eb198a15ec7d8407b8af201ea07ec0fd197d04d6a758033026a057e18e8b9e826b53ac0198057063a2e8a02bc74500ae003206dc31d02bd00ce01e8c5500664ee406d4033807a315401e8c4b29d62de421b80db13764eb458c8635082a00cc2f995a9288e3c7c44f8173103207d40e581f2806700f4625803d006653ac5bc80db275a2c6462884150c9e534c62495d70756218c3ed885b02d2357c14c8c4e81b700f462a803d01b600f41918c0481b7162c625408f8df6352a01ec03323e600f203bc03b055500f601994eb01b600f403b808f0be631ea047c64f0be6023c2fe942918de2c8c7c192f518e6317412e8d5e811f17cc6334077a9d600cc06d803d0c9e01dc6358c7b086e346459382df1a461404630889f064a0c8c1d0881917a6304c8638425046604ec7ab4077806650a4214864f032a10dc16c83370cba1a3444f88a902d22064432813505aa05dca1483370cba227c40c832505b61404863908b074204ec061840b060a2f2403b844b058a023c98042dba5ea2c6a16acb2305aa431c26583d7046604ec7ab8c5c85b34bac09a42d596462f3c1e08500826b50a416a92f5026a217443190d710b637c46918b1a85ab0c8c6074195806650a46338b1d032a348a138c8190a52147c0fa83eb0fb902e62bc80b8832b227486b8df125ea315a01ecb7d170e2e0c2f9942915d2348c4548865007a4bd45bd40db806653ac138864f05aa31ac06d85ef0bfa31c43968c771abe227486b90c5064a05a45e980ab28bd036e635864f0292036c63b87651abe227c40c8195064a10946978bd3164e0f5c05482331bc6) (ReplayFast.packedGroup 6 0x357c44e884d06422bf40d5831124be2ccc127877708760cac1d3837481930ffc5f2837d09121c74152408fa1c6230c089408d80ce53ac5768b6d0c6a02340478b9d0a920332047c1832a6d0236a75806715da18d45b681b90c8216040c1922f173e1cc4691889f114620643f395a30186522c8988b9b0e2215ec13f4067825a032403385ef028a0c8c04785f30bfa023418e8c0a811f17bc32085f30bfa06cc05584830b1207a42818117011e311208bc0ab0b12120c2818591293a0574250814b03da045a0d9c183186d05ce1be869917c90516327805906462c240a28d5f1622060c0b9408f8a22289c047412d8192019c0d38225036618d4191812d064610dc32785ef0be617f40468c35045b173c6af408d815606542c28c3d0c6a193c6af808d113d04b63278059183615e46af9543113a227c86b8819025a43120d9c64f00b20c8c5888b09028a357a0b9c5f31625057605584830b12527428184a104350326a7580c900bd036e18e8ae88193019ca75822501b606cc19194eb16e217bc064829916e50326a75864d0be2357c5b7889f01561614046c8192b120492033c06702ba03240b9406780ce0164046822d0c6a18ccab58b2d028a19842b987ff0c221d040dd825928b60d7a116c08d02e7193c32e88a910ca227c40c84371e3e511c0d383232b5e04b206dc6350c662bc2046c05929d6036c1918b710af2198445488650bc62ddc5b58643088e0c945aa834f07a2096c682949513ae0c3404683968287181c0ca4067844a08b428e8067019318d4064408f8a4648ba033c64f034e511c346865d00ce227c40c8323025a05cc863908b063a050c09f80b51312023a116c22502bb53ac02f4145913a22a486b8865218a178c192815c825b019c02c86bf131e431c845803b025a051405a850883272db418b8b7c819b2db45ce80cd0325085e3278a28842b0e8c11641dd90ba217c86b8819218a08340f985df03e905760b4815c81b70c8c5b4405f81b6017a0dccaed16da0b045ce41b3a9d61eba0b9c4370c9e104478f802702d20e8c1d9815d81921b1c1a781b282a3030c234405b80b64dac25e41178c8218bc28a821482270e9c3bd82d6820b0b4482140ffa736214a064c31d1101030655283211529029e110807783d616549294059814e03fc19d805929d6030403b803d062a2e8c19d8059005253ac060807700e605742e1841d07aa0414196843f1eae08dc9f182ff01922ea2082c33b00e605741ea823700b200a4a7580c100ee072cad488a10fca2e645d4877b088a0b5c86a82fc81ff53ac060807716ed030619d807700b253ac01e8a4101b501de19d8059005217cc03b40a79a3201ca03bc0731a3201dc06080a706760164176803c80ef01cc68c833b00b200a4326865d113e206401e843d1e3e05cc6cf80f501e603040538073034e03fc18a8b412b2a568c517807681ff0cec03981a701fe0c7458640ffa8ae07cc0fa89b300ed030619d8059005217cc19d80732826029c02c80290b86030431a932901fd03261248d91281a07e425e40c1867601cc1ea841d00b200f421e815d1e3e05a417f840108b5029e19d8059005203042f980a681830cec0398d1914824bd402c803d0052170c31a82eb062a058c58540a7867601cc68c8a4125ea016401e843d005219342e181a71b3e197478f80f3113a227c0bb90d71032029c18a8b3302a2568c06481dc814f01cc97a833b00b200a401e85c300e658dc18e82f280b3029c0398217020a114c68c805915ce104c38d80731a324bd43a28aeb15e610cc1d585f30ef60db411d86ef15c9016602c82670209016610b80a7020a01cc97a874502264b543b884290c86057411d80c10bde016418f8b5a82272dcca9c8b6b0be6193408b4105814e01cc10b940316da2e8c03994031a322bb431a92f50e8a2e445cf877b0be656a416288a104763e0c3f2953b05ae2e6a07fcb3702c62d42062cccf02c632a2053c0731a32029c07f80c5020a4bd41918291022656a4622411391522194abe83c1178d04160628323018a04140538112820b031407f80a700e63464a01815d0c8610a43b892d5018217bc191864f0372197431a8b0b04862c4a060c44f0b7a16ec6c886b90c56164caa98365050a1f1ca4f838b0e520c4c0608895020a28420dcc8a910ca0c940dc40c580e6500c06292f50e35031607f80731a32500c1758635018a0cc2175cb3302c62cf2062c07328064b543b884290c8603fc17980a71a32193c0ae80c50cba17bc14f85bd0b763e0c6c8862b0b2657f4aa98a1b24bd031644e90d7018a2ccc6f88b3c818b227c40c889d21ae193c19d8073034e106c0fa81f3019203140ee843b06422f820eec20d0416019c096814510060e4450181771445044e1928bc681ff01cc3a282ea814f01cc68c940302ba0f5c05483370476029c19a83230c9e0a441a690c502d207742f7865d115221941a440a787ae0cb412d930927ce029c01780ff02250cd63758331866256a46674331866a0cbe667817719510bce6108163185d08ee1eb815d0ee24b546a1836724860e642008331065e08ec142896505e6189219bc07307ae0cda1a6d0d710ba0d2658b84cb18510cde03994030e8a194c3e885910c0e057419b92430b7a49540ca9148866f1dcc3b58348866b193c44e90d7218a082c21d8ca885d7))))) (q (q (q (ReplayFast.packedGroup 6 0x357c44f881908d2031cad3813f007630ec2bc86ed0bfa26cc45087e5114621fc39581a705aa0f3c06987130a521364269805b0116124417880b881a73efc7c08fb906823f22066c0dd0016008c620407d8c6a18cc588402380be1904005840d00ee089412e8bc70636304a005c0dd00b2017c005807d0046033432780050b0a02ac046d21b062e31da03ec07d015618442c480d3034a0f6404681e281a7162424181f0819b017ca0980dd001602ac2c2921b02ad01f62119413019a0f6488180d327c601f202dc35309b1002e02f80230c9e002c1ec80a900b618d40968573025604a406180f12b46205c40c90d7113e082432e8169256904b631a864f0cbe227c40c82632b4604ec06181d70fd2048202dc05f01ba504c5a4805f00160f649c180a901ba008ca098059166204b415d8fb901520f6415d82b30db21bdc35786b328261c1402d86070b22534cae08b37169e0e9c38a904c80b74e0ca0983d9088a016c22d4157862e2c9a096c05900be504c0118b31088a0f6422d81570e0a04b20abc6b502973f0c8c68306825b1bb402d860729a6412c1d38b3680b72d440478317166e4fcc593400b8dfe052c06e800b06422fe2005c0230c6a193c02c857b0cbe227c45088190fca568c13180c30276055c00586ed0bfa04b2005cd63048a091c958800b00b6004c33f8d4482af0c845ef414b81ba017ca0982dc825b3d6419e85068047017ca758059025a02ac308815707b2198c0ef815b0046052c15940239ac6093437a802282af162c1908b64825b017c222941329d604b49c183d901521f2c22d81cb07fa055c15d82b30db21bdc35986af1d4a467c0be889f030e07840ef8383025206544818ba8832b020425391350bc2534c14b41878bde181c32e86610c9a15ec5d3417d83962064ad18af682af017c09680a907b201640ab81e102b60d6c12686b50e01055e02f93830f9653ac5d4860700be504ca7593830f96072c22283d908b601645c78bb3062e044c5c393f3173104b602f94eb00b21bfc0ab817d025a0c845af412d8dda04b47ac417d80be504ca7580591ac64fdc122824725624dbc9be8017002619fc18185bd0bde181c25384bd15de0b045d241578dfe111421186430f964e1c9b493ef1f8e1f047b186ed0eea2d7a0a5c15b0296020401781010229044e2fe857b0c9a230408940dd8b16017a03ec0a905760acc36c913b010201f406c81210dee2644acf40d388462644126801704b9033605586111322120c2c494aa81730eecaa240a785b60782046c0ab05b658c202fc08d014e017c8658c32814f017c066815703fa037405380d30cf5029e02c94eb011a017c865815703fa2e8c64880c50172061c177809b03b208e430883d1198a2fc48f386f3044e029a0b9c411022f18cc0b9408d832a0c8c066805f022e310431980591dda193c0be886310b6197c32e85750bde023461d417d8d4a016460f408d8156055c11b81d907420232069c1571b9605f40fe848701a615f20cac32329d6017c8658b7683272dc439588e70af20a0a0bec1570c0e16440ff81fd03b607641fd80d30136073a0a2c64d028905e621a8b8682e717cc21b8216828b17cc514412d971e089c5b24117a196017a066d43f00bd029e37f8f5880cf32340b18c7e80bf019ca75805f019a029c08681930c9e03c408b843d0c6a367c2f7854500f615e409641178596319207ec5810441036630881de819b017c0668b3b0af253ac576863300ce03c40868b1d087a1512066d4eb00be2bb40338581044202fc05c82ea80bf019c078805f021a193c21b820d21ae2174ad780cb863a00ca02fc06729d6043402f40b982fa0b8a053c0670123160432080a6811b05a43ed406781b20334046864f00ce016408b8635028a26646168c17181215e46af8419087a151444e889f01ea03cc86b8819041607d40f980cb027604fc1f880010fd602442f785fd0be603f40ca8c2e8123266421e8c2d0af2151407980f50022203c3278d5f113e206402c8c171866227486b820b0c8622843f288a30fce21fc15f81a701720da40bc815d01fa024405586110b0a3a220aec8b70dda14a426985cd09220fd43ce41458c9e001418b8c64825b065409640d9828a019c2c085110306289c2b5922f0e76036414f41458a3a03340468067022e051432786350cba227c40c80591332305c60484692b4e10f401d8d9f1e3e03cc1a34145811a193c08b86350cba227c40c86412b46030c2c09131133e289c91781730e4d045e0668067161a0c5c58e40d98a22160432080ab0906184406c80230a464422066c1170bde033431a808d0c9e019c02c8225028a30b460b8d5f0832227444f8c33109a206432181f3027617cc2fe8c2f01fa1644a6984db0b76222c242876708760cac1d382850fa905162f7864f000a17cc1558cc6825b17cc6634117844a033431a808d0c9e197445087e5113e20640338059025a30b460b85792b4e30cc09d86430172497c0d58777028a2ef205cc059182e30b4327865d11421f9444f88190172222c3038591074e3afc2dd8169022d04b631a864f0cba22843f2889f1032227486b82c104c6322c09d8ccb0c8604b4651925f03561ddc5f581458dde0eec3d1412d887637c41d3820b198e05a430385910b76045e52c85e8819b01640338b29161a023432782251676) (ReplayFast.packedGroup 6 0x18d42f995a91b3e227c078881902a20492013c5850046016c05c80ab0c6a009c01d858b025604bc06180df08d2031c40c889f2b5231ea013c0b90156009a01dc0230286319c0b18c57032231aa013c437007500460118011088a162c89482fb01a22e1a008d4eb0002004401394eb0286057a008d4eb0002161405c84190c6a008c2f995a9113e22a4008881910ca083cad3813b01d602fc5ce86110af23e9a075cb7d03260c9411b83d116ad02fe21a8144816b03c4061820d243211a203dc1431919015e20c8635028900ee1db8ee8804f050c5c1400180464f7c00040098c9e10dc0754001807602e40008009004e008c2229129016a31c2013c02701963312013c635083231c421e80f5198a193c352886310b6357c05f8cd48013008c9dc803b0002008c00480cb1912015c0b181911941002605c803b000218d401180f9004e083c0c8807b19423afc0b1816900123302013c03b087a02e420c8023085a193c00086350d4a0edc0a288630fb6009ca9f885b02d217bc078865f0ae6043c1078a2726aa128c2c881b7028d043e6af820f19a503e620c864f0c6a273c631843703ba1a9207accc5028a336201dc001004600ec222912929d62dfc18d8b5e816b0c6c5fc403b800200eca758033063a2e6a01dc001007653ac5d4403b8676000401181912bd200ec01ed4eb173500ee011842d0172106431a90e508aa43dc0a2885d10be218c06188191092220c42d95a7027653ac5c98ba70c8616440c3832b09b616ec10784770ebe2e942bc8d5f0c324e3c07c400180464f7c0118001088a44a4880858b007600cc18d8bde807702e40008023088a44a437f803d0c6a17f4327865d113e20642c58eb708d2030c01d843d1b3e03c409086ed02a500ee2fe803b18f61bb40ab403d804611148949101007a53ac019804b86362d6201ec5fd0046107c222845b2252162c75b803d0096162c05a80d186362d9205ad2072c5e48fc0e681c91cbe3002025c023088a44a42c58eb7017218d4089831b17d100f605c863500762e1cb178c7a8077044c6304009a3f61e040aa827a800302e4011865300020cec02b803d03de227c40c80090fa2002c0b1831d19521bb412b832d07960a747e3400b804653ac0bb80b8801302e40f788a30fce17f431a8009087a367c2bd8eb1116d002605c81ef11421f9444f8819004653ac2fe8635063a1bb497a8b910ef60b5c3ce83a12a761d7c0d640018bfa02e432994eb00121f440258199192202e431a85fd0c9e197445087e511461f9c43f889f1032227400584692b4e00ec09f830118d628bc21e8d9f1e3e02d407a800107d2043c3fa80d1199d012e2fe804b00232e8c0ad80ca801317f405c8635004610b40bc81950c9e197445188a10fce1f940cc8009006631fc21e857b0dda3afc1b7817d1b3d002605c85fd02f206540cc86350c9e197445087e511461f9c43f889f10322274011842d034e11a4ad3803b027e15ec376820f001210f46cf8f1f01ea00441b7817d8ebe190c46587b6802302d409f803b1406328c1f88011057e05f2004c9c718ae10ec0048ebe833318d4327865d1152219420a89a9076e032a0cac179004610b4a7585fd017218d40ca88a111521f94432819317122e4437683a702261e945cf875f0b22181c87d8146832b17f4025419389960c745bd417d82ba541a068c0d1057e05720bcc191004505de31a8ba3218e422c18c813b01860c145b2415b915221940bc95ae82af181c7d94153815241dc37f82f51ed5051e32185bb0b6a16da075c3b72a7d03a62b38ec681b7184413640b98172008c20f80db125a038c0fd80e90242051c02d825e81b703ac06d802301721114894831b160903ae07580db164d03ae01180b91d6e054a06dc023277202e2063c59910ad02e6011913701b62d0406380db29d62bb43278023085a4f7c58e843d041e2cec31985791abe151444e88a3114203c486b87e70fca082c0b480eb167a055c15a8b390dda22dc388933301721e941b7879d15fa0e84599877708961d8c6e6839b037a1cec12040eb8046170c0c882ea818f036ca758aed1682193c0758b3b1abe227486b8b290046031c019808905d610f41e5844b041605a43ac40eb9652008c07381a1006600a421e820f0dd616040758d9f1e3e03c40b48177144e2ccc1e5844b04ca4c02075c5f104e5036e0ad80db01d6066421b864f00464f7c107831d045a2c8206dc0eb29d6036a0adc0eb019504be1aa8123038903fe32785f301fe438a063c44f018e4af409781110e221c7c14d803121d9055e0a182bc825b0cb41e5947f04ad03ae9ef802281bb003407540d5888e49fa069c41d03f10336341830880ef190403b40c781be0982045c00f061d02262e182d880fb069c044405f8f220532005c2cd001500d619d803480530cec014403d867600f202dc0d50585003e0d3800e80470334045864f00b61844055805f01ba002ca09802300fa016458b8c1f1abe15e444f88192b4e04ecb1881d9079e05a475f8c288117016c06e800b004653ac0c9405b80be01640059413004601f406e94eb16ee193c06685791abe227c40c88a310fe1cac0d38b171876307c4d995a708d217f4376803b027e031c0458c450c0e3ed47d985290dfe09d402d408b80be504c00580dd162e53ac0118b770c9e033403e8059183e)) (q (ReplayFast.packedGroup 6 0x332c2bb863705123e6c7c585cb04e101ee0008825111a208c40c8059198a01cc66886ed15aa170c0048b4100ce199c335816d0ca208142f7807b18d610f403e8107010611ec66585770c6e355c7888fa92b6a30cc0cf91d7033a1bfc64883c90925020e2e1848f016e17446c0858f262101f6000806700b23314668856f1a6a332c2bb8f1123e23ea203dc10d050e458a004c059001101ce000939d19a1019e00091ed19a1017e2e586208013000466894eb1746333c66293bf18663684648808f1952017c63581ab0011017e0008cd1277e0c5c6194059800219a4668403b8d6a341a01ac079094d00ce2b185d6801f003c014c001007e3342013c6d301a9003e1918001001e4e8c1bc8c46804702ac37f400f80024e8401f400d889e1d0408894528017000414a8bf680130c845f840059052000601d8001000a032a000c001006a002c0028033001a3242002d4eb000a0024007800d8b0201dc02f80fd019248ba004c00100160034013802300b20edc20880050c9e10dc00480f1001600042c08269245e289c538873b0c6a43dc28081b7018617bc0b088be804f00340008005004e063c000800d0046001401385f30c9a0edc21b85010646299a011c0290009003600580010066008c0198001000a009c54e8417001617cc0148a6b0c6a348c44f881903ea030c033800d0066000454e84170c6a17cc691889f103207d4061800b0c8e160489887ad1f61019e005800500bf01dc07e82e0804f083c0054021886e0b1a002c067000a009c00780b30066194c6958005004e0084208805f086a221c2b9800f0c9201dc072809501fa461491780ed23a9017e63d8685170d0086002802100be009a033c027000a017e10c800e8043001401380210166003a010c033199e2e8c062844b004200cc38d4021800a00cc5d1816d0bfe194c6358021087a185c1f78d1e804f0014013805f00ce060c007406796a204c4a758bb280bf009c0028a4b0d0a53ac57b4027800a003c0198b411496060c667402383062b42002d4eb000a00040198ad5001616040c18ae101da009a006c57b29162b32002c005001a00140118a8700662b54208800901e2002c07281e70b02081c12c914c800b53ac00240338076162c02f81a7006a019ca75803300fa445c1288b8f0042060c64e406780ce017c03e911700e62d440c1807c80e701f417d85c703062eca033c05f149601f488b8b2705f617d43268af7087a00840b68d130c2e20942c08077111a03f42e8848f23c5017e000805f088a002c073840b001614442c080e70ca621dc6fd8211117e2b6430993bd0179017e17d8067000b00140118a8680b3060c54140058c9e008c02c8ac1000a2b7428880770b02060c07e805f0ad9019e88b800a80bf008c1698a7315c256a444f82071032054202bc6d90735012e03a819c807708940054029a84e002a013c00114e62a1c21b8056801b02cc005c001001e00340258ae10096003c0008add000201cc025800f1582009c000800f0016193c025802927be0012014c001001e012c55a8027001610f4327800f0002012c02f95a9113a435c10680f3041605d40b48df111421f9445187e710fe227c40c88f314e6066c56584692b4e17cc2bc82bf00b604ec1f8815d15b21614014803a804f0004007804b00be009c005857901fe2b2c10183730181001653980051549012e2c5802680534f0c04140278002003c0138acf0016193c56a820501ba357c44e90d7061600a4555852b021100a60078001004e002c10280dd159e193c6af889d21ae0c2c56a819104a5009e000802900e6009c0078ac080531044000800f004e017c0058437028a0592013c027001610dc00080730c9e0034007802915762af431985791abe0c8c2a2889d153203c486b84751be22ada014c02700160004327800d001e10440148adb042a2b1c29580b0805315e4319800b000201cc0138411086e193c00785450cbe03c444e88a921ae219486289a902d20e841d984950a5649ec0cb4027800200a406581650002003c014805f001610dc0134029800200340078029063a2ac2014c00100e6002c007802900960c8c54c404b801e05cc058402980160004039864f001e00a455d8d5f113a435c6f88191156d00a6005864f001e000420882150052064456340298822045c005402788220512005c00129d6003c005858b150d002e000800f001653ac53e8a87275a063a005c001001e53ac53e800b14ee0004007800d150629949ef83291032227c09a8d2280170004007808b001a2a0c0398a79082202fa000c0010452002a008c5852435002e00080230022002c02d80291d6e11142c5812f2202005c01380c7193900a605c86350016012c01495a9113e20640088033087a17cc78f8d9f01e2058c0448023084a00042c2864f0156194c09280c32116035c09d80670fa204b419740678c6a00a4ad4889f1032030c84585f3004618440c892d505924aa45f088d31fc1012e005801100660004025831d00f5012e21e80010b0a02e405586350046170c2f995a91b3e227c0788819024a030c845806703223242013c163190d002e0088033004653ac0058445220244a4025400b802200cc01194eb017218d40658b89005256a444f881900160b244564011800202ac05c86350022193c2c28027087a04ac05a81288077) (q (ReplayFast.packedGroup 6 0x5e40c48f88831b3e740b68f8c831716f42c892551ac900f6263803c8313131401e4187898600f20c1c4c10079060623c803c82ff133401e417d8bee00f20bdc4bb007905e625c803c82ef12dc01e4175896a00f20b9c4b1007905b6257803c82cf12b401e4149895600f2092c6ed007900562258124801b0054006403b8db200ea066c691019905160a29592803f007c0b34141897e00f205dc141087605ac05d8615031902ee1de814901761e2c27141698a32086a0b2c4fd028d058e79d90591cf64244277901e82c31b5c0afc033094d0276051809d005d05460f081a3022d03760a880dc82bb071442a415b882a43620acc1b1051a1f6479b415783ae045c24a847282ab15dc01e415389fe051a0a8c74f0ff9040e15786fe81d703a47d5874f1f7d03a63a5874d1f5103761098fa881ab463411186f68197133c01f40bd807a1b947cc408b811602f406e407d8a6e4a1a02cc50501d200f60658059198a03ac03e80cb00b2054465f863701aa1f248be8c8902a617bc3078603159a33041de81030079054e06580591b3203520a8c0cb00b21eac06a40bf828202fa02cc0590f9a016431c86710b0e0162075c05913364fec3e68cc50197016426780cb063a31c2065c32300b219d49ef8c3a80b300fc02c40b588a61f42045c08b077e0ee4065408b81160ed405a407d80fa2d243e4807d169203ac9ff8b3881d72d2403e815107560edc07586591655054603e8b491b32114ca758aef1f0e05448bb84f3168a103c92d860f14d9054603e8b491b32183c49f40eb996203ac3e4940f01d50536aee848c825f00fc9a7406980d220e40974149a21a1d720a3c2b10dfd03ee051934680bb03ec02e8cb280df01bc01f814701120f349f193f308c5051e01f8149083e051a0a4c275007e4dc492f844108b60e141bf8149029a006c67291832561053635a9238829309d48ca86d5253e532c0a3c3210181051631e803e828756f45fe413f868a242a09ec72b021e410a09ac587007d04be365926c81a3109417481bf05c902f606883b301790496118839681d303a432a89df1149026e6da809a81ff18348a440fb80ba05ac5d540f1859e2d42074c65501d2130c2558e7c81d339c425b905a817f0ef4a72407780ee0c9419080be80cf019c05f831d01fd036e06b831d01f1019e18b832300cd02ce18d8317016502e601f80c08107020ca758ae68107020c2c380b914ce19b404140a78232029a05cc0b9161a020c9ff8b168173036c05c8b1281b710dc041959d24b620941f3840f2ab621444b384f3161502e604180b90f922c5a05cd381010502c633f9490815718ec9f540a191ce2eba04dcd4719d206a46ac40959f02390c0da8ef0811f00a4043c03f018900a61e1802880f700fc3e8407781160c8c059400b801e219c00583d9001d002e09793df007e002c939800f1d6e00149e392a4801704bc03b805b007e003c005841f0156026c05082df249e07240ea81250b2a2032005c12f02f6021c06d800f1d6e001403d800b010e04bc06d800f1d6e01ec002803f00ee161407492a5293e1c94028c79b0f3e1d243a790b880170e8401f811300164c34125805101f604ac09081d901e2157c2f792a50eee1e8c02f80e51176435c8b580de80f7036c097817b010e3adc002916708ae1f1c074801b011e01ea005c113001609f4047c0b9016202d4047809481d31614074818081b705ec02d86ff026a1acc358800f1d6e048c30885bd0032036a09ac12f007e466c91c800f254a0012097c3d507ae04b69ef8000810f01dc02d812d0312062c0e481cd0afa05fc0e2812f0256048409a810d010e452411a826b0dfe080400d807a810f00fc0e4857d02fe06240e280870316071c17487b50d720bdc89d8797027a107c1ed4087884a021c11e937902b104b6096805b0c0e076409f84a5043504fe30393ae827b57ec15b4135894a157410e4131901a0fec173412d80ee016c01f80ab0136028405482df249e07540a48599283220341fd812590d6119a073c0e70816084203bc0e70b0204ac02d807705bd0006000813c807f000401f411780020532089c0012be904460008a84821f0004a8841098002538207fc001182103e60008c7c81eb000467040f380022d4a076c001190903ae0008cae81cb000465e40df8002338a06ec00115a5035e0008cd081ab000466140d180022afa065c001191d03260008c9e818f000456f40c580022b8a060c001188d02fe0008c30817b000454940b980022ffa05ac00117b902ce0008bc4816300045b1409580022f9a045c00117dd02260008c028107000458a407d80022d1a03dc00117ed01ce0008c7480cf0004634405f80022ed202cc00119b500260008cd100ce00243018cce80130dc4000806719a2183c0008059198a01cc66886ed15aa019c335816d0ca20024a94820918d603c43a0807c8013000456a85c300e600245a0805919a2019c333866b02da19442f78cc5104a20ac446807b0f721cec001808300be123c2b0958b0ba23564874405f8ca207942b591e30a1a332c2bb86371af6017c7cd4083800201ec39d88270fce208c02c8cc500e633443768ad50b86019c333816d040a041c2b3856501063c546c0950c810700042e1807300122d043dc80030e62334403386670cd619440f28059198a463444b86af0a96) (ReplayFast.packedGroup 6 0xac40208167008620e436887a700e248040a281631c3a33fc2ac925882c7157c2ab8ce724b1051674d8e1a8087010415382b10d6a1abc35886f504ea058c021814502ee3a0c7318e9f2bc258748dd882d1c3e20e4900855f1d45058e7138e251c4638ac03880452bc258744168e15107248042af8e2c828b051402082a705621ad435782751c9a396c73f825502c320b441c87431d02157c70c87a70d9e3a143dc8e86828b010c02082a705621ad434e827500421204434887110721f8c12a8e4b00e21b443d392011c2e157c729413b8cd6395a031c0711085010615382b1011a1ad435986af0dea09d47aa819702c2020caf0882d1072465c031814504ea1bd4359808d05620a9c35a8f55027601040b086b10306065c35780832bc220b441c919700c620d443781731dfe008435440639cda404c82b806323be0da40de85c322ce1dec0cc41618276010435a808d1eaa0ac435986b104ea47c40b08e6d20d63bf40198f3682c304ec24780410bde1ad40468f550d5e1ac437a867f04ea05140b090ad02fe00cc7804161811a1ad415886b3032e3d540acc69d04ea05020a2c13b00821ad404682b11eaa1abc3588e8d1d2238a416883450042466209dc6b5011a0ac435981971eaa0a9c35786f50d3a09d40a2813b1d1a0506af0883510de030a09dc145027600f4811909d2bc220b441c89d5213e159c77087a70d9e42843dc8140828b04ec83190671cda404caf082d1105a20d441c87f113aa41a42b38ed50f4e4d74367906d24ae056209dc13b20c639b40bd9056827704ec01e817320f904ee73c81671d11010602086b5011a3d5413a82b10d66065c37a86af010657844168839054e04ec6e78e6d2026415c4ea8d5500d23b542b2925882771ad40468f5504ea0ac435981970dea1abc0418135abc203c641a886f01af1a74061c0210901020e0e4906680d306d483440418b5601040468d7880831bd40ce82b1025100ce0d480408043030c034803307ae045c1e983c90d621abc0a286f50742023435981610a520024a75802101061ac4357814500121ad43598815272a038c09d895d15ee168c07840c38b0e01a2041c5a31b42020a034c6f500660f4c1e486b10d5e051419d8181054e0ac41d0808d0d6a1acc34e82750fa2030c06b9007035a40cc117855d0ab620b477380692179035ea75851d0a4e14a4087881501c6073407940c38a3a42bc6fe810f01b6347483f40338dea0604158808d0d6a1acc35786b104ea058c09a8f55032200fc01980c30b7a035c0db80c881af00fc2ec91f1096646a495240c3a15a030c0c1403383221ad404681351eaa0ac435986af0d621bd409d81b3006642b4061c743235242c2019c6f50d621abc359808d056204d435a8f55032204ec0d9803f02c61474019810f01920d0c06140339b0a3a3401e909d025216ac01940c3a9d600fc1d0881501c6030c079863703ee206442f80d700bd06cea75803f0a3a0e840e481830a4e14a408781b30192017c071834301e607dc40c885f01af22f406b83d9079a045c05d80e4832306440b141b7836e0d140b98e28826b072c09a85870aba0a9c2ad830d06ba03e20e5c1350a3a06c42c381ca839b002401090f6839753ac08780c900be2054071800b01e6045c05d80e5079a056a0d8c2b10d661abc37a81b082c7072c0b1416185623a340e4803d02c1072e35886af038e00fa0e4d08102e63a320b1c16303921bd40dc816303921bd4158808d0b0e02820d9ce1302e63aca050ce3d02e63e6a041c51d0106028492d81b2834b069473f81671d3107263e8912701b5058e15382b1011a1ad435986af0dea19fc34182fb07b20f3408b8787033e072430986c902223d2c79f8f471e4238c422b871502e61f1c2ad816283930f34341867f0f0e3baa0dcc1b91165064635986b10b4505de7ff81731ca905866c282b1215e42743338129038605820aac39d1f9503d671c81771f1102aeac890d4811b1bd40aa80f5032202ac9c680ab0d621f3c07a86f502aa31042b9808d056211b207ac5730d661abc8de40ab8dea055435a86af015600fc00480f52b7e0c8c06041c78f924a5a055c6af0d6615cc05586f502aa071c0658008838f0c8c18e818f01964f7c63b41c58e9a06fe0df814902ee39ca0dfd05d030e39fa0dec4990da239740b990128373161c0e141b79dfe0d1484241b582e6061c841418383064214748817320d506ce38a8c448363390c7c881731f4106b6750909902e641e20d5c1ab1cfe3a640b38e7283570694839817b20b9069601e81732119065e7aa8ced008a39b20c1c18320be05dc73a4183830e065a0a6c4dd0b5e05342534083882a104c041417fa13a42042ed8f408283050483a90a3030e3a720a0c14120de05fc73b4141828200f474a416d82da060c7c781491f3d060e0c181751f11068e01680da83130cb4150818882b700fc015800b1a56019a015c08f01e600fc01594eb01ae031402f815b01bd03ce01f80f282d753ac01f805f02d603920d0d11701c614f20b6cf9b1f1605b47d4419d80fe05820cdcf791ef605dc71b4199a0da421c0b98e92832f3a0c0a48e90832b00fc2ad810f0016347430981938bb21f1a0c8c03f01e9063e0658c40831b504c08b417d811e3e1a063c6c902fa031a0c4c231051505e60bc8f9f1f66059c7c74179831a)))) (q (q (ReplayFast.packedGroup 6 0xce01480570ded00a637f80031f850096029812a804319dc00186fe803302bc06c400d8dfe000c8c64009837e020a001c009001a000c231400d80321bd400680090d6a1acc35786b104ea009483c90bf200e0114982882d106a20e43f880211dce15742af81ad213242f415492c72065008683c8275004206b484c82a920661b443d340219b0a09d42ad8555217a291c81982a9116a3a8401e935d004242da012c00d0032161c047803f0b02002c0874021abbe00a200cc6f5001a002400186b50d661abc81d905300320aa47348173207e156c3a1905480331d0c82a855b0abe010a006c00d001243e2006c6b5011a3d5400480030d5e1ac48579049007e0b44006808f00160302006d5c300090026001808d0d6a1acc35786b10dea1a7400687cd003219ac33381c30042028c4be8fab0152045c15494eb1eaa071c13a802505a220b44188839232e21140048f9b033a06e4264811d064e0f0c7bd4009822e09d4004900923be018c1b4816f0b86067c797400984ea00241d491df1ecd008609480210106060c032874300d21ee43c68198804b0b440394021833a02dc2b384050325006600685870031007e68e87c680334734006c01900061ad435986af0d621bd403d8445001a007c882803f0b02043c47685b70b22008408f959f0169007e001803f011a1acc35786b127d6441409e810f003d0036001807b088a006404686b30d5e1ac40069105004a00fc0614025a086007e856879921390036311800300f61114476803f00321ad435986af0d621bd433f8581220a043c2de8021023e013c0d586e101de156c45a8025001a1d8c14b401980061ad435786f5006601ec3e584450b0223b4882810f0032007c010cea50171007e35a86b10b0216ac1b186b30d5e047cacf8095022e181c459802100c2010200cc07b00061ad435880ab0d5e01ec3e580330b02043c6c28445000623b417d86f50d6a1acc358867f006e00e43039121229e045c00f85570a321d8c00c80c902d60ef479a40398b02043c6c2844511da184c05486e1116a010401c81212b3e01840b4925880c304fc06440398abe156408687c724b250d201bc6af0d623f22019c07b0d6a02347aa80030d661abc3588275010a00cc1548037208a41ac814806b0e8620b485888390f7242cc04c806d00e23d0c8f89084806f02143e586b5011a3d5400186b1006e0d8c41e80c8806f000c35a86b30d5e16ac9f59391021d00ce35a808d1eaa000c35986b10dea09d401b8dc3208a399c03291f11e5e00cc77c82b3088a22d42ec85ab09921f1a01bc6b5011a1acc0428f550dea1ac413a80391d22060c8f88f4300c206bc01b40c3a37a043a01cc6b5011a3d5419f87cb00720322042c6b5011a3d542f780030d661abc35886f50cfe09d48219067215a0114982882d232e030c3708e8d010605cc45a808523e2456c0bf91fb035e045a061c2a9204a030c2e180a90c25030e031878d02aa420205ac8b3035502860508f8a80d301a4747407380d608acae6903480d701141ac8105260a0b448564065a06a40f40b98e66808740fc8078fef2c3a3b4a020cffb1ca205cc7f8403980061ad435886810cfe490c062808f076210740c480e480431abc35890971b6205cc74f4003800602d40218041054e1abc2ad802105f20bd481840218082010c2ae82a70ab60c3403280210b0e16040394003816a019402182a705621ad413a80c3007238cc71a961f21c2000a01cc0c30082010c35a86af0dea00e47b1866b0b02065201cc06500720562001c67f0d061e9c03586cf06d220dc00140c380ca010c02086f5018600f43a1855b1f6d030e0208043016a019415382b10d6a09d47198e352c3e20b441c8a470ab6391205ac041008602d42ae8743101102d62ae86af1d81019602180410d661abc7c887430ab63e4a01bc0371b265782021c0650d66010c7c440658d66019402182b11c7101960d886f502f602d4359804100860ce401f87430dea02d435786b30d6a0104021806504ea030c7f987b90abe497c76482f501f1030e359803705a2578441688391aaa3aec08d8815018102d602182b10d6639dc83086af0d66010c83c80430d6a1acc7fa86f50d5e1acc35a80410086019413a80372bc220b441c89d51aaa3b5c2af907a80cb0a9c1588275202e39647ee80372bc220b441a91970fe240741539011056239640bd901500ca09d43a190190f72157c80d8ecf0d9a4d7424c81a70b862942021c2a70d6a1abc37a8275008605cc01c80b51fbe04d481040b5816a010c01c86f502e61ad43578275018620ec4ea909501e2587c3a18ffc816b02d441d80c3a23a010c01c80d6816b01042af86f5008605cc35780b50b0e426476f82f5007e00842c0810f27be01ca05ac0c3008600e437a817300821ad435782750cd61ee405a86cf11363b2c09a8eda816b40047e58edd05a2587c17a8831108a00fc05a832681871bd40218173007a010415382b10d6a1abc13a81a5203e3fdcb0f882d1072275484790930abe3b643d386cf0f724242021c041054e0ac435a86af04ea010c7268e5b1cfe0584b0f4043854e0ac435a86af0dea1a7413a8167008605147258e61008a0502021c04300820ac435a86af0dea21a40618e511c9e074c09d8ceb0c261d0c2d5914f0aae394a061c69d008a030a0a2c2750dea) (ReplayFast.packedGroup 6 0x4c440758021822e00a40a380030bda00cc049805d1e221d3479e81491e71007e08081070256013c017814f01dd005e0808107003a008c01a846f002e00bc00f8057009604cc9888037006a008c2d7805915ae009c9878d1d0041016e0e2806100d1009e0118059002a19fc019802700b501863a1800880b712540cd404b806a008c0838057002e007c080802f08de007402d804b00be15a402c86290dfe3fac09c8233055a1004882815680bf1654988405b8b2a04c4960405782320ba408180ea802f005c149401f820e040400e8035000e00bc09b805100521bfc90480570466007a02bcfb90b7d01460118051006b00f4011805b006a00f4011805702d900d600c803d003a008c388803100be00d4094405f820e057a01ac005006900f6005803c80b7009494340578032005202ac2e901263a940c74053a32a050a000c14d0001012e07f8000808b19a4000404388f6000201fd39d000100f68e68000807750940004039a752000201bc60f000100b63048000805718e400040278f9a0002011c66b000100763338000803718ec000401981961ed2009c001282e00448a0801302324a4469a4013800218eca1e811908fd0046000801108fe05c41bb401180f2087c1bb400f8c1a0002005c587000100163018001802200140d38001005600fc03780f906360224005841f27c600060008005034e00e400783dd025d003e222800e80230dcc005400f80160dcc079800f04ea01c4882800a801f00140d3800b007a0006000800f00c50006007800b000200fc222924700264dc443393f90022010c0444011802600140d394eb26e247bc00c8011001600fc00d80d1000e44e403a81208037002c20594eb088a491c009937110ce00140d3819f23de582c212803f047e298c1a580cd258603dc1bd873b2549004e9239371000a05ac00981130e9e161478840198016160400c873b01cd006600080dc8027000478a401180b6002a007d3df0017002c01f810f044a01aa005c06b000200fc3a082250e5601442c2803f0e5600040928fbe800b045c002943f001e000401f80110016043c395807b217a1d1c85d40118016003c3a08066801f0634002c087001e47cc005803f0182003c002806f01e6002c000803f003200441fe910300250066000803f06420224038943280270224a6d92b1003500460078279000b00fc07c800b062e0302000c00500020a9ca7580130022006400e844511da03cc01f804500bd006600c801d800a0004153801100a9006692380008027004c9b880130002001412d803f00f6068a009c001000a096c009806700020014151802702b6004e000800504b600fc07c86d9002a080c079801129d6017c06280c9087a02fc06f8605000a1b6400a8001000617e2000c0050db20054000937f03764892000c0050db20004037826f02460052000c0110002004c045812e8027000400286d90df224a403b40018002004c00286d900764a7c6f5807680270f8c008c0050db2004400a801300de096c0058076802b1bfc00186f68027008c00880050db200541e78013252a0362009c011002a0f3c08a83550c22029a008c005118e1b6400980030dee0a9c00c80112275006604080188027003c002800b118e1b64a5e92250dfe04a4090801d0026162449340158016019a002c037009600b400280150dfe219c3fc84ff08ca4c3c2de404b800a009c025815b0096001400a8037007e10fc9b891050dfe53140b2815309d613dc2bf82e9023248a494285b680970014016800b083e005401b94eb088a44140a3815307be13ac052809f02ba012c2cc857f0bce179489c923b2729012ea75819f15ad00b600280150259009e01f842b01c6433c29e4015800600dc05686f70da61a2401480a905620014a7580530c26031c016802700960052016d4eb0222067c7988867011d001601b94eb007e008c002802d000602b437b80290d121b4c05880530222067c30980c71e8e1d0c7a440538e420c1c03d402da9d6001401b8023005a067c37f809f227213fc03b844527921ac40c5402d80ee00dc37f84ff09fa014c00280231ad611140168117007e043c0b58f291e4a09dc044402da7921ac46f74005806e00140138077007e01bc05980f8804f000c15880ad0065001601b800500f6009c00180ad0295009e002807b007e00dca7586ff01a613f427580a509ee13fca6280271b5616f2013c7850d3617940809284800b00b4002803700060ac405686f70052009a002c00500ed008e0548022805b019c002c02d0009012e199804a808b00fc0364037807e011401b806100ca01cc2108057055a0684035407380ca011401b80f300e300fc04494eb007e017c1e683d307b201b607280c901760312035c03f01720c5c07c406580c2018e01f80da80c31d044bb4057807e022201bc045007e00dc159808880ab01ec0be40378d6a015402b844508b610749b5824d006e03ec0a884f90041015e02a807b224e019a02ac6b5008a00fc044886700f64f5c12b81091f0d014e01f9492808b09d437f803f00a638d413b8e330d6a466c37c8e450e861d2472180451c79014e13a86ff007e0a341408f4d0d6a466c37c8f6f0e861d247b68f67008b16243da4043a32a33942744025809a0092020c0a3004900f61ef910480730ef41d880ec806f0acc15c80552859)) (q (ReplayFast.packedGroup 4 0x40b640058002002c0104001807a003c002803d000e008c000801e800b00f400280072292008c15b88b5003d001e01e80110016001c0958539005200942a340298b3a00f2003c03d0016001400380910251008e37f800b00520104904401f8016008c00780410b3a00c403e80e9003d00c66ba8d8102ea35e2011c17902da008c05e4025804a00b2017c00f007900b60f580e1012d00a69118016804b002c083856a804300840504017801a010a007c0170016003c8f18091002d003e0078017006e00ac01280fd03d6017a013c0cb000500960058129024e01e4023402181ea05240c38e3a802f003c01f8017006a002c0754017801e1bfa009c55300a9002603c84c92521000603c804d0001001e03c80128007008c00380510dfe000c06a4001819e0002003c0510046001c0129208800f005436c810d002e001c01180350012008408c805a804304ac0498d6b1d4a1d3446c8c0c80131bfc00380230ad218a401b90c1021600d400481190042005434586ff00060014147819e803f3efc7d581751f41001e00380170202041c00e80230ac6007c98881eb02e200c40c2802f004e00b445a81c106ae014a013c09b022d007e00e862b033a008c01a80ea800f16842d7801702160404083801d004600d400f804902e204640e89251000e) (q (ReplayFast.packedGroup 2 0xf40178001000600fc00e8005013a07ac2ca8009229a009a002c003007e00f400e8001001607b40808519001215b2001c001001604a403f812b0006006c016805f01c1000e000800b0252159c01e803b0056000c01c4001800e00540078019001a00bc000800b0ade001415781190025003e00b80078016) (ReplayFast.packedGroup 0 0x8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34831 : (runProg 6 (evenMask 217) (s34831,get4 s34831 0) p34831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h62 h64 h72 h80 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s34831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,Z7537,(R u1 Z3 1)⟩,⟨(R Z721 u80 80),(R Z4463 u62 62),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5406 u62 62),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2262 60),Z6638,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u65 Z128 65),Z3660,Z7771,(R u65 Z128 65)⟩,⟨(R u24 Z995 24),Z4928,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1737 u42 42),Z5588,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2507 113),Z6852,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4131,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1187,Z5079,Z1187,Z1187⟩,⟨Z1865,Z6018,Z1865,Z1865⟩,⟨(R (R Z2680 u120 120) u124 124),Z7267,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z543,Z4296,Z543,Z543⟩,⟨Z1391,Z5226,Z1391,Z1391⟩,⟨(R u103 (R u72 Z2060 72) 103),(R (R Z6326 u16 16) u80 80),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u127 Z3042 127),(R (R Z7439 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3460,Z7600,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),Z5443,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2312 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3760,Z7801,(R u72 Z178 72)⟩,⟨Z1018,Z4960,Z1018,Z1018⟩,⟨Z1800,Z5653,Z1800,Z1800⟩,⟨(R u49 Z2525 49),(R Z6877 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4167,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5106,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1936,Z6082,Z1936,Z1936⟩,⟨Z2779,Z7313,Z2779,Z2779⟩⟩,⟨⟨Z562,Z4331,Z562,Z562⟩,⟨Z1413,Z5263,Z1413,Z1413⟩,⟨(R u106 Z2166 106),Z6386,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7705,(R u1 Z43 1)⟩,⟨Z928,Z4572,Z928,Z928⟩,⟨(R u93 Z1581 93),(R Z5479 u62 62),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨(R u93 Z1070 93),(R Z4989 u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5711,Z1830,Z1830⟩,⟨(R u113 Z2558 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z471,Z4207,Z471,Z471⟩,⟨Z1323,(R Z5146 u62 62),Z1323,Z1323⟩,⟨Z1964,Z6158,Z1964,Z1964⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7372,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4374,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1431 60),Z5318,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2188 106),Z6499,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7475 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R Z7740 u64 64),(R u1 Z90 1)⟩,⟨Z970,(R Z4703 u62 62),Z970,Z970⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5530 u62 62),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6813,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4079,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1140,(R Z5045 u62 62),Z1140,Z1140⟩,⟨Z1848,(R Z5809 u62 62),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z7145,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4248 u62 62),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1356,Z5199,Z1356,Z1356⟩,⟨(R u103 Z2015 103),Z6262,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z2950 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4401,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1464 u124 124),Z5352,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2230,Z6570,Z2230,Z2230⟩,⟨Z3327,Z7494,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z7580,(R u1 Z9 1)⟩,⟨(R Z746 u16 16),Z4474,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),Z5420,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2275,Z6662,Z2275,Z2275⟩⟩,⟨⟨Z141,Z3716,(R Z7775 u64 64),Z141⟩,⟨Z999,Z4937,Z999,Z999⟩,⟨(R u106 Z1755 106),Z5598,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2511 113),Z6856,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4136,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1195 u88 88),Z5089,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1869,Z6030,Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z547,Z4313,Z547,Z547⟩,⟨Z1400,Z5236,Z1400,Z1400⟩,⟨(R u72 Z2069 72),(R (R Z6339 u16 16) u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u60 Z3054 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7609,(R u65 Z30 65)⟩,⟨Z904,Z4534,Z904,Z904⟩,⟨(R u93 Z1533 93),(R Z5452 u62 62),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2322 109),Z6756,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z184 72),Z3764,(R Z7807 u64 64),(R u72 Z184 72)⟩,⟨Z1025,Z4967,Z1025,Z1025⟩,⟨Z1818,(R Z5661 u62 62),Z1818,Z1818⟩,⟨(R u49 Z2530 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4182 u62 62),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z1943,(R Z6098 u64 64),Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z7327,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z567,Z4336,Z567,Z567⟩,⟨Z1419,(R Z5275 u62 62),Z1419,Z1419⟩,⟨(R u106 Z2174 106),Z6406,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3195,(R (R Z7462 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R Z7711 u64 64),(R u65 Z63 65)⟩,⟨Z932,Z4599,Z932,Z932⟩,⟨(R u93 Z1591 93),Z5509,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨(R u93 Z1083 93),Z4997,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5720,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z7085,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z488,Z4212,Z488,Z488⟩,⟨Z1330,(R Z5155 u62 62),Z1330,Z1330⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7379,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z599,Z4378,Z599,Z599⟩,⟨Z1441,Z5328,Z1441,Z1441⟩,⟨Z2199,Z6522,Z2199,Z2199⟩,⟨(R u127 Z3293 127),(R (R Z7480 u16 16) u80 80),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7744,(R u1 Z100 1)⟩,⟨Z980,Z4907,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2475,(R Z6838 u64 64),Z2475,Z2475⟩⟩,⟨⟨Z290,Z4087,Z290,Z290⟩,⟨(R Z1144 u88 88),Z5059,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,(R (R Z5970 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2628,(R (R Z7188 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z512,Z4263,Z512,Z512⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6294 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2979,(R (R Z7416 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4414 u62 62),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1471 29),(R Z5361 u62 62),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2238 u111 111),Z6582,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3339,Z7515,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7588,(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z4496,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z5426,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2283 106),Z6694,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R Z163 u8 8),Z3724,Z7780,(R Z163 u8 8)⟩,⟨Z1003,Z4942,Z1003,Z1003⟩,⟨Z1773,(R Z5606 u62 62),Z1773,Z1773⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4143,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1199 u88 88),Z5093,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6046,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R (R Z7299 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z554,Z4318,Z554,Z554⟩,⟨Z1404,Z5247,Z1404,Z1404⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6350,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3061 60),(R (R Z7448 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7623,Z35⟩,⟨Z908,(R Z4546 u62 62),Z908,Z908⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨Z2329,Z6772,Z2329,Z2329⟩⟩,⟨⟨Z191,Z3829,Z7812,Z191⟩,⟨Z1035,Z4973,Z1035,Z1035⟩,⟨Z1822,(R Z5670 u62 62),Z1822,Z1822⟩,⟨(R u113 Z2550 113),(R Z7000 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4195,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),(R Z5125 u62 62),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,Z6118,Z1949,Z1949⟩,⟨Z2787,Z7346,Z2787,Z2787⟩⟩,⟨⟨Z574,Z4352,Z574,Z574⟩,⟨(R u60 Z1423 60),Z5298,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2178 106),Z6422,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3206 u125 125),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7721,(R u65 Z67 65)⟩,⟨Z941,(R Z4614 u62 62),Z941,Z941⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5515,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2395 45),Z6801,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z270 u8 8),Z4059,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1108 24),Z5006,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1838,(R Z5745 u62 62),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z7099,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4219,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1345,(R Z5181 u62 62),Z1345,Z1345⟩,⟨Z1975,Z6198,Z1975,Z1975⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z606,Z4382,Z606,Z606⟩,⟨Z1447,Z5335,Z1447,Z1447⟩,⟨Z2211,Z6542,Z2211,Z2211⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7484 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z7748,(R u1 Z104 1)⟩,⟨Z986,Z4915,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5549 u62 62),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6842,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z300,Z4104,Z300,Z300⟩,⟨Z1148,Z5064,Z1148,Z1148⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R u56 Z2647 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z524,Z4272,Z524,Z524⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6310 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u106 Z2991 106),(R (R Z7420 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z693 u16 16),Z4427,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1476 29),(R Z5371 u62 62),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2247,Z6602,Z2247,Z2247⟩,⟨Z3357,Z7526,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7593,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4515,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5433,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),Z6739,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3741,(R Z7790 u64 64),(R Z167 u8 8)⟩,⟨(R u24 Z1007 24),Z4953,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1791 u39 39),(R Z5623 u62 62),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),Z6864,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4151,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u24 Z1206 24),Z5102,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6066,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,(R (R Z7303 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z558,Z4325,Z558,Z558⟩,⟨Z1409,(R Z5256 u62 62),Z1409,Z1409⟩,⟨(R u109 Z2122 109),Z6374,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3068 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7694,(R u1 Z39 1)⟩,⟨Z923,Z4556,Z923,Z923⟩,⟨(R u29 Z1564 29),Z5468,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z7833,(R u65 Z226 65)⟩,⟨(R Z1040 u88 88),Z4980,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1826,Z5693,Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z4200,Z455,Z455⟩,⟨Z1304,Z5138,Z1304,Z1304⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨(R u103 Z2829 103),Z7357,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z581,(R Z4364 u62 62),Z581,Z581⟩,⟨Z1427,Z5314,Z1427,Z1427⟩,⟨(R u106 Z2184 106),Z6434,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3242 127),(R (R Z7471 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,Z7734,(R u65 Z71 65)⟩,⟨Z962,Z4676,Z962,Z962⟩,⟨Z1645,Z5522,Z1645,Z1645⟩,⟨(R Z2456 u64 64),Z6808,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z281,Z4066,Z281,Z281⟩,⟨Z1128,(R Z5019 u62 62),Z1128,Z1128⟩,⟨Z1844,(R Z5777 u62 62),Z1844,Z1844⟩,⟨(R u113 Z2605 113),Z7138,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z499,Z4235,Z499,Z499⟩,⟨Z1349,Z5195,Z1349,Z1349⟩,⟨(R u103 Z2007 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2933 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4387,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,Z5342,Z1456,Z1456⟩,⟨Z2223,Z6554,Z2223,Z2223⟩,⟨Z3320,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z7762 u64 64),(R u65 Z118 65)⟩,⟨Z991,Z4924,Z991,Z991⟩,⟨Z1725,Z5572,Z1725,Z1725⟩,⟨(R u49 Z2498 49),Z6848,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4116 u62 62),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 Z1158 24),Z5073,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1861,Z6003,Z1861,Z1861⟩,⟨(R (R Z2676 u120 120) u124 124),Z7240,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z536,Z4278,Z536,Z536⟩,⟨Z1384,Z5222,Z1384,Z1384⟩,⟨(R u56 Z2044 56),(R (R Z6318 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3007 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z714,Z4450,Z714,Z714⟩,⟨(R u93 Z1484 93),(R Z5380 u62 62),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,Z6618,Z2251,Z2251⟩,⟨Z3375,Z7533,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,Z7546,(R u1 Z4 1)⟩,⟨Z722,Z4469,Z722,Z722⟩,⟨(R u93 Z1490 93),(R Z5410 u62 62),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2269 106),(R Z6651 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u65 Z129 65),Z3672,Z7772,(R u65 Z129 65)⟩,⟨(R u24 Z996 24),Z4931,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z1749 106),Z5589,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2508 113),Z6853,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4132,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1191,Z5083,Z1191,Z1191⟩,⟨Z1866,Z6019,Z1866,Z1866⟩,⟨Z2705,(R Z7271 u64 64),Z2705,Z2705⟩⟩,⟨⟨Z544,(R Z4306 u62 62),Z544,Z544⟩,⟨Z1394,Z5229,Z1394,Z1394⟩,⟨(R u103 Z2061 103),(R (R Z6327 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u127 Z3043 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,Z7605,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4529,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5445,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2314 109),Z6750,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3761,(R Z7802 u64 64),(R u72 Z179 72)⟩,⟨Z1019,Z4961,Z1019,Z1019⟩,⟨(R u103 Z1808 103),Z5654,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2526 49),Z6878,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4168,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5109,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1937,Z6086,Z1937,Z1937⟩,⟨Z2780,Z7314,Z2780,Z2780⟩⟩,⟨⟨Z563,Z4332,Z563,Z563⟩,⟨Z1414,(R Z5266 u62 62),Z1414,Z1414⟩,⟨(R u106 Z2171 106),Z6390,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7707,(R u1 Z44 1)⟩,⟨Z929,(R Z4582 u62 62),Z929,Z929⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R u93 Z1076 93),Z4991,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨Z2575,(R (R Z7078 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z476,Z4208,Z476,Z476⟩,⟨Z1325,Z5148,Z1325,Z1325⟩,⟨Z1966,Z6162,Z1966,Z1966⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7374,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4375,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1432 60),Z5321,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2189,Z6502,Z2189,Z2189⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7476 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z7741,(R u1 Z91 1)⟩,⟨Z971,(R Z4704 u62 62),Z971,Z971⟩,⟨(R (R Z1657 u80 80) u88 88),Z5532,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6815,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),Z4082,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1141,(R Z5049 u62 62),Z1141,Z1141⟩,⟨Z1849,(R Z5855 u62 62),Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z7148,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4254,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1357,Z5203,Z1357,Z1357⟩,⟨(R u103 Z2016 103),Z6270,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2961 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1465 u124 124),Z5353,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2235,Z6574,Z2235,Z2235⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,Z7582,(R u1 Z11 1)⟩,⟨(R Z747 u16 16),Z4476,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),Z5421,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2277,Z6674,Z2277,Z2277⟩⟩,⟨⟨Z151,Z3718,Z7776,Z151⟩,⟨(R u24 Z1000 24),Z4938,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u106 Z1756 106),Z5599,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4138,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R Z1196 u88 88),Z5090,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1870,Z6034,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z548,Z4314,Z548,Z548⟩,⟨Z1401,Z5238,Z1401,Z1401⟩,⟨(R u72 Z2071 72),(R (R Z6342 u16 16) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u60 Z3055 60),(R (R Z7445 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7611 u64 64),(R u65 Z31 65)⟩,⟨Z905,Z4535,Z905,Z905⟩,⟨(R u93 Z1534 93),Z5454,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6759,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3774,Z7808,(R u72 Z185 72)⟩,⟨Z1029,Z4968,Z1029,Z1029⟩,⟨Z1819,Z5663,Z1819,Z1819⟩,⟨(R u49 Z2531 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4183 u62 62),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z6106,Z1945,Z1945⟩,⟨(R Z2784 u120 120),(R Z7331 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z568,Z4347,Z568,Z568⟩,⟨(R u60 Z1420 60),Z5279,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2175 106),Z6410,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3198,(R (R Z7463 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,Z7712,(R u65 Z64 65)⟩,⟨Z933,Z4602,Z933,Z933⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5510,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2365 109),Z6793,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z265,Z3881,Z265,Z265⟩,⟨Z1091,(R Z5000 u62 62),Z1091,Z1091⟩,⟨Z1835,(R Z5723 u62 62),Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z7086,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4214,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1335,Z5159,Z1335,Z1335⟩,⟨Z1971,Z6182,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7382 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z600,Z4379,Z600,Z600⟩,⟨Z1442,Z5329,Z1442,Z1442⟩,⟨Z2203,(R Z6530 u64 64),Z2203,Z2203⟩,⟨(R u127 Z3294 127),(R (R Z7481 u16 16) u80 80),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7745,(R u1 Z101 1)⟩,⟨Z983,Z4910,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5540 u62 62),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,Z6839,Z2478,Z2478⟩⟩,⟨⟨Z292,Z4099,Z292,Z292⟩,⟨(R Z1145 u88 88),Z5061,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,Z5974,Z1854,Z1854⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7191 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z518,Z4267,Z518,Z518⟩,⟨Z1368,Z5210,Z1368,Z1368⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z6298 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u106 Z2982 106),(R (R Z7417 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4415 u62 62),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5364,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2240 u111 111),Z6586,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7589,(R u65 Z19 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4506 u62 62),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1502 29),(R Z5429 u62 62),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2293 u124 124),Z6723,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z164 u8 8),Z3733,(R Z7781 u64 64),(R Z164 u8 8)⟩,⟨Z1004,Z4947,Z1004,Z1004⟩,⟨(R Z1787 u39 39),Z5611,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2516 113),Z6861,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4144,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1200,Z5096,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z6050,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2737 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z555,Z4319,Z555,Z555⟩,⟨Z1406,Z5248,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6358,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3062 60),(R (R Z7449 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R Z7626 u64 64),(R u1 Z36 1)⟩,⟨Z920,(R Z4547 u62 62),Z920,Z920⟩,⟨(R u29 Z1554 29),(R Z5462 u62 62),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3830,Z7815,Z194⟩,⟨(R Z1036 u88 88),Z4974,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1823,Z5674,Z1823,Z1823⟩,⟨(R u113 Z2551 113),Z7001,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z5127,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6130,Z1951,Z1951⟩,⟨(R u56 Z2791 56),Z7347,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z575,(R Z4361 u62 62),Z575,Z575⟩,⟨Z1424,(R Z5301 u62 62),Z1424,Z1424⟩,⟨(R u106 Z2180 106),Z6423,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3207 u125 125),(R (R Z7468 u16 16) u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R Z7726 u64 64),(R u65 Z68 65)⟩,⟨Z957,(R Z4615 u62 62),Z957,Z957⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨Z2435,Z6802,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z275 72),Z4060,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u24 Z1111 24),Z5007,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1839,Z5755,Z1839,Z1839⟩,⟨(R u113 Z2602 113),(R Z7127 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z496,Z4220,Z496,Z496⟩,⟨Z1346,(R Z5185 u62 62),Z1346,Z1346⟩,⟨Z1976,Z6202,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z607,Z4383,Z607,Z607⟩,⟨Z1450,(R Z5338 u62 62),Z1450,Z1450⟩,⟨Z2212,Z6543,Z2212,Z2212⟩,⟨Z3317,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7749,(R u65 Z115 65)⟩,⟨Z988,(R Z4919 u62 62),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5553,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z6843,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z314,(R Z4113 u62 62),Z314,Z314⟩,⟨(R u24 Z1153 24),Z5067,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1858,Z5994,Z1858,Z1858⟩,⟨(R u60 Z2648 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z525,Z4273,Z525,Z525⟩,⟨Z1381,Z5216,Z1381,Z1381⟩,⟨Z2030,(R (R Z6311 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u106 Z2992 106),(R (R Z7421 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z694 u16 16),Z4428,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1478 29),Z5373,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u60 Z2248 60),Z6606,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3359,Z7527,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z7595,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2304 45),Z6741,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3756,Z7797,(R u72 Z172 72)⟩,⟨(R u24 Z1008 24),Z4954,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z1796 103),Z5638,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),Z6865,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4152,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5103,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z1917 109),Z6070,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R (R Z7305 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z559,Z4326,Z559,Z559⟩,⟨Z1410,Z5258,Z1410,Z1410⟩,⟨(R u109 Z2128 109),Z6378,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3072 60),(R (R Z7453 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7696 u64 64),(R u1 Z40 1)⟩,⟨Z924,Z4567,Z924,Z924⟩,⟨(R u29 Z1565 29),(R Z5471 u62 62),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R Z7836 u64 64),(R u65 Z227 65)⟩,⟨(R Z1041 u88 88),Z4982,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1827,(R Z5696 u62 62),Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z4203,Z459,Z459⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨Z1961,Z6146,Z1961,Z1961⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7363,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z585,Z4369,Z585,Z585⟩,⟨(R u60 Z1428 60),Z5315,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2185 106),Z6438,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3244 127),(R (R Z7472 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z7735,Z87⟩,⟨Z967,(R Z4686 u62 62),Z967,Z967⟩,⟨(R (R Z1653 u80 80) u88 88),Z5523,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2457 u16 16),Z6809,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z283,Z4068,Z283,Z283⟩,⟨Z1131,Z5023,Z1131,Z1131⟩,⟨Z1845,(R Z5781 u62 62),Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z7140,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4236,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1353,Z5196,Z1353,Z1353⟩,⟨(R u103 Z2009 103),Z6238,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2934 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4388,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1461 u124 124),Z5343,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2224,Z6558,Z2224,Z2224⟩,⟨Z3321,Z7490,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z7765 u64 64),(R u65 Z125 65)⟩,⟨Z992,Z4925,Z992,Z992⟩,⟨(R Z1734 u42 42),(R Z5575 u62 62),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2502 49),Z6849,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4123,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1160,Z5074,Z1160,Z1160⟩,⟨Z1862,Z6007,Z1862,Z1862⟩,⟨(R Z2677 u120 120),Z7243,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z539,Z4280,Z539,Z539⟩,⟨Z1385,Z5223,Z1385,Z1385⟩,⟨(R u56 Z2047 56),(R (R Z6319 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3009 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4451,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),Z5384,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),Z6622,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3378,Z7534,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,Z7553,(R u1 Z7 1)⟩,⟨Z724,Z4471,Z724,Z724⟩,⟨(R u93 Z1491 93),Z5418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2270 106),Z6654,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨(R u65 Z130 65),Z3675,Z7773,(R u65 Z130 65)⟩,⟨Z997,Z4932,Z997,Z997⟩,⟨(R u106 Z1752 106),Z5593,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2509 113),Z6854,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4134,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1192,(R Z5086 u62 62),Z1192,Z1192⟩,⟨Z1867,Z6022,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z7284,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z545,(R Z4307 u62 62),Z545,Z545⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R Z6330 u16 16) u80 80),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R u127 Z3044 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,Z7607,(R u65 Z28 65)⟩,⟨Z883,Z4531,Z883,Z883⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z6751,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3762,Z7803,(R u72 Z180 72)⟩,⟨Z1023,(R Z4964 u62 62),Z1023,Z1023⟩,⟨(R u103 Z1809 103),Z5657,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2528 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4171,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5110,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1940,Z6090,Z1940,Z1940⟩,⟨(R Z2781 u120 120),Z7315,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨Z1416,Z5268,Z1416,Z1416⟩,⟨(R u106 Z2172 106),Z6394,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,Z7709,(R u1 Z45 1)⟩,⟨Z930,(R Z4583 u62 62),Z930,Z930⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5497 u62 62),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6789 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z255,Z3866,Z255,Z255⟩,⟨(R u93 Z1077 93),Z4992,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5715 u62 62),Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4210,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1327,Z5151,Z1327,Z1327⟩,⟨Z1967,Z6170,Z1967,Z1967⟩,⟨(R u56 Z2846 56),(R Z7376 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z593,Z4376,Z593,Z593⟩,⟨(R u60 Z1433 60),Z5322,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2197,Z6510,Z2197,Z2197⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7477 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,Z7742,(R u1 Z92 1)⟩,⟨Z972,Z4904,Z972,Z972⟩,⟨(R (R Z1658 u80 80) u88 88),Z5533,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2472,(R Z6817 u64 64),Z2472,Z2472⟩⟩,⟨⟨(R u72 Z288 72),Z4083,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1142 u88 88),Z5057,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,Z5954,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z7151 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4256,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1358,(R Z5206 u62 62),Z1358,Z1358⟩,⟨(R u103 Z2019 103),Z6278,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2971 u42 42) u62 62),(R (R Z7412 u16 16) u80 80),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4403,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1468 29),Z5357,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u111 111),Z6575,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3333,Z7512,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,Z7586,(R u1 Z12 1)⟩,⟨(R Z748 u16 16),Z4491,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5422,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u106 Z2279 106),Z6678,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z161,Z3719,Z7777,Z161⟩,⟨(R u24 Z1001 24),Z4939,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1761,Z5602,Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4139,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1197 u88 88),Z5091,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z550,Z4316,Z550,Z550⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨(R u72 Z2074 72),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3056 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7612,(R u65 Z32 65)⟩,⟨Z906,Z4536,Z906,Z906⟩,⟨(R u93 Z1535 93),Z5455,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z6760,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3801,Z7809,(R u72 Z186 72)⟩,⟨Z1030,Z4969,Z1030,Z1030⟩,⟨Z1820,Z5666,Z1820,Z1820⟩,⟨(R u49 Z2532 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4184 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z5118,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,(R (R Z6110 u16 16) u80 80),Z1946,Z1946⟩,⟨Z2785,Z7343,Z2785,Z2785⟩⟩,⟨⟨Z569,Z4350,Z569,Z569⟩,⟨Z1421,Z5280,Z1421,Z1421⟩,⟨(R u106 Z2176 106),Z6414,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3199,(R (R Z7464 u16 16) u80 80),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z7713,(R u65 Z65 65)⟩,⟨Z934,Z4603,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5511,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),Z6797,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z267,Z4051,Z267,Z267⟩,⟨Z1095,Z5002,Z1095,Z1095⟩,⟨Z1836,Z5738,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z7089,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨Z1336,Z5160,Z1336,Z1336⟩,⟨Z1972,Z6190,Z1972,Z1972⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z7398 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z601,Z4380,Z601,Z601⟩,⟨Z1444,Z5330,Z1444,Z1444⟩,⟨Z2209,Z6534,Z2209,Z2209⟩,⟨(R u127 Z3300 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z7746,(R u1 Z102 1)⟩,⟨Z984,Z4911,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6840,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z293,Z4100,Z293,Z293⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨Z1855,Z5978,Z1855,Z1855⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7195 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z519,Z4270,Z519,Z519⟩,⟨Z1369,Z5211,Z1369,Z1369⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z6306 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u106 Z2989 106),(R (R Z7418 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4416 u62 62),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5367,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2241 u111 111),Z6594,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3352,Z7520,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7590,(R u65 Z20 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4507 u62 62),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1503 29),Z5431,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2297 45),Z6731,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z165,Z3735,Z7787,Z165⟩,⟨Z1005,(R Z4950 u62 62),Z1005,Z1005⟩,⟨(R Z1788 u39 39),Z5619,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),(R Z6862 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4147,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1203 24),Z5097,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z1906 109),Z6058,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2750 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z556,Z4323,Z556,Z556⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6362,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3066 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7689,(R u1 Z37 1)⟩,⟨Z921,(R Z4548 u62 62),Z921,Z921⟩,⟨(R u29 Z1555 29),Z5464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R Z7816 u64 64),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),(R Z4977 u62 62),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1824,Z5675,Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R Z7030 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z5129,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1953,Z6134,Z1953,Z1953⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7348,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z579,(R Z4362 u62 62),Z579,Z579⟩,⟨Z1425,(R Z5305 u62 62),Z1425,Z1425⟩,⟨(R u106 Z2182 106),Z6426,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3208 u125 125),(R (R Z7469 u16 16) u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R Z7729 u64 64),(R u65 Z69 65)⟩,⟨Z959,(R Z4616 u62 62),Z959,Z959⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5519 u62 62),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2440,Z6803,Z2440,Z2440⟩⟩,⟨⟨(R u72 Z276 72),Z4063,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1114,(R Z5010 u62 62),Z1114,Z1114⟩,⟨Z1840,(R Z5759 u62 62),Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z7129,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z497,Z4231,Z497,Z497⟩,⟨Z1347,Z5193,Z1347,Z1347⟩,⟨(R u103 Z2004 103),Z6210,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2921 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4384,Z611,Z611⟩,⟨Z1451,Z5340,Z1451,Z1451⟩,⟨Z2214,Z6546,Z2214,Z2214⟩,⟨Z3318,(R (R Z7486 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7753 u64 64),(R u65 Z116 65)⟩,⟨Z989,Z4922,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),Z6845,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z317,(R Z4114 u62 62),Z317,Z317⟩,⟨(R u24 Z1154 24),Z5068,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1859,Z5995,Z1859,Z1859⟩,⟨Z2670,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z530,Z4274,Z530,Z530⟩,⟨Z1382,Z5217,Z1382,Z1382⟩,⟨Z2041,(R (R Z6314 u16 16) u80 80),Z2041,Z2041⟩,⟨(R Z2994 u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4432,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1479 29),Z5376,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2249,Z6610,Z2249,Z2249⟩,⟨Z3372,(R Z7530 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7596 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4518,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5438,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2305 45),Z6744,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3758,Z7798,(R u72 Z173 72)⟩,⟨Z1009,Z4955,Z1009,Z1009⟩,⟨(R u103 Z1797 103),(R Z5641 u62 62),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,(R Z6868 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z386 72),Z4155,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5104,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨Z2777,Z7307,Z2777,Z2777⟩⟩,⟨⟨Z560,Z4328,Z560,Z560⟩,⟨Z1411,Z5259,Z1411,Z1411⟩,⟨(R u106 Z2164 106),Z6379,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,Z7697,(R u1 Z41 1)⟩,⟨Z926,Z4568,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5475,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R Z7845 u64 64),(R u65 Z232 65)⟩,⟨Z1042,Z4985,Z1042,Z1042⟩,⟨Z1828,(R Z5700 u62 62),Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z460,Z4204,Z460,Z460⟩,⟨Z1321,Z5142,Z1321,Z1321⟩,⟨Z1962,Z6150,Z1962,Z1962⟩,⟨(R u127 Z2831 127),Z7365,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4370,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1429 60),Z5316,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2186 106),Z6494,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3246 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7736,Z88⟩,⟨Z968,(R Z4687 u62 62),Z968,Z968⟩,⟨(R Z1654 u88 88),Z5526,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6810,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z284 72),Z4071,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1138,(R Z5027 u62 62),Z1138,Z1138⟩,⟨Z1846,Z5802,Z1846,Z1846⟩,⟨(R u113 Z2613 113),Z7143,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4246 u62 62),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1354,Z5197,Z1354,Z1354⟩,⟨(R u103 Z2010 103),Z6242,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2942 u125 125),(R (R Z7407 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z615,Z4399,Z615,Z615⟩,⟨(R Z1462 u124 124),Z5347,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2225,Z6562,Z2225,Z2225⟩,⟨Z3323,Z7491,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,Z7769,(R u65 Z126 65)⟩,⟨Z993,Z4926,Z993,Z993⟩,⟨Z1735,(R Z5579 u62 62),Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z328 72),Z4124,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1167,Z5077,Z1167,Z1167⟩,⟨Z1863,Z6010,Z1863,Z1863⟩,⟨(R Z2678 u124 124),Z7249,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z541,Z4292,Z541,Z541⟩,⟨Z1388,Z5224,Z1388,Z1388⟩,⟨(R u103 Z2057 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u127 Z3037 127),(R (R Z7437 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4452,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5388 u62 62),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),(R Z6626 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3382,Z7535,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z7560 u64 64),(R u1 Z8 1)⟩,⟨(R Z745 u16 16),Z4472,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),Z5419,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2272 106),Z6658,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z139,Z3679,Z7774,Z139⟩,⟨Z998,(R Z4935 u62 62),Z998,Z998⟩,⟨(R u106 Z1753 106),(R Z5596 u62 62),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2510 113),(R Z6855 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4135,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1193,Z5088,Z1193,Z1193⟩,⟨Z1868,(R Z6026 u64 64),Z1868,Z1868⟩,⟨(R u113 Z2713 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z546,(R Z4308 u62 62),Z546,Z546⟩,⟨Z1396,(R Z5233 u62 62),Z1396,Z1396⟩,⟨(R u103 (R u72 Z2065 72) 103),(R (R Z6334 u16 16) u80 80),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R Z3049 u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,Z7608,(R u65 Z29 65)⟩,⟨Z894,Z4532,Z894,Z894⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),Z6755,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z181,Z3763,Z7804,Z181⟩,⟨Z1024,Z4966,Z1024,Z1024⟩,⟨Z1815,Z5658,Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4172,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5113 u62 62),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1941,Z6094,Z1941,Z1941⟩,⟨(R Z2782 u120 120),Z7321,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z565,Z4335,Z565,Z565⟩,⟨(R u60 Z1417 60),Z5271,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2173 106),(R Z6398 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7461 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,Z7710,(R u65 Z62 65)⟩,⟨Z931,(R Z4584 u62 62),Z931,Z931⟩,⟨(R u93 Z1590 93),(R Z5501 u62 62),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z256,Z3868,Z256,Z256⟩,⟨(R u93 Z1082 93),Z4993,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z5719,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z7084,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z486,Z4211,Z486,Z486⟩,⟨Z1329,Z5152,Z1329,Z1329⟩,⟨Z1968,(R (R Z6174 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7378,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z594,Z4377,Z594,Z594⟩,⟨Z1440,(R Z5325 u62 62),Z1440,Z1440⟩,⟨Z2198,Z6518,Z2198,Z2198⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z7743,(R u1 Z99 1)⟩,⟨Z979,Z4906,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,Z6831,Z2473,Z2473⟩⟩,⟨⟨(R u72 Z289 72),Z4084,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1143 u88 88),Z5058,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,Z5958,Z1852,Z1852⟩,⟨Z2626,(R Z7166 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z506,Z4258,Z506,Z506⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨(R u103 Z2022 103),(R Z6291 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u106 Z2978 106),(R (R Z7415 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4404,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1469 29),Z5358,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2237 u111 111),Z6578,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3335,Z7513,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R Z7587 u64 64),(R u1 Z16 1)⟩,⟨Z750,Z4495,Z750,Z750⟩,⟨Z1500,Z5425,Z1500,Z1500⟩,⟨(R u106 Z2281 106),Z6690,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R Z162 u8 8),Z3722,Z7778,(R Z162 u8 8)⟩,⟨(R u24 Z1002 24),Z4941,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6859,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4140,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1198 u88 88),Z5092,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z6042 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2731 u125 125),(R (R Z7298 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z551,Z4317,Z551,Z551⟩,⟨Z1403,(R Z5245 u62 62),Z1403,Z1403⟩,⟨Z2083,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2083,Z2083⟩,⟨(R u60 Z3060 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7622 u64 64),(R u65 Z34 65)⟩,⟨Z907,(R Z4545 u62 62),Z907,Z907⟩,⟨(R u93 Z1536 93),Z5458,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6764 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z187,Z3823,(R Z7811 u64 64),Z187⟩,⟨Z1031,Z4970,Z1031,Z1031⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u113 Z2549 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4192,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z5122,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z6114,Z1948,Z1948⟩,⟨(R Z2786 u120 120),Z7345,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z573,Z4351,Z573,Z573⟩,⟨(R u60 Z1422 60),(R Z5283 u62 62),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2177 106),Z6418,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3205 u125 125),(R (R Z7466 u16 16) u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R Z7717 u64 64),(R u65 Z66 65)⟩,⟨Z936,Z4604,Z936,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5512,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2386 45),Z6799,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z268 u8 8),Z4055,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1107 24),Z5003,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1837,(R Z5741 u62 62),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7097,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4216,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1344,(R Z5163 u62 62),Z1344,Z1344⟩,⟨Z1974,Z6194,Z1974,Z1974⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7400 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z605,Z4381,Z605,Z605⟩,⟨Z1445,Z5334,Z1445,Z1445⟩,⟨Z2210,Z6538,Z2210,Z2210⟩,⟨Z3306,(R (R Z7483 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R Z7747 u64 64),(R u1 Z103 1)⟩,⟨Z985,Z4912,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5545,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6841,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z298,Z4103,Z298,Z298⟩,⟨(R Z1147 u88 88),Z5063,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1856,Z5986,Z1856,Z1856⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7196 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z522,Z4271,Z522,Z522⟩,⟨Z1370,Z5212,Z1370,Z1370⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6307 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2990,(R (R Z7419 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z692 u16 16),Z4423,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1475 29),Z5368,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2242,(R Z6598 u64 64),Z2242,Z2242⟩,⟨Z3353,(R Z7521 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7592,(R u65 Z21 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4508 u62 62),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1505 29),Z5432,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2298 45),Z6734,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3738,Z7788,(R Z166 u8 8)⟩,⟨(R u24 Z1006 24),Z4952,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1789,Z5620,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z6863,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4148,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5100 u62 62),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6062,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,(R (R Z7302 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z557,Z4324,Z557,Z557⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨(R u109 Z2121 109),Z6366,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,Z7690,(R u1 Z38 1)⟩,⟨Z922,Z4555,Z922,Z922⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R Z7826 u64 64),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z4979,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1825,(R Z5678 u62 62),Z1825,Z1825⟩,⟨(R u113 Z2553 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4199,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1299 93),(R Z5136 u62 62),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,Z6138,Z1956,Z1956⟩,⟨(R u127 Z2828 127),Z7354,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z580,(R Z4363 u62 62),Z580,Z580⟩,⟨(R u60 Z1426 60),Z5313,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2183 106),Z6430,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3209 u125 125),(R (R Z7470 u16 16) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7733,(R u65 Z70 65)⟩,⟨Z960,Z4675,Z960,Z960⟩,⟨Z1639,Z5521,Z1639,Z1639⟩,⟨Z2446,(R Z6805 u64 64),Z2446,Z2446⟩⟩,⟨⟨(R u72 Z277 72),Z4065,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1127,Z5015,Z1127,Z1127⟩,⟨Z1843,Z5774,Z1843,Z1843⟩,⟨(R u113 Z2604 113),(R Z7136 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4232,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1348,Z5194,Z1348,Z1348⟩,⟨(R u103 Z2006 103),Z6218,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2927 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4386,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,Z5341,Z1453,Z1453⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,⟨Z3319,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7760,(R u65 Z117 65)⟩,⟨(R u24 Z990 24),Z4923,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1712,(R Z5557 u62 62),Z1712,Z1712⟩,⟨(R u49 Z2497 49),(R Z6847 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4115 u62 62),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u24 Z1155 24),(R Z5071 u62 62),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z7210,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z531,Z4276,Z531,Z531⟩,⟨Z1383,(R Z5220 u62 62),Z1383,Z1383⟩,⟨(R u56 Z2042 56),(R (R Z6315 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2999,(R (R Z7434 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z696,Z4447,Z696,Z696⟩,⟨(R u29 Z1483 29),Z5377,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2250 60),Z6614,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3373,Z7532,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7598,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4519,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5441 u62 62),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),Z6745,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3759,Z7799,(R u72 Z174 72)⟩,⟨Z1017,Z4957,Z1017,Z1017⟩,⟨(R u103 Z1798 103),(R Z5645 u62 62),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2524 49),Z6875,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4156,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u24 Z1212 24),Z5105,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1930,Z6078,Z1930,Z1930⟩,⟨Z2778,Z7311,Z2778,Z2778⟩⟩,⟨⟨Z561,Z4330,Z561,Z561⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨(R u106 Z2165 106),Z6382,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R Z7704 u64 64),(R u1 Z42 1)⟩,⟨Z927,Z4571,Z927,Z927⟩,⟨(R u93 Z1580 93),Z5476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R Z7847 u64 64),(R u65 Z233 65)⟩,⟨(R u29 Z1057 29),Z4986,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1829,Z5708,Z1829,Z1829⟩,⟨(R u113 Z2557 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z465,Z4206,Z465,Z465⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨Z1963,Z6154,Z1963,Z1963⟩,⟨(R u103 Z2832 103),Z7370,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z588 u16 16),Z4371,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,Z5317,Z1430,Z1430⟩,⟨(R u106 Z2187 106),Z6498,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,Z7738,(R u1 Z89 1)⟩,⟨Z969,(R Z4688 u62 62),Z969,Z969⟩,⟨(R Z1655 u80 80),Z5527,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6811,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4075,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1139,Z5042,Z1139,Z1139⟩,⟨Z1847,(R Z5805 u62 62),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7144 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,(R Z4247 u62 62),Z502,Z502⟩,⟨Z1355,Z5198,Z1355,Z1355⟩,⟨(R u103 Z2013 103),Z6258,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2946,(R (R Z7408 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z616 u80 80),Z4400,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1463 u124 124),(R Z5350 u62 62),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2229,(R Z6566 u64 64),Z2229,Z2229⟩,⟨Z3326,Z7492,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,Z7770,(R u65 Z127 65)⟩,⟨(R u24 Z994 24),Z4927,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1736 u42 42),Z5587,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2506 113),Z6851,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4126,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1186,Z5078,Z1186,Z1186⟩,⟨Z1864,Z6014,Z1864,Z1864⟩,⟨(R (R Z2679 u120 120) u124 124),Z7257,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z542,Z4295,Z542,Z542⟩,⟨Z1390,Z5225,Z1390,Z1390⟩,⟨(R u103 Z2058 103),(R (R Z6323 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u127 Z3038 127),(R (R Z7438 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4462 u62 62),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z5403,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2261 60),Z6630,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34831 ok34831)
