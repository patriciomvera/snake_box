import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s41883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1693418338862825560) (lf 6789194529629104635916) (lf 155653)) (node (lf 1351717) (lf 1143997876692082712) (lf 8560262135479863541828) (lf 1351717)) (node (lf 1548467) (lf 9298077831044803428376) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 1130511268676403222) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 40133852274697) (lf 3326211) (lf 1153003977911222292) (lf 40133852274697)) (node (lf 26941055082509) (lf 819754099167117364) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620096901296) (lf 1144031961552699420) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876131) (lf 1044931880975925296) (lf 1876131) (lf 1876131))) (node (node (lf 26939175837705) (lf 3375425) (lf 1153012775078117412) (lf 26939175837705)) (node (lf 7583703087) (lf 1080987063388209219) (lf 7583703087) (lf 7583703087)) (node (lf 15638012041) (lf 8855337975369133785142) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825410071) (lf 3506553) (lf 1153051258119880742) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 8855247882485865283600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1107970729612066824) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 8560036922513145774088) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1335443) (lf 14020088513050138345532) (lf 8560262104693537964044) (lf 1335443)) (node (lf 6912663591) (lf 112155286855708) (lf 1153049061244076102) (lf 6912663591)) (node (lf 4362575925) (lf 810743593928343580) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019))) (node (node (lf 900803498022609028) (lf 3211535) (lf 8781478922788425629716) (lf 900803498022609028)) (node (lf 97318390243469) (lf 963877534855512118) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758963909) (lf 9297969755648862617644) (lf 13758963909) (lf 13758963909)) (node (lf 7315693637) (lf 972878684984377400) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 3342663) (lf 9076626836764408348708) (lf 12013707411)) (node (lf 106114751783057) (lf 684626310076760080) (lf 106114751783057) (lf 106114751783057)) (node (lf 12249124504285601153036) (lf 8265060189303468556360) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091565) (lf 1099009161364930670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 101715094462601) (lf 3506559) (lf 7969885249331675054128) (lf 101715094462601)) (node (lf 105015777091751) (lf 9298023783451228373008) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482261) (lf 891797947766325260) (lf 16443482261) (lf 16443482261)) (node (lf 111830139851395719213236274) (lf 8781478916191355863048) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13221568645) (lf 141304358953183) (lf 6125057700878335901710) (lf 13221568645)) (node (lf 7046897703) (lf 139651063988252) (lf 9076870068527682142312) (lf 7046897703)) (node (lf 1564735) (lf 1080962874132037660) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 140748495216676) (lf 1843421) (lf 1843421))) (node (node (lf 95117487743115) (lf 3211559) (lf 6789149499130388987926) (lf 95117487743115)) (node (lf 61026184060967) (lf 1080969474624847936) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503777927) (lf 7379508373079091216430) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 1044942876092203076) (lf 7449944167) (lf 7449944167))) (node (node (lf 12147925139) (lf 3473755) (lf 9076861023945032040484) (lf 12147925139)) (node (lf 12148170899) (lf 819734300642738192) (lf 12148170899) (lf 12148170899)) (node (lf 1958111) (lf 9372026976508780085344) (lf 1958111) (lf 1958111)) (node (lf 69826572574767) (lf 9002641686692668473352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6241361933) (lf 918813493921603600) (lf 1153052358302613552) (lf 6241361933)) (node (lf 31339772813337) (lf 9371909838938003128336) (lf 31339772813337) (lf 31339772813337)) (node (lf 103366625961301253300994070) (lf 1130512367651176462) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 8707908112678497615880) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2617434119) (lf 141304224686273) (lf 7305793436785970806798) (lf 2617434119)) (node (lf 3154485291) (lf 1080958479508570156) (lf 3154485291) (lf 3154485291)) (node (lf 17114325167) (lf 1135012667535654940) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1071947981182058534) (lf 17114587351) (lf 17114587351))) (node (node (lf 96216999387275) (lf 3391797) (lf 8560172038198548529174) (lf 96216999387275)) (node (lf 96218744414351) (lf 1144024269602144328) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147973) (lf 7379517383576880857140) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1130533262130511942) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879239) (lf 3162479) (lf 8781478932684030279718) (lf 118207768879239)) (node (lf 93091568025198314593222676) (lf 8264916043329066860560) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1974417) (lf 828747552714588168) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 8559964864919107715080) (lf 1974385) (lf 1974385))) (node (node (lf 1946361873) (lf 83567380234264) (lf 8707908139066776682552) (lf 1946361873)) (node (lf 101717107974297) (lf 1134990677302804504) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 891797948303196180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 8707502790911056789516) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1106053) (lf 1693417238545760312) (lf 9002803818478277361676) (lf 1106053)) (node (lf 99517413499013) (lf 107214061027356) (lf 8781695121958818873412) (lf 99517413499013)) (node (lf 1564851) (lf 9371954879332323426328) (lf 1564851) (lf 1564851)) (node (lf 14564270233) (lf 1062934734277804054) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432583) (lf 3514795) (lf 8560027921910960783380) (lf 84122371432583)) (node (lf 59926403915789) (lf 918833290969448500) (lf 59926403915789) (lf 59926403915789)) (node (lf 614467) (lf 1135039055815114780) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1071953478740197424) (lf 1892515) (lf 1892515))) (node (node (lf 9731956877) (lf 3547567) (lf 7969786163542802956324) (lf 9731956877)) (node (lf 3288702993) (lf 1135030264486920288) (lf 3288702993) (lf 3288702993)) (node (lf 15772262603) (lf 8855401025763917086774) (lf 15772262603) (lf 15772262603)) (node (lf 62129722712109) (lf 1099005862830047336) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1677893641) (lf 3375485) (lf 1153056755678101542) (lf 1677893641)) (node (lf 65424767508519) (lf 7379517363785671557136) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443449555) (lf 698136016963354636) (lf 16443449555) (lf 16443449555)) (node (lf 141303419347177) (lf 1153012773199069192) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 872488965) (lf 141304224653501) (lf 8781695091172493295628) (lf 872488965)) (node (lf 1035927981531652258) (lf 123151745048604) (lf 8707908156658962727000) (lf 1035927981531652258)) (node (lf 4094074925) (lf 918829986595848220) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130522264732368932) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 3162391) (lf 8707836061681529323540) (lf 13624254603)) (node (lf 130304007577741) (lf 1080963977066709046) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931077) (lf 8855301941074556616748) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 1062950677531951160) (lf 6778560549) (lf 6778560549))) (node (node (lf 1220629) (lf 3440973) (lf 8560172045895129923620) (lf 1220629)) (node (lf 132504104607917) (lf 6715299469142098378768) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832738501) (lf 9298167929425630068808) (lf 14832738501) (lf 14832738501)) (node (lf 130307497500845) (lf 1130538762775740532) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119307280490633) (lf 79169333723152) (lf 8560262124484747264048) (lf 119307280490633)) (node (lf 135802102669463) (lf 8265042144118633463824) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854691476) (lf 1062934733606715404) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074183301) (lf 9445881521099734106334) (lf 9002749776382260445198) (lf 11074183301)) (node (lf 7046832165) (lf 878300894926897196) (lf 1153056760107286632) (lf 7046832165)) (node (lf 8523358271) (lf 900819985864507420) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 1130500274633703462) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835717) (lf 3424553) (lf 6789194535126662774806) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 1144019869408149568) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 8264961095818015064110) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1071964473856475204) (lf 7449927719) (lf 7449927719))) (node (node (lf 12147925125) (lf 3408225) (lf 1153055656032239652) (lf 12147925125)) (node (lf 8929043885775664726162) (lf 963849490866077712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040648847) (lf 698136016694919176) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 7305550239107557474312) (lf 16175194343) (lf 16175194343))) (node (node (lf 778255) (lf 1008895936393117712) (lf 7305793459875714990136) (lf 778255)) (node (lf 466999) (lf 9298239956233342550032) (lf 466999) (lf 466999)) (node (lf 119311441748119) (lf 1071941932995690510) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 1153049057083326472) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 10134560903) (lf 1157564759124345024) (lf 8560181040999756775438) (lf 10134560903)) (node (lf 7181033515) (lf 1144008874291871788) (lf 7181033515) (lf 7181033515)) (node (lf 106115691389105) (lf 1008916274136809500) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321433) (lf 1130538757541249062) (lf 15101321433) (lf 15101321433))) (node (node (lf 11745239183) (lf 3408183) (lf 8707908120375079010326) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 1008918479804039244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13490512009) (lf 9298023803242437673012) (lf 13490512009) (lf 13490512009)) (node (lf 7584161865) (lf 140750777180230) (lf 7584161865) (lf 7584161865))) (node (node (lf 819738705199775878) (lf 3408241) (lf 7305793449980110340134) (lf 819738705199775878)) (node (lf 134702322573477) (lf 6715398548333900709904) (lf 134702322573477) (lf 134702322573477)) (node (lf 16175079629) (lf 891797947497889800) (lf 16175079629) (lf 16175079629)) (node (lf 62129722695729) (lf 6493992579054663139336) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6510092317) (lf 810737553325326360) (lf 1153049060304551992) (lf 6510092317)) (node (lf 105565532897460) (lf 6715398552731947221016) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348809) (lf 1130531059751780372) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 8707538819708075819020) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1597573) (lf 2072827) (lf 9076626823570268815372) (lf 1597573)) (node (lf 1026919682631049378) (lf 100060054863900) (lf 1153051260133146692) (lf 1026919682631049378)) (node (lf 1466539) (lf 864785690750451740) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 747687708499165220) (lf 778315) (lf 778315))) (node (node (lf 110510650499205) (lf 3227913) (lf 8560036929110215540756) (lf 110510650499205)) (node (lf 90673421238059478307651596) (lf 1008913530995081268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 7084333445201925619756) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1107982273611743280) (lf 1990851) (lf 1990851))) (node (node (lf 97316510998665) (lf 3260741) (lf 9002803831672416895012) (lf 97316510998665)) (node (lf 62125695672337) (lf 1135039058432458864) (lf 62125695672337) (lf 62125695672337)) (node (lf 15772246155) (lf 9371954895824997842998) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 140753058881640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 48929945329673) (lf 3473789) (lf 8781478938181588418608) (lf 48929945329673)) (node (lf 65424633159703) (lf 8855256889685120040976) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443400341) (lf 1130493675819008012) (lf 16443400341) (lf 16443400341)) (node (lf 141303419347121) (lf 7969786148149640167432) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1409392645) (lf 9335178535360133824700) (lf 9003074034455920082956) (lf 1409392645)) (node (lf 3288653861) (lf 131952334995484) (lf 9003074076237361938520) (lf 3288653861)) (node (lf 8389107757) (lf 1135002771930857500) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 1130533259848810532) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 24740957921293) (lf 3359007) (lf 9076861015148939018260) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 1144014369366499382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027664485213765386246) (lf 8265060173910305767468) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 1098979474550980664) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465157) (lf 3424599) (lf 8707755005684329529380) (lf 29139004465157)) (node (lf 1080961229026328720) (lf 7895891089861657165840) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130305886822541) (lf 8265105227498765598796) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 140754334695542) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 972861642219094152) (lf 783715955024183312) (lf 8707908134668730171440) (lf 972861642219094152)) (node (lf 135802505322663) (lf 7896125277042280857616) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 140754333827084) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 8560181037701221892104) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1105927) (lf 9408965512754617893054) (lf 8560036925811680657422) (lf 1105927)) (node (lf 3825606665) (lf 900814494413422636) (lf 1153056760375722092) (lf 3825606665)) (node (lf 516143) (lf 1080963973643681820) (lf 516143) (lf 516143)) (node (lf 794719) (lf 1130511269750145062) (lf 794719) (lf 794719))) (node (node (lf 918828891648401546) (lf 3391789) (lf 9076590800270807924758) (lf 918828891648401546)) (node (lf 91277957943850287122137102) (lf 963880282359513160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259986953) (lf 8265042160611307880494) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375))) (node (node (lf 5838675991) (lf 3514795) (lf 8560081975002093977638) (lf 5838675991)) (node (lf 64324987412517) (lf 1143993478645252112) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843405) (lf 698140414741495816) (lf 1843405) (lf 1843405)) (node (lf 17114718443) (lf 9076437670186895654920) (lf 17114718443) (lf 17114718443))) (node (node (lf 532509) (lf 1080943082922860560) (lf 8560181064089500958776) (lf 532509)) (node (lf 3825639449) (lf 810731499300290584) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 140747891392526) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 9076897037348888281096) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208351879) (lf 1157563658807279808) (lf 8707908115977032499214) (lf 11208351879)) (node (lf 15772000427) (lf 864786796906020910) (lf 15772000427) (lf 15772000427)) (node (lf 141300197728441) (lf 963882476215304220) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821465) (lf 828759096714264624) (lf 17248821465) (lf 17248821465))) (node (node (lf 1187857) (lf 3522871) (lf 1153051257046138902) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1135019264605519939) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564270277) (lf 9298059832039456702516) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 1062968269717995608) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 963870386017198214) (lf 3539313) (lf 8560181054193896308774) (lf 963870386017198214)) (node (lf 134702591025301) (lf 7895990169053459496976) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101141137) (lf 1044920334828765192) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792662138928) (lf 8707601867903835865096) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 303139) (lf 878307490654584856) (lf 1153052358839484472) (lf 303139)) (node (lf 516157) (lf 8264952076524132401176) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 738675561106538518) (lf 6510288969) (lf 6510288969)) (node (lf 7986913337) (lf 6789140486433576091660) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 8560172032700990390284) (lf 1597575)) (node (lf 1368103) (lf 107215269134364) (lf 1153040265150922822) (lf 1368103)) (node (lf 2056363) (lf 1008900880973791260) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1130500274499485732) (lf 1810635) (lf 1810635))) (node (node (lf 7379382255801213173892) (lf 3244301) (lf 9002803822876323872788) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 1144013272338382900) (lf 97318390292621) (lf 97318390292621)) (node (lf 11953832472922519257092) (lf 8855220876281263800364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315726437) (lf 882806692436803640) (lf 7315726437) (lf 7315726437))) (node (node (lf 792713258540826760) (lf 3211591) (lf 8560118002699601379364) (lf 792713258540826760)) (node (lf 62126769446929) (lf 1144046259834699888) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132458639373) (lf 8265105220901695832128) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104127639725) (lf 1130537662727225452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5973155865) (lf 3383707) (lf 7305793455477668479024) (lf 5973155865)) (node (lf 93696104703966975552176150) (lf 7527136352371890192400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564237461) (lf 1130500272888872972) (lf 14564237461) (lf 14564237461)) (node (lf 16175145137) (lf 1153018270757289992) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 4630814725) (lf 14093884496544902398014) (lf 6124994650483552600078) (lf 4630814725)) (node (lf 3825606695) (lf 138546787147804) (lf 9076897081329353392216) (lf 3825606695)) (node (lf 16980123837) (lf 900818886352863260) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 1130537657895387172) (lf 6510321693) (lf 6510321693))) (node (node (lf 80999653353768227677749252) (lf 3178789) (lf 8560027923010472411158) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 963875884313002048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430052551) (lf 8265105209906579554348) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182836929063844724740) (lf 3277145) (lf 9003056033251550101540) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 9371630615761105649680) (lf 3691421747) (lf 3691421747)) (node (lf 1663119) (lf 8855446079352376918102) (lf 1663119) (lf 1663119)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 864780748316999696) (lf 9003074054247129382960) (lf 1269907)) (node (lf 9076653869361651925142) (lf 9371864802941729341456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 792718756098211854) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 8560262102494514708488) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764803079) (lf 141304358904033) (lf 9076590795872761413646) (lf 4764803079)) (node (lf 10920940896786848202788) (lf 918841537910636588) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12953575599) (lf 918839882200645660) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431))) (node (node (lf 3154255887) (lf 3359023) (lf 8560117995003019984918) (lf 3154255887)) (node (lf 105015240155303) (lf 1008916280780783688) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333745161) (lf 8265105211006091182126) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 1130522267014070342) (lf 16040911047) (lf 16040911047))) (node (node (lf 84023517546404981246148614) (lf 3342691) (lf 1153018272770555942) (lf 84023517546404981246148614)) (node (lf 64324987297813) (lf 7084324422609508073488) (lf 64324987297813) (lf 64324987297813)) (node (lf 1974473) (lf 747682759421771784) (lf 1974473) (lf 1974473)) (node (lf 140203773452463) (lf 8707529810309797806088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 794649) (lf 1135014318145765392) (lf 8560262128882793775160) (lf 794649)) (node (lf 532537) (lf 918817891967795224) (lf 532537) (lf 532537)) (node (lf 135804116066455) (lf 792718756500865044) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 6789041407241773760524) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 6789077440436839301140) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 1008913530592428078) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9445602264933595545776) (lf 1144026463994478620) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892581) (lf 891809493645049904) (lf 1892581) (lf 1892581))) (node (node (lf 1140973577) (lf 3473723) (lf 8560036937906308562980) (lf 1140973577)) (node (lf 26941189365777) (lf 1008923977362178134) (lf 26941189365777) (lf 26941189365777)) (node (lf 119310502109321) (lf 9371954894725486215220) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1130537661385048152) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745439023113) (lf 3375481) (lf 9003056034351061729318) (lf 13745439023113)) (node (lf 9002857885867424759972) (lf 7379508356586416799760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1071941932593037320) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 1153011673687425032) (lf 16175194349) (lf 16175194349))) (node (node (lf 1351843) (lf 1008913529116033048) (lf 7969885260326791331908) (lf 1351843)) (node (lf 516139) (lf 7896107267041817853976) (lf 516139) (lf 516139)) (node (lf 15101272279) (lf 1130500273559961622) (lf 15101272279) (lf 15101272279)) (node (lf 7852597337) (lf 6494001588452941152268) (lf 7852597337) (lf 7852597337)))))) (node (node (node (node (node (lf 90119) (lf 1693418338862825528) (lf 7969786150348663422988) (lf 90119)) (node (lf 3557138469) (lf 94568939094044) (lf 8707836088069808390212) (lf 3557138469)) (node (lf 1548459) (lf 8265105198911463276568) (lf 1548459) (lf 1548459)) (node (lf 119311441666201) (lf 1130512368188047382) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 4899086345) (lf 3416479) (lf 6125057704176870785044) (lf 4899086345)) (node (lf 59926672416805) (lf 878301994975412276) (lf 59926672416805) (lf 59926672416805)) (node (lf 1597507) (lf 1080987063388209180) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1130531061630828592) (lf 1925351) (lf 1925351))) (node (node (lf 3288473613) (lf 3408193) (lf 6789194542823244169252) (lf 3288473613)) (node (lf 62126769446959) (lf 1080987068958376032) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107668906121) (lf 9298059833138968330294) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 1130533264412213352) (lf 15772246187) (lf 15772246187))) (node (node (lf 5972893719) (lf 3539321) (lf 1153052357631524902) (lf 5972893719)) (node (lf 1499191) (lf 9297969740255699828752) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 8707610875103090622472) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 1597587) (lf 114852565098911132447113276) (lf 8707836057283482812428) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 112163272884252) (lf 9076861042636729712710) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 819750793317302300) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3244303) (lf 1153022669609173012) (lf 1006739467)) (node (lf 130304007577765) (lf 1008906383028650038) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713432342661) (lf 8264961094718503436332) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1130522266074546232) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161191059) (lf 3375433) (lf 1153022670682914852) (lf 14161191059)) (node (lf 132504104607919) (lf 6346364587667236257808) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939107644646129676) (lf 8265105225299742343240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 1130537662861443182) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307280507017) (lf 3539327) (lf 8560181059691454447664) (lf 119307280507017)) (node (lf 105015777091735) (lf 9371810759746200797200) (lf 105015777091735) (lf 105015777091735)) (node (lf 16443285653) (lf 1130512367516958732) (lf 16443285653) (lf 16443285653)) (node (lf 16577896691) (lf 1153022668803866632) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000375941) (lf 141304358953151) (lf 6493992582353198022670) (lf 10000375941)) (node (lf 7046750217) (lf 783720904101576748) (lf 1153052362060709992) (lf 7046750217)) (node (lf 4362592311) (lf 1135006070465789980) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 140754334023716) (lf 16980386013) (lf 16980386013))) (node (node (lf 112709673787531) (lf 3227943) (lf 8560036930209727168534) (lf 112709673787531)) (node (lf 61026184060943) (lf 1080969471201927232) (lf 61026184060943) (lf 61026184060943)) (node (lf 8486466154191170060422) (lf 8264952088618760306734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190661) (lf 3490139) (lf 1153051257985663012) (lf 99516071190661)) (node (lf 16308936883) (lf 864770297587531792) (lf 16308936883) (lf 16308936883)) (node (lf 1958031) (lf 9372081019704308629600) (lf 1958031) (lf 1958031)) (node (lf 13503521126143666995246) (lf 6051171642093026263048) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6241624093) (lf 918841536031588368) (lf 9076897059339120836656) (lf 6241624093)) (node (lf 3825655861) (lf 8855446040869469945872) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1044920335231418382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 8781695088973470040072) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764917767) (lf 141304224555201) (lf 7969876223440722624526) (lf 4764917767)) (node (lf 3020251147) (lf 1080971124496269356) (lf 3020251147) (lf 3020251147)) (node (lf 1581121) (lf 1144019866924613660) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 1130534359494672422) (lf 2089183) (lf 2089183))) (node (node (lf 9731956875) (lf 3424565) (lf 8560181045397803286550) (lf 9731956875)) (node (lf 131403384971431) (lf 963882476215304259) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 7896026217641687826484) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1130534361642156102) (lf 1908841) (lf 1908841))) (node (node (lf 118209782161559) (lf 3211631) (lf 9002839861568947552294) (lf 118209782161559)) (node (lf 101716973740197) (lf 8855211853688846254096) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101173961) (lf 1130504670667014152) (lf 15101173961) (lf 15101173961)) (node (lf 62129856946281) (lf 8707538817509052563464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6509797401) (lf 107212584484888) (lf 8781695115361749106744) (lf 6509797401)) (node (lf 106115288719513) (lf 1143997876691763224) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061472918) (lf 1130512368053829652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280365782) (lf 6051198665889813790732) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1138821) (lf 1024123) (lf 1153018271025725452) (lf 1138821)) (node (lf 125906229502117) (lf 98966985670684) (lf 9076843027138708570180) (lf 125906229502117)) (node (lf 1564843) (lf 783720896249823260) (lf 1564843) (lf 1564843)) (node (lf 1008925627905540248) (lf 1071941933532561430) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 110510650499207) (lf 3547567) (lf 8707601874500905631764) (lf 110510650499207)) (node (lf 90671650296583557193433100) (lf 963877534721294388) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 680003) (lf 1144046255204073500) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1098975076504469552) (lf 1990891) (lf 1990891))) (node (node (lf 97316511015049) (lf 3178821) (lf 8560081973902582349860) (lf 97316511015049)) (node (lf 7583703085) (lf 1144037461594194016) (lf 7583703085) (lf 7583703085)) (node (lf 13758980235) (lf 9371909859828724056118) (lf 13758980235) (lf 13758980235)) (node (lf 62129722662957) (lf 1130537662458789992) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3825410069) (lf 3391869) (lf 7969822198936891752496) (lf 3825410069)) (node (lf 65424767508503) (lf 7527091316375616405520) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564352149) (lf 1130484879725854732) (lf 14564352149) (lf 14564352149)) (node (lf 16175177961) (lf 6789194527430081380360) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1409359877) (lf 9445872513900345131196) (lf 9076842996352382992396) (lf 1409359877)) (node (lf 1035923583015338118) (lf 123156241842204) (lf 9003056061838852423768) (lf 1035923583015338118)) (node (lf 4094074909) (lf 963865983540641820) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3277079) (lf 9003056024455457079316) (lf 11476787339)) (node (lf 103915460010125) (lf 1080971125167358006) (lf 103915460010125) (lf 103915460010125)) (node (lf 15369543813) (lf 7527172396562072010796) (lf 15369543813) (lf 15369543813)) (node (lf 15906709733) (lf 1130533261190987832) (lf 15906709733) (lf 15906709733))) (node (node (lf 29138736029715) (lf 3457357) (lf 8707745998485074772004) (lf 29138736029715)) (node (lf 132503030833297) (lf 7084234350616960499728) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906480325) (lf 9371954905720602493000) (lf 15906480325) (lf 15906480325)) (node (lf 139104127393965) (lf 140753864188020) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119309428007061) (lf 107212047613968) (lf 8707836077074692112432) (lf 119309428007061)) (node (lf 100617327796375) (lf 8855337954478412857360) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098997070428668052) (lf 1130533258238197772) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16309182643) (lf 8707745983091911983112) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221666949) (lf 9445881521099734106302) (lf 9076536752677232869390) (lf 13221666949)) (node (lf 3825508361) (lf 819749701120606252) (lf 9076870070726705397868) (lf 3825508361)) (node (lf 4228309039) (lf 918834384642424860) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 828753601303609382) (lf 1826911) (lf 1826911))) (node (node (lf 774698310208405636) (lf 3457321) (lf 7305703369191469744150) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 1144019866924638272) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 40136939708425) (lf 8855256906177794457646) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1130534361507938372) (lf 7986798663) (lf 7986798663))) (node (node (lf 810731505810817156) (lf 3440993) (lf 1153056755543883812) (lf 810731505810817156)) (node (lf 1482805) (lf 1008885487810871312) (lf 1482805) (lf 1482805)) (node (lf 16040845455) (lf 1130481580922486792) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 7969633025762309292040) (lf 17114734831) (lf 17114734831))) (node (node (lf 1288081174635397134) (lf 1008885487811190800) (lf 8560172056890246201400) (lf 1288081174635397134)) (node (lf 3825655833) (lf 9372026932528314974224) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 1130534357884059662) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 9003074032256896827400) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11208302727) (lf 1157564759124213952) (lf 9076689875064563744782) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 1144021519279570988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197744825) (lf 1080973869248479260) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 140748629696550) (lf 17248821471) (lf 17248821471))) (node (node (lf 11745222795) (lf 3424567) (lf 9076843001849941131286) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 1080976071694614604) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906183) (lf 7527172400960118521908) (lf 128107668906183) (lf 128107668906183)) (node (lf 860233) (lf 140754334302278) (lf 860233) (lf 860233))) (node (node (lf 963853893275631750) (lf 3441009) (lf 7969876236634862157862) (lf 963853893275631750)) (node (lf 103916265447589) (lf 7084333429808762830864) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101173905) (lf 1130512367248523272) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792662171752) (lf 6789140484234552836104) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 4362280977) (lf 819744752580083736) (lf 9003074058645175894072) (lf 4362280977)) (node (lf 101717040857240) (lf 7379481339386699038744) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288983) (lf 1062934734143586324) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 9076473701182937939980) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1138823) (lf 2089211) (lf 1153022669072302092) (lf 1138823)) (node (lf 1026915284114751620) (lf 107214597963804) (lf 8560262136579375169606) (lf 1026915284114751620)) (node (lf 1466523) (lf 900814488306286620) (lf 1466523) (lf 1466523)) (node (lf 12765696389844770111562) (lf 1130494776941264932) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 110511187370117) (lf 3326217) (lf 9002758786880050085908) (lf 110511187370117)) (node (lf 90673421238057828838834188) (lf 1080962877555081268) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728707) (lf 7527055302971760164908) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130538758212337712) (lf 1990819) (lf 1990819))) (node (node (lf 9731940489) (lf 3293509) (lf 9076590807967389319204) (lf 9731940489)) (node (lf 4362477585) (lf 1135039060579942512) (lf 4362477585) (lf 4362477585)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 140754334580840) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48932092846101) (lf 3506557) (lf 9002839867066505691184) (lf 48932092846101)) (node (lf 93694038668630720082395158) (lf 9297978747454954586128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443482329) (lf 747682759690207244) (lf 16443482329) (lf 16443482329)) (node (lf 16175177905) (lf 8560081958509419560968) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 9076861010750892507148) (lf 2483134469)) (node (lf 3825524773) (lf 131948912074780) (lf 9076861052532334362712) (lf 3825524773)) (node (lf 8389107741) (lf 1144009971319816220) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1071946881670430756) (lf 1810525) (lf 1810525))) (node (node (lf 42333143965709) (lf 3408159) (lf 1153051256911921172) (lf 42333143965709)) (node (lf 8707709976289488486564) (lf 900825489529700416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12027736542807803314182) (lf 8855355984270085161004) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413))) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 8560262117887677497380) (lf 83417800140907063963435012)) (node (lf 1080969475564880016) (lf 8264825971336519286800) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8707854107422429315212) (lf 8855446073854818779212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 5239505895649074839560) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 972878684850667668) (lf 878297594512916496) (lf 9003056039848619868208) (lf 972878684850667668)) (node (lf 135801968320663) (lf 8265060158517142978576) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317923927) (lf 738675560569667598) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566517) (lf 8707754990291166740488) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1006706695) (lf 141304359002353) (lf 1153012773601722382) (lf 1006706695)) (node (lf 7046897713) (lf 900827139401121836) (lf 1153056760509939822) (lf 7046897713)) (node (lf 8523341871) (lf 1135007169977434140) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 891803996086911014) (lf 8523604055) (lf 8523604055))) (node (node (lf 918828891447050372) (lf 3440941) (lf 1153018271696814102) (lf 918828891447050372)) (node (lf 97318524510375) (lf 963880284506996808) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745221) (lf 9298059828740921819182) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 140750642962500) (lf 15638257863) (lf 15638257863))) (node (node (lf 5838659603) (lf 3162467) (lf 8707655927592038826022) (lf 5838659603)) (node (lf 31339638464533) (lf 6420241635954756255760) (lf 31339638464533) (lf 31339638464533)) (node (lf 1974477) (lf 1130485978969063432) (lf 1974477) (lf 1974477)) (node (lf 140203773485231) (lf 5534689829625983565832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 794653) (lf 1080971122617221136) (lf 8707755016679445807160) (lf 794653)) (node (lf 466997) (lf 819738698689249304) (lf 466997) (lf 466997)) (node (lf 135804116164807) (lf 698140415546802196) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1153056753664835592) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355835527) (lf 3162371) (lf 1153049057485979662) (lf 13355835527)) (node (lf 11745452171) (lf 918841538044854318) (lf 11745452171) (lf 11745452171)) (node (lf 141300197728433) (lf 1008918473160097820) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564942040) (lf 1130504673351368752) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9346855575561) (lf 3359035) (lf 6494001601647080685604) (lf 9346855575561)) (node (lf 1450033) (lf 1135019269370642508) (lf 1450033) (lf 1450033)) (node (lf 15638012101) (lf 8265060178308352278580) (lf 15638012101) (lf 15638012101)) (node (lf 128108541542600) (lf 1130533263338471512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963870385950048390) (lf 3359091) (lf 8560262118987189125158) (lf 963870385950048390)) (node (lf 103915996881045) (lf 8264925050528321617936) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174882961) (lf 1130531058946473992) (lf 16174882961) (lf 16174882961)) (node (lf 1657386792527921200) (lf 8781388844198808289288) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 319523) (lf 900827138058944536) (lf 9076897063737167347768) (lf 319523)) (node (lf 499763) (lf 7896026202248525037592) (lf 499763) (lf 499763)) (node (lf 6510288921) (lf 747682760361295894) (lf 6510288921) (lf 6510288921)) (node (lf 7986815065) (lf 7969732107153134878732) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1204363) (lf 14020088513050675347548) (lf 7969885229540465754124) (lf 1204363)) (node (lf 3691372583) (lf 109955995164700) (lf 8707908146763358076998) (lf 3691372583)) (node (lf 2056347) (lf 1080958476085461020) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413))) (node (node (lf 900799099506311300) (lf 3260685) (lf 7969822183543728963604) (lf 900799099506311300)) (node (lf 130304007577771) (lf 1144021519816441908) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3227975) (lf 8707691955289546227748) (lf 1204243)) (node (lf 106114751783085) (lf 1144052854756982908) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 8855446067257749012544) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1108015261108060268) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846089) (lf 3408255) (lf 7969876242132420296752) (lf 48932092846089)) (node (lf 93696104730989123407757334) (lf 7896071233846752313360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449493) (lf 828747552983023628) (lf 16443449493) (lf 16443449493)) (node (lf 17248952497) (lf 7969822176946659196936) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 9463472261) (lf 14093884496544365527102) (lf 7305586271203111387150) (lf 9463472261)) (node (lf 3288653833) (lf 138551552344092) (lf 1153056759033544792) (lf 3288653833)) (node (lf 12685058221) (lf 918833285130780700) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1107975678689460260) (lf 8389369933) (lf 8389369933))) (node (node (lf 81000833945388945089052676) (lf 3195173) (lf 8707601875600417259542) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 1008911880586788928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118210990497927) (lf 8855446056262632734764) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182836931263069331460) (lf 3359067) (lf 9076843009546522525732) (lf 10182836931263069331460)) (node (lf 7717953587) (lf 774698303697944592) (lf 7717953587) (lf 7717953587)) (node (lf 1827015) (lf 9298167937122211463254) (lf 1827015) (lf 1827015)) (node (lf 69826572574827) (lf 7969624018563054534664) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269899) (lf 864770297789153296) (lf 9076861030542101807152) (lf 1269899)) (node (lf 9076653868811560468630) (lf 8265105194513416765456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1130500273023090702) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662517) (lf 8707836055084459556872) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1543626759) (lf 141304358904001) (lf 1153018271159943182) (lf 1543626759)) (node (lf 10920940896786848202760) (lf 1008900885470511148) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 17114341567) (lf 963875879145439260) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 1130531060959739942) (lf 1843423) (lf 1843423))) (node (node (lf 3154239499) (lf 3408175) (lf 8707691947592964833302) (lf 3154239499)) (node (lf 97318524477583) (lf 1080973874818842696) (lf 97318524477583) (lf 97318524477583)) (node (lf 12101532535098123534404) (lf 8855446057362144362542) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040911015) (lf 1044943975603830854) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834835) (lf 3178861) (lf 7231952430489609371686) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 7379472327789397770256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1646737) (lf 1130494775062216712) (lf 1646737) (lf 1646737)) (node (lf 16040911023) (lf 1153002877594271752) (lf 16040911023) (lf 16040911023))) (node (node (lf 532497) (lf 1144003925214478352) (lf 9002983986652628320312) (lf 532497)) (node (lf 4362543129) (lf 963853888912588824) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571270) (lf 828747553519894548) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 7305550241306580729868) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 7969669061156398088212) (lf 7305658333200028598407)) (node (lf 1417261) (lf 1135002774548742190) (lf 1417261) (lf 1417261)) (node (lf 1153027620231151800) (lf 1008923970718318620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 1130512369932877872) (lf 1925349) (lf 1925349))) (node (node (lf 26939175854089) (lf 3506491) (lf 8707610890496253411364) (lf 26939175854089)) (node (lf 62125695688749) (lf 1144031961552699459) (lf 62125695688749) (lf 62125695688749)) (node (lf 128106595131529) (lf 8265006136212335362102) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1130538760896692312) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301653) (lf 3408249) (lf 9076843010646034153510) (lf 31337759301653)) (node (lf 9002857885867424759956) (lf 7527082309176361648144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761491) (lf 1130534357481406472) (lf 1761491) (lf 1761491)) (node (lf 132507192107185) (lf 6494001586253917896712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368227) (lf 1134996726496591896) (lf 8560181070686570725444) (lf 1368227)) (node (lf 417835) (lf 8265042148516679974936) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 828747553654112278) (lf 14564384969) (lf 14564384969)) (node (lf 7852597305) (lf 6789149493632830849036) (lf 7852597305) (lf 7852597305)))))) (node (node (node (node (node (lf 155659) (lf 1693418338862694456) (lf 8560081960708442816524) (lf 155659)) (node (lf 6778429477) (lf 107213926793244) (lf 1153040265016705092) (lf 6778429477)) (node (lf 1548443) (lf 8855446045267516456984) (lf 1548443) (lf 1548443)) (node (lf 15101272265) (lf 1044920335768289302) (lf 15101272265) (lf 15101272265))) (node (node (lf 4899151881) (lf 3449251) (lf 6493992585651732906004) (lf 4899151881)) (node (lf 59926672416781) (lf 864790095440904244) (lf 59926672416781) (lf 59926672416781)) (node (lf 565315) (lf 1135030259721961500) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1062946279485440048) (lf 1990887) (lf 1990887))) (node (node (lf 3288473609) (lf 3473729) (lf 7231916400593078714404) (lf 3288473609)) (node (lf 62125695688721) (lf 1135030262339436640) (lf 62125695688721) (lf 62125695688721)) (node (lf 8560262138234951729288) (lf 8265060179407863906358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1071984265065775208) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 3187075) (lf 9076897053841562697766) (lf 31337759301641)) (node (lf 31339772796951) (lf 9371756716550672252944) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309182611) (lf 140747891343368) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363505) (lf 9002758780282980319240) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719085) (lf 9076770938758344933388) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 117653516083228) (lf 1153051260267364422) (lf 100617059360903)) (node (lf 4362575901) (lf 864786790262095900) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971))) (node (node (lf 9597722763) (lf 3195157) (lf 8560172037099036901396) (lf 9597722763)) (node (lf 103915728511117) (lf 1008906378532118582) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495621) (lf 7527136367765052981292) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 1044936279022436408) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161207443) (lf 3424585) (lf 7305793448880598712356) (lf 14161207443)) (node (lf 132503030849681) (lf 6420151563962208682000) (lf 132503030849681) (lf 132503030849681)) (node (lf 13758980293) (lf 9298122893429356281928) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590605) (lf 1108016360619688046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 119309428007063) (lf 734170311808974864) (lf 9076689893756261417008) (lf 119309428007063)) (node (lf 101717107859607) (lf 7527172381168909221904) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691524) (lf 1044920335097200652) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074117765) (lf 141304358887647) (lf 6789140487533087719438) (lf 11074117765)) (node (lf 3825606693) (lf 878297596391964716) (lf 9076897090125446414440) (lf 3825606693)) (node (lf 4362592303) (lf 1144013269854748700) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 792724804284579878) (lf 1810637) (lf 1810637))) (node (node (lf 95117487743109) (lf 3326247) (lf 9076545764274534137878) (lf 95117487743109)) (node (lf 61026049810447) (lf 1135012670153392192) (lf 61026049810447) (lf 61026049810447)) (node (lf 1646665) (lf 7379517380278345973806) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1062957274601717828) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876933) (lf 3318163) (lf 1153052357497307172) (lf 10268876933)) (node (lf 12282388627) (lf 900799095143366672) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 698134917183275016) (lf 13624729743) (lf 13624729743)) (node (lf 16175194347) (lf 6124958618387998687240) (lf 16175194347) (lf 16175194347))) (node (node (lf 10478164998020038557708) (lf 963849490866397200) (lf 1153055656837546032) (lf 10478164998020038557708)) (node (lf 4362543159) (lf 9298167898639304491024) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038389123694614) (lf 1130531059349127182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1135041812513980596) (lf 9003056017858387312648) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4765048839) (lf 141303419248833) (lf 8560172033800502018062) (lf 4765048839)) (node (lf 7181017131) (lf 1135001675037114412) (lf 7181017131) (lf 7181017131)) (node (lf 4362543153) (lf 918844280247222300) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 1098969578946330662) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387271) (lf 3473717) (lf 8560262110191096102934) (lf 96216999387271)) (node (lf 131403384938639) (lf 1008918477656555596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564270279) (lf 8264961099116549947444) (lf 14564270279) (lf 14564270279)) (node (lf 7584161865) (lf 1130537660177088582) (lf 7584161865) (lf 7584161865))) (node (node (lf 118209782145171) (lf 3285391) (lf 9076626837863919976486) (lf 118209782145171)) (node (lf 101716973740181) (lf 9297933711458680799248) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174915785) (lf 882790748243132424) (lf 16174915785) (lf 16174915785)) (node (lf 62129856946225) (lf 1153003977105915912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 4362313745) (lf 774708756306296856) (lf 9003056044246666379320) (lf 4362313745)) (node (lf 106115288703129) (lf 7527046284777389129752) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 1130522263658627092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365750) (lf 7305586270103599759372) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1204357) (lf 1040507) (lf 8560117989505461846028) (lf 1204357)) (node (lf 125906229436549) (lf 98960543219740) (lf 1153049061109858372) (lf 125906229436549)) (node (lf 1564827) (lf 810742494416699420) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 140747555692566) (lf 778333) (lf 778333))) (node (node (lf 110511187370119) (lf 3178761) (lf 9002749779680795328532) (lf 110511187370119)) (node (lf 90673421238059478307651620) (lf 1008905283517022260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1614019) (lf 1144052852273938460) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130537658700693552) (lf 1925315) (lf 1925315))) (node (node (lf 9731956873) (lf 3195205) (lf 8707655926492527198244) (lf 9731956873)) (node (lf 35737416605713) (lf 1144037459110920259) (lf 35737416605713) (lf 35737416605713)) (node (lf 1925323) (lf 8855446061760190873654) (lf 1925323) (lf 1925323)) (node (lf 68727060930637) (lf 1108013062084804712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5972893717) (lf 3416479) (lf 8560118009296671146032) (lf 5972893717)) (node (lf 65424633258023) (lf 7896026197850478526480) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443400389) (lf 738675560435449868) (lf 16443400389) (lf 16443400389)) (node (lf 132507057856689) (lf 7231916385199915925512) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483101701) (lf 9445872513900345000124) (lf 1153049057351761932) (lf 2483101701)) (node (lf 1035927981061849222) (lf 123151745310748) (lf 9076843038133824847960) (lf 1035927981061849222)) (node (lf 8389107765) (lf 1008901980485435420) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130531060825522212) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 3391773) (lf 1153049057888632852) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 1135007172595253302) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412634141899923931268) (lf 8265042159511796252716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1071957876786708536) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465171) (lf 3490125) (lf 7969885242734605287460) (lf 29139004465171)) (node (lf 132504104607889) (lf 7379382255796850196496) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758931085) (lf 9298239987019668127816) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 140754334679156) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 119309428007049) (lf 774708755769425936) (lf 9076770958549554233392) (lf 119309428007049)) (node (lf 135801968418983) (lf 9298059812248247402512) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269451923604) (lf 1071941932861472780) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9224480056519836713138) (lf 1153029265873731592) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221798021) (lf 9445881521099733975230) (lf 6494001589552452780046) (lf 13221798021)) (node (lf 7046897701) (lf 878301994438541356) (lf 9076897092324469669996) (lf 7046897701)) (node (lf 516151) (lf 963870381587218460) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 1130504672680280102) (lf 6510338135) (lf 6510338135))) (node (node (lf 918813498284261508) (lf 3244331) (lf 7969786155846221561878) (lf 918813498284261508)) (node (lf 91277957880799342247591950) (lf 918844280247222339) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57730333745223) (lf 8265006131814288850990) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 1130537660042870852) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3473761) (lf 6789194543922755797030) (lf 1237015)) (node (lf 31339638579237) (lf 1080943082922541072) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 698139315229851656) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735727) (lf 8559928836122088685576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 237593) (lf 1008913528579162128) (lf 1153029269094957112) (lf 237593)) (node (lf 4362543157) (lf 774702701744455704) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415303) (lf 1098963530759962638) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800631) (lf 9076861008551869251592) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355786375) (lf 9482770506746634698944) (lf 8560262105793049591822) (lf 13355786375)) (node (lf 11745468587) (lf 810743601377476654) (lf 11745468587) (lf 11745468587)) (node (lf 141300197744817) (lf 1135017065582231580) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305049) (lf 140754334040102) (lf 15101305049) (lf 15101305049))) (node (node (lf 11745222791) (lf 3473719) (lf 1153049058022850582) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 1080976073842098252) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502125705) (lf 8265042163909842763828) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 1044953871208480856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 963870386017198226) (lf 3457393) (lf 8560172046994641551398) (lf 963870386017198226)) (node (lf 101716973625493) (lf 7379481334988652527632) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174915729) (lf 972862740790706184) (lf 16174915729) (lf 16174915729)) (node (lf 13577312605488510992432) (lf 7969732104954111623176) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6509764625) (lf 864780748853870616) (lf 9076861034940148318264) (lf 6509764625)) (node (lf 105565532897432) (lf 8264925054926368129048) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973401673) (lf 1071941933398343700) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 6125057699778824273932) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1204359) (lf 2056435) (lf 7305793435686459179020) (lf 1204359)) (node (lf 1026919682161262724) (lf 105564055535644) (lf 8707836089169320017990) (lf 1026919682161262724)) (node (lf 2056371) (lf 918828887084204060) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 792723704772952100) (lf 1827037) (lf 1827037))) (node (node (lf 110511187435657) (lf 3178765) (lf 8560081965106489327636) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 1080971125033140276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1613893) (lf 7895990184446622285868) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 140749300785200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11879456909) (lf 3342661) (lf 1153018272636338212) (lf 11879456909)) (node (lf 7583834161) (lf 1144046257687216240) (lf 7583834161) (lf 7583834161)) (node (lf 59928551710789) (lf 8265060184905422045248) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1071986464089030764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825410057) (lf 3539325) (lf 9076626843361478115376) (lf 3825410057)) (node (lf 93696104730989123407855654) (lf 9371765723749927010320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832836757) (lf 1130494775330652172) (lf 14832836757) (lf 14832836757)) (node (lf 17248952553) (lf 8707655911099364409352) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 4630618117) (lf 14093884496544902529118) (lf 1153051256375050252) (lf 4630618117)) (node (lf 2617548809) (lf 131954482479132) (lf 1153051261475323992) (lf 2617548809)) (node (lf 12953559221) (lf 819754091852234780) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130534359360454692) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3440927) (lf 6493992586751244533782) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 918839888039215168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 98531217821732469624815622) (lf 9298077842039919706156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1130538758749208632) (lf 15906676933) (lf 15906676933))) (node (node (lf 10182728842672787832836) (lf 3539287) (lf 8707836070477622345764) (lf 10182728842672787832836)) (node (lf 1080969475564863632) (lf 8855121781696298680336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1663175) (lf 9298167931624653324364) (lf 1663175) (lf 1663175)) (node (lf 9298226494919463764140) (lf 6051162634893771505672) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 972878684850667656) (lf 810737552788455440) (lf 9076843016143592292400) (lf 972878684850667656)) (node (lf 7010591510958326464662) (lf 8855355968876922372112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 747682759824424974) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852564533) (lf 9076689871766028861448) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1543577607) (lf 141304359002337) (lf 8560081961807954444302) (lf 1543577607)) (node (lf 7046832137) (lf 918828887084204067) (lf 1153056760912593012) (lf 7046832137)) (node (lf 1040447) (lf 1144014369366392860) (lf 1040447) (lf 1040447)) (node (lf 778327) (lf 1130512369261789222) (lf 778327) (lf 778327))) (node (node (lf 918828891648401540) (lf 3457325) (lf 7305739397988488773654) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1008916274136809507) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933166948361) (lf 9371846805035894243374) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 140754334285892) (lf 15638257831) (lf 15638257831))) (node (node (lf 5838659591) (lf 3195235) (lf 9002803832771928522790) (lf 5838659591)) (node (lf 64325255864357) (lf 6641602564839673528336) (lf 64325255864357) (lf 64325255864357)) (node (lf 1679505) (lf 738675560167014408) (lf 1679505) (lf 1679505)) (node (lf 16040943791) (lf 6789068426640514777096) (lf 16040943791) (lf 16040943791))) (node (node (lf 204817) (lf 1134996725959720976) (lf 9076689898154307928120) (lf 204817)) (node (lf 3825639449) (lf 864774695634042904) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 738675560972320788) (lf 118211661586583) (lf 118211661586583)) (node (lf 113039213249465437307715638) (lf 5534662810227242549260) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 9076861011850404134926) (lf 11208417415)) (node (lf 15772016811) (lf 1008901984982138926) (lf 15772016811) (lf 15772016811)) (node (lf 141300197695665) (lf 1080976068271767580) (lf 141300197695665) (lf 141300197695665)) (node (lf 843811) (lf 882802294390292528) (lf 843811) (lf 843811))) (node (node (lf 1140973581) (lf 3391803) (lf 6789149506826970382372) (lf 1140973581)) (node (lf 3288719405) (lf 1144026468625399884) (lf 3288719405) (lf 3288719405)) (node (lf 13490495625) (lf 8855446060660679245876) (lf 13490495625) (lf 13490495625)) (node (lf 131957033582792) (lf 1071975468972752984) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1253401) (lf 3252619) (lf 8707836071577133973542) (lf 1253401)) (node (lf 134702322458773) (lf 8855220860888101011472) (lf 134702322458773) (lf 134702322458773)) (node (lf 16175079569) (lf 1062934733338279944) (lf 16175079569) (lf 16175079569)) (node (lf 132507192107241) (lf 9002749773083725561864) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 352291) (lf 963853888912908312) (lf 1153055657374416952) (lf 352291)) (node (lf 499755) (lf 8264961083723387158552) (lf 499755) (lf 499755)) (node (lf 5973286937) (lf 1130494776001740822) (lf 5973286937) (lf 5973286937)) (node (lf 7986815033) (lf 8560027917512914272268) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1335435) (lf 14020088513050675347516) (lf 8560181039900245147660) (lf 1335435)) (node (lf 6912598055) (lf 109964249595932) (lf 8781695123058330501190) (lf 6912598055)) (node (lf 9224227824150015983770) (lf 1135001672419213340) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1130504672546062372) (lf 1810587) (lf 1810587))) (node (node (lf 900803497552822404) (lf 3293453) (lf 8560117993903508357140) (lf 900803497552822404)) (node (lf 130303739125925) (lf 864791194952532022) (lf 130303739125925) (lf 130303739125925)) (node (lf 11953940559313576148996) (lf 7527082324569524437036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 891813891691561016) (lf 7047258181) (lf 7047258181))) (node (node (lf 1543675923) (lf 3260743) (lf 8781478931584518651940) (lf 1543675923)) (node (lf 97318524526737) (lf 1144052852273938499) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124504285601153092) (lf 9298167925027583557696) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057823917) (lf 1130538762238869612) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84122774184073) (lf 3441023) (lf 8560172052492199690288) (lf 84122774184073)) (node (lf 101717107957927) (lf 8265006115321614434320) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482309) (lf 1130504670935449612) (lf 16443482309) (lf 16443482309)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000343173) (lf 115457101795695841518534718) (lf 7969669057857863204878) (lf 10000343173)) (node (lf 7046832167) (lf 139648916504604) (lf 9076861061328427384936) (lf 7046832167)) (node (lf 16980091061) (lf 963869282075574300) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130538757407031332) (lf 6241755165) (lf 6241755165))) (node (node (lf 81000834017446539126980612) (lf 3227941) (lf 9076536757075279380502) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1008911876090257472) (lf 1433647) (lf 1433647)) (node (lf 15503909063) (lf 9298167914032467279916) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 972885282054144068) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3391835) (lf 1153049058962374692) (lf 99516071190675)) (node (lf 7717969971) (lf 783705503086903312) (lf 7717969971) (lf 7717969971)) (node (lf 1958087) (lf 9371954913417183887446) (lf 1958087) (lf 1958087)) (node (lf 62129856929839) (lf 8559919828922833928200) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1946329101) (lf 878307490117713936) (lf 1153051258790969392) (lf 1946329101)) (node (lf 1515577) (lf 8855401004873196158992) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 828747553117241358) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 9076770936559321677832) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2617368583) (lf 141304358772929) (lf 8560117990604973473806) (lf 2617368583)) (node (lf 10920940896786848186376) (lf 1008900880973979692) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 12819292335) (lf 1008911876090232860) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 1062940781927301158) (lf 17114603743) (lf 17114603743))) (node (node (lf 3154239495) (lf 3457327) (lf 9076626829067826954262) (lf 3154239495)) (node (lf 131403519221927) (lf 1135017070347386952) (lf 131403519221927) (lf 131403519221927)) (node (lf 12101532526851584983048) (lf 9298167915131978907694) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577781959) (lf 1130531063107223622) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879251) (lf 3244397) (lf 8560118003799113007142) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 7527046280379342618640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1974497) (lf 792718755695558664) (lf 1974497) (lf 1974497)) (node (lf 17114718383) (lf 6789077433839769534472) (lf 17114718383) (lf 17114718383))) (node (node (lf 794641) (lf 1143993478645571600) (lf 9076770962947600744504) (lf 794641)) (node (lf 466969) (lf 1008889885857382424) (lf 466969) (lf 466969)) (node (lf 8191327264458147414166) (lf 1130504671472320532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323383) (lf 7969633027961332547596) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1122313) (lf 3260675) (lf 8707538824106122330132) (lf 1122313)) (node (lf 26941055131685) (lf 1135014320159031342) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620231151792) (lf 1080981565829988380) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 972874286937866288) (lf 1990885) (lf 1990885))) (node (node (lf 3288473615) (lf 3522875) (lf 9002758795676143108132) (lf 3288473615)) (node (lf 4362477615) (lf 1080987063388209187) (lf 4362477615) (lf 4362477615)) (node (lf 15638143177) (lf 7896107283534492270646) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 140751984877656) (lf 15906726091) (lf 15906726091))) (node (node (lf 48929945346069) (lf 3424633) (lf 1153049059096592422) (lf 48929945346069)) (node (lf 9002839869819446395028) (lf 7896017190651223769104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1990867) (lf 1098963530357309448) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 6789149491433807593480) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1400995) (lf 1134990677303123992) (lf 8707755023276515573828) (lf 1400995)) (node (lf 11585104751533025017898) (lf 7896125281440327368728) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14564384921) (lf 1130504671606538262) (lf 14564384921) (lf 14564384921)) (node (lf 7852466233) (lf 8560036924712169029644) (lf 7852466233) (lf 7852466233)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1693418338057388088) (lf 8707655913298387664908) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 95668450738204) (lf 8707908145663846449220) (lf 88255274414894044026257412)) (node (lf 2056381) (lf 9298167903037351002136) (lf 2056381) (lf 2056381)) (node (lf 15101272217) (lf 1130531059885998102) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 6789140490831622602772) (lf 79791760533807327459983364)) (node (lf 59927477723173) (lf 900818892459933748) (lf 59927477723173) (lf 59927477723173)) (node (lf 581699) (lf 1144037459110920220) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1130533260654116912) (lf 1892547) (lf 1892547))) (node (node (lf 79724190736521) (lf 3522881) (lf 7305703376888051138596) (lf 79724190736521)) (node (lf 4362477613) (lf 1135030259721961539) (lf 4362477613) (lf 4362477613)) (node (lf 1679563) (lf 8265105215404137693238) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 1130534363923857512) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 3219847) (lf 1153055656166457382) (lf 48929945346057)) (node (lf 31339772698647) (lf 7084369458605781860368) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352197) (lf 140754333794312) (lf 14564352197) (lf 14564352197)) (node (lf 16175194289) (lf 9076545756577952743432) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1089541) (lf 141304224653533) (lf 8707908114877520871436) (lf 1089541)) (node (lf 819750800901554310) (lf 117660831105052) (lf 1153056757825585222) (lf 819750800901554310)) (node (lf 8389140541) (lf 900815587817930780) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 972867689868099620) (lf 1728715) (lf 1728715))) (node (node (lf 11476770955) (lf 3277077) (lf 8560262109091584475156) (lf 11476770955)) (node (lf 130304812916909) (lf 1008913531129298998) (lf 130304812916909) (lf 130304812916909)) (node (lf 15369609413) (lf 8265006130714777223212) (lf 15369609413) (lf 15369609413)) (node (lf 7852564517) (lf 1130531062167699512) (lf 7852564517) (lf 7852564517))) (node (node (lf 7748434236364146507923) (lf 3391821) (lf 7969876235535350530084) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 6641512492847125954576) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758980237) (lf 8855446071655795523656) (lf 13758980237) (lf 13758980237)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715094446217) (lf 89619861569552) (lf 1153030368069730352) (lf 101715094446217)) (node (lf 135802102669479) (lf 7896107262643771342864) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679371776148) (lf 1130531059214909452) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577880275) (lf 7969876220142187741192) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221601413) (lf 141304358887615) (lf 8560027918612425900046) (lf 13221601413)) (node (lf 3288637449) (lf 810742501865848876) (lf 1153055660595642472) (lf 3288637449)) (node (lf 532543) (lf 864791188308672540) (lf 532543) (lf 532543)) (node (lf 2072797) (lf 792724802137096230) (lf 2072797) (lf 2072797))) (node (node (lf 112711552868493) (lf 3375401) (lf 1153012774138593302) (lf 112711552868493)) (node (lf 61026049777679) (lf 1135012667535679552) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964805) (lf 7896026214343152943150) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 1130533261996294212) (lf 7449927751) (lf 7449927751))) (node (node (lf 12147957909) (lf 3375457) (lf 9076897052742051069988) (lf 12147957909)) (node (lf 16308953267) (lf 918813493921284112) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 1130480481410842632) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 6493893499862860808200) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 188431) (lf 1008885487810928656) (lf 1153056756349190192) (lf 188431)) (node (lf 3825655833) (lf 9371954874934276915216) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1062934733740933134) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 9076842994153359736840) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 1157564759124345056) (lf 7969885230639977381902) (lf 9597689991)) (node (lf 3154468875) (lf 1135014320024813612) (lf 3154468875) (lf 3154468875)) (node (lf 11806208975238779568176) (lf 963880277192015900) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348696) (lf 1130537658029604902) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9731956871) (lf 3359031) (lf 9076770944255903072278) (lf 9731956871)) (node (lf 7010555477762724118670) (lf 1008918473160097859) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15638012103) (lf 8265006135112823734324) (lf 15638012103) (lf 15638012103)) (node (lf 925801) (lf 1130538759688732742) (lf 925801) (lf 925801))) (node (node (lf 118209782145159) (lf 3375473) (lf 1153022670817132582) (lf 118209782145159)) (node (lf 99517816152213) (lf 9371720687753653223440) (lf 99517816152213) (lf 99517816152213)) (node (lf 13758963857) (lf 1130511267736879112) (lf 13758963857) (lf 13758963857)) (node (lf 62129856913457) (lf 6125057697579801018376) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6509797393) (lf 783715955561054232) (lf 9076843020541638803512) (lf 6509797393)) (node (lf 864792845495992472) (lf 8264916047727113371672) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 1044920335634071572) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 7969669056758351577100) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1335429) (lf 1007731) (lf 8707691942095406694412) (lf 1335429)) (node (lf 810742502000967812) (lf 100066497314844) (lf 9076861041537218084932) (lf 810742502000967812)) (node (lf 2056383) (lf 819749693805658140) (lf 2056383) (lf 2056383)) (node (lf 761939) (lf 140754333909014) (lf 761939) (lf 761939))) (node (node (lf 84122371432581) (lf 3211529) (lf 6789149498030877360148) (lf 84122371432581)) (node (lf 90673421184014633310388236) (lf 1008905279020490804) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1107982275759226928) (lf 1925283) (lf 1925283))) (node (node (lf 11879456911) (lf 3227973) (lf 8781442902787499622436) (lf 11879456911)) (node (lf 62126769446957) (lf 1144037463741677664) (lf 62126769446957) (lf 62126769446957)) (node (lf 1663115) (lf 9298167919530025418806) (lf 1663115) (lf 1663115)) (node (lf 68727060930605) (lf 1130538761970434152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 31337759285257) (lf 3441021) (lf 8707691961886615994416) (lf 31337759285257)) (node (lf 65424633258007) (lf 8264961079325340647440) (lf 65424633258007) (lf 65424633258007)) (node (lf 14161584277) (lf 738667312957390860) (lf 14161584277) (lf 14161584277)) (node (lf 17248952557) (lf 7305703361494888349704) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 4630585349) (lf 9445872513899808129212) (lf 8781713105571002810380) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 123158389325852) (lf 1153049062452035672) (lf 8486322024707295297670)) (node (lf 4094009373) (lf 1080959575597105180) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131))) (node (node (lf 1155085) (lf 3490077) (lf 9003074038853966594068) (lf 1155085)) (node (lf 130303739076749) (lf 1144014371850010678) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630279) (lf 7896125292435443646508) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1130534360702631992) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004497941) (lf 3408215) (lf 8560181053094384680996) (lf 29139004497941)) (node (lf 1080969475564880044) (lf 7526956208386795044880) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15906480269) (lf 9372081006510169096264) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167084) (lf 140753998405750) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 828746454143238280) (lf 878296495001272336) (lf 1153040263674527792) (lf 828746454143238280)) (node (lf 105015642742935) (lf 9371846788543219826704) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269854576788) (lf 140747891376140) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007157) (lf 7969885227341442498568) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7231862348606289805445) (lf 9445881521099197104318) (lf 6789149494732342476814) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 864785697394393132) (lf 1153055660864077932) (lf 7046733833)) (node (lf 8523341879) (lf 1008906378532012060) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 882796796832153638) (lf 8523620447) (lf 8523620447))) (node (node (lf 7527046280383705464964) (lf 3375405) (lf 8560081966206000955414) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 918844288233209928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166964745) (lf 8855301942174068244526) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1107993270875504708) (lf 16040927463) (lf 16040927463))) (node (node (lf 3691192343) (lf 3490145) (lf 7969786164642314584102) (lf 3691192343)) (node (lf 29140480991253) (lf 1134986279256293392) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679561) (lf 1130484879457419272) (lf 1679561) (lf 1679561)) (node (lf 16175194287) (lf 8707502788712033533960) (lf 16175194287) (lf 16175194287))) (node (node (lf 237585) (lf 1080953530431176720) (lf 7969885253729721565240) (lf 237585)) (node (lf 4362543157) (lf 783709901133414424) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 1130538755930636302) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 1153051256106614792) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10134610055) (lf 1157564758318907584) (lf 9076770939857856561166) (lf 10134610055)) (node (lf 11611234443) (lf 819750800632234030) (lf 11611234443) (lf 11611234443)) (node (lf 106115557171377) (lf 1144024264971190300) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821469) (lf 828759098861748272) (lf 17248821469) (lf 17248821469))) (node (node (lf 783705509597364358) (lf 3506487) (lf 9076861016248450646038) (lf 783705509597364358)) (node (lf 8781505959783715618958) (lf 1135019267223158860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 8855337974269622157364) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582820) (lf 1130531064315183192) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7896026202252887867526) (lf 3482023) (lf 7969885243834116915238) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 7527055287578597376016) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079625) (lf 1130522262853320712) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792662171696) (lf 8560027915313891016712) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 6510092305) (lf 864774695835664408) (lf 1153051259327840312) (lf 6510092305)) (node (lf 105565532881048) (lf 9371729699350954491928) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973401625) (lf 140754333892628) (lf 5973401625) (lf 5973401625)) (node (lf 7986913369) (lf 6493992581253686394892) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1335431) (lf 2056427) (lf 7969876222341210996748) (lf 1335431)) (node (lf 8412526040113556504708) (lf 105557613084700) (lf 9076770970644182138950) (lf 8412526040113556504708)) (node (lf 1400987) (lf 963864884028997660) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 792723702625468452) (lf 1810643) (lf 1810643))) (node (node (lf 684626317392527492) (lf 3195149) (lf 8707655917696434176020) (lf 684626317392527492)) (node (lf 97318390292645) (lf 1135006073083625524) (lf 97318390292645) (lf 97318390292645)) (node (lf 11953940561512800755778) (lf 8264925065921484406828) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876069) (lf 140754334122032) (lf 1876069) (lf 1876069))) (node (node (lf 11879456905) (lf 3162439) (lf 7969822192339821985828) (lf 11879456905)) (node (lf 7583703057) (lf 1144046255204073539) (lf 7583703057) (lf 7583703057)) (node (lf 59929625468997) (lf 9298077853035035983936) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873069) (lf 1099008061853302892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972893705) (lf 3359103) (lf 1153022671488221232) (lf 5972893705)) (node (lf 93696104730989123407855638) (lf 7379562399781945344016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449541) (lf 792718755963994124) (lf 16443449541) (lf 16443449541)) (node (lf 141303419314353) (lf 9002803816279254106120) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4630683653) (lf 14093884496544902529086) (lf 1153056753933271052) (lf 4630683653)) (node (lf 7046750245) (lf 138549404860444) (lf 9076870059731589120088) (lf 7046750245)) (node (lf 12953559213) (lf 864790088797028380) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1098968479434702884) (lf 8389402717) (lf 8389402717))) (node (node (lf 42334217805837) (lf 3490079) (lf 6789140491931134230550) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 918839882200670272) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12027736550504384708614) (lf 9371864818334892130348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 140754334187576) (lf 15906676901) (lf 15906676901))) (node (node (lf 10182836931263069331474) (lf 3178841) (lf 8707908128071660404772) (lf 10182836931263069331474)) (node (lf 1466419) (lf 9297843639466133225488) (lf 1466419) (lf 1466419)) (node (lf 1958091) (lf 9371954907919625748556) (lf 1958091) (lf 1958091)) (node (lf 9298240007367613317292) (lf 6124949611188743929864) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 972878684850651272) (lf 819744752043212816) (lf 1153049059767681072) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 9298077826646756917264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 1130494775464869902) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549875) (lf 1153030365385375752) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2617319431) (lf 141304359002305) (lf 8707655914397899292686) (lf 2617319431)) (node (lf 7046897673) (lf 918828892922937388) (lf 7046897673) (lf 7046897673)) (node (lf 12953575607) (lf 900825483422728220) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 1130522264866586662) (lf 1040479) (lf 1040479))) (node (node (lf 1171471) (lf 3506477) (lf 7969822184643240591382) (lf 1171471)) (node (lf 131403519221931) (lf 1008916274136809539) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259970569) (lf 8265060175009817395246) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 972886381565771846) (lf 16577847527) (lf 16577847527))) (node (node (lf 5838921751) (lf 3309923) (lf 9076590809066900946982) (lf 5838921751)) (node (lf 64325255864341) (lf 6715389541134645952528) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843401) (lf 1130493675550572552) (lf 1843401) (lf 1843401)) (node (lf 17114718439) (lf 7969660047360073564168) (lf 17114718439) (lf 17114718439))) (node (node (lf 532505) (lf 1134986279256612880) (lf 1153030368606601272) (lf 532505)) (node (lf 4362543129) (lf 900803493189877784) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 6051171644292049518604) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355901063) (lf 3195139) (lf 1153052356020912142) (lf 13355901063)) (node (lf 15771984011) (lf 1008901980485607470) (lf 15771984011) (lf 15771984011)) (node (lf 869299194305118384) (lf 1135019264605519900) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 1130511270421233712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854093) (lf 3440955) (lf 7969741127546529169444) (lf 26939175854093)) (node (lf 35737416622125) (lf 1008923970718318659) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668906181) (lf 9298167918430513791028) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033566408) (lf 1130534362850115672) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1677910037) (lf 3309943) (lf 8707908129171172032550) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 7084360451406527102992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069563076752) (lf 1130533257969762312) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 141303419363565) (lf 9076536749378697986056) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 417827) (lf 1008889885857701912) (lf 1153056756886061112) (lf 417827)) (node (lf 516147) (lf 8265006119719660945432) (lf 516147) (lf 516147)) (node (lf 12691792317210438467608) (lf 792718756635082774) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986683961) (lf 9002749775282748817420) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1597579) (lf 14020088513050675216444) (lf 9076689873965052117004) (lf 1597579)) (node (lf 3691307015) (lf 112161125400604) (lf 9076843028238220197958) (lf 3691307015)) (node (lf 1548349) (lf 1144008871808172060) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027))) (node (node (lf 900803498022609030) (lf 3162383) (lf 8707691946493453205524) (lf 900803498022609030)) (node (lf 103915728511141) (lf 963870386754863158) (lf 103915728511141) (lf 103915728511141)) (node (lf 11953940561512599404548) (lf 8264952087519248678956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 1130512370469748792) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 3293511) (lf 9002839860469435924516) (lf 10134659219)) (node (lf 132503030849709) (lf 1144052856904466556) (lf 132503030849709) (lf 132503030849709)) (node (lf 12249052438445024641036) (lf 9371954901322555981888) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091597) (lf 140754334613612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715094462613) (lf 3473791) (lf 1153029268558086192) (lf 101715094462613)) (node (lf 101717107957911) (lf 8855301925681393827856) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832672917) (lf 882790748511567884) (lf 14832672917) (lf 14832672917)) (node (lf 7986913395) (lf 8707691939896383438856) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074084997) (lf 141304358953199) (lf 9076473702282449567758) (lf 11074084997)) (node (lf 3825524745) (lf 139646432993308) (lf 1153051262549065832) (lf 3825524745)) (node (lf 16980091053) (lf 1008905279020367900) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 140748495478820) (lf 8389369885) (lf 8389369885))) (node (node (lf 81000834017453136398098436) (lf 3309861) (lf 6494001593950499291158) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 1008913531800387648) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430036103) (lf 9371954890327439704108) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 1130522266879852612) (lf 1892455) (lf 1892455))) (node (node (lf 10268876947) (lf 3440987) (lf 9003074047650059616292) (lf 10268876947)) (node (lf 12282405043) (lf 810727101253779472) (lf 12282405043) (lf 12282405043)) (node (lf 1630351) (lf 9298240000213807661152) (lf 1630351) (lf 1630351)) (node (lf 62129856897071) (lf 8707493781512778776584) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 4093878285) (lf 900827137522073616) (lf 9076870037741356564528) (lf 4093878285)) (node (lf 3825655861) (lf 9298122862643030704144) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 1130511268139532302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664461493) (lf 1153040260990173192) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4764852231) (lf 141304224686305) (lf 9002839848374808018958) (lf 4764852231)) (node (lf 1400875) (lf 1008913530458210348) (lf 1400875) (lf 1400875)) (node (lf 17114325175) (lf 1080969471201902620) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 1130533259983028262) (lf 1827031) (lf 1827031))) (node (node (lf 9961448974183116652550) (lf 3375413) (lf 7305793441184017317910) (lf 9961448974183116652550)) (node (lf 105015240155279) (lf 1144024264971190339) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490512069) (lf 9371954891426951331886) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 1062958374113345606) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834823) (lf 3309933) (lf 8707691956389057855526) (lf 100615582834823)) (node (lf 93091568025198314593337364) (lf 7895981161854204739600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843345) (lf 1130500272620437512) (lf 1843345) (lf 1843345)) (node (lf 9372026984762366017710) (lf 7969669054559328321544) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 794689) (lf 89620398440472) (lf 1153040264211398712) (lf 794689)) (node (lf 106115288719541) (lf 1080947480969052184) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 882790749048438804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 8559928838321111941132) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1677860873) (lf 3293443) (lf 9076473705580984451092) (lf 1677860873)) (node (lf 59926403964965) (lf 1144009973803499566) (lf 59926403964965) (lf 59926403964965)) (node (lf 1153027620231119024) (lf 1135024762163740700) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876163) (lf 1130522265537675312) (lf 1876163) (lf 1876163))) (node (node (lf 1140957193) (lf 3350935) (lf 9076545771971115532324) (lf 1140957193)) (node (lf 3288719377) (lf 1080987066810892384) (lf 3288719377) (lf 3288719377)) (node (lf 14564270217) (lf 8265042165009354391606) (lf 14564270217) (lf 14564270217)) (node (lf 15906726059) (lf 140754334449752) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910025) (lf 3449251) (lf 9076861025044543668262) (lf 1677910025)) (node (lf 9002857884217955877012) (lf 8264952072126085890064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728659) (lf 1130537656016338952) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 7969741112153366380552) (lf 16175194345) (lf 16175194345))) (node (node (lf 1466531) (lf 1144003925751349272) (lf 1153030369411907652) (lf 1466531)) (node (lf 1564861) (lf 8265060162915189489688) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 882790749182656534) (lf 123709622509769) (lf 123709622509769)) (node (lf 7047159865) (lf 8707610877302113878028) (lf 7047159865) (lf 7047159865)))))))
set_option maxRecDepth 524288 in
private def p41883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d129d5c6ab0ddd4ea637d8730a74f0e9c11652e5833e4b929d2c7890ddd4e8e35786f2a73b12149ce53a184ea107299ed33d12194e7e01785e2a73b00bc24e539b8daa1e5c37753998daa4be29cbc1fb04594e5624386cb0b6a12d29c9c1ad013d0a66152829908394e4695a8918a71f1f9c3f486d7261121d643a890a8b971a2c3af45c98b96172431845e3890a1a9424e45e18bc2187c2f1538d8bfa4bda9c5c48500c613242de938902b222ac48e4bf9830e16dc5fc53898d9616f425a5387834601a404e53858dba01b426140cf8076041c06753838d5a1bca451c97511454e062e784c2a5870034004816892cb00240b548ab92ca22aa1c0c503013d0df61c0840106f94ace32f84b90bb533a603c92b2994311849614c9b89e61abc376417182e233a42188c9a82e3109c2108423194105b60b8801502d94dfe0fc8045041d1cde08f814a8e671cdc33d8732a6fb13fc339537b901618ec05a930f0e260a449bcc99111ab25bc46a53778d7a085a2c7c58f0c614dd63d187c4a6e71e8c35c87c4a6e307540ed89eca6df11741da536d8cf24dae33d875ea4df0b3c406926ea6d3029407753678cbe18c2067c0a5019d1fae409881110d51f9e3f386850fd54d960ea81dd180908be36f822e83d707ac0f081cf17bd4c3622c930ca6b707749ad5363934623f61fe890911f94d861cb935f933a23ae4bf88eaa6bb1b5c41f87e4a6b707540e78bdca6b30acc15d826f01994d5e3f287e3076617729aac3a90bb9211e42381ed88b21d7a0f2c1e503de07b40f38bd4a6a7076c0ea81cf17a94d4605280cca5ff06ec066518ba3164bfa9a7c1fd04de00929a6cb2103a62cca9a5cd7d0fde35b248bc45908ed21d643a891709654d262be87aca68f005c34a53458d9a12ce24384b2a47348e43fd87f923b948e68f987ff24714d0e243806509694d0619f841c8fe31fc43f791d8a67f07ec36d8694917722ec99ec987111d4cee2c38630a673245c4c2888ca66f09b41734961886e2582931c80b24c54cd65cf933383a22d32998c7ab0c611e9e34a88150f4e18c2997cc83039e2f0a996c6cf0ddd4abe0f892af040d4cae222846692fb263c4028885910a25f2994c6e7264f0c0410d91508937121424d5325930a245a40ec80b103941e60c4817f032a41e2991c1d1165516262c48630a64338ac1188e589037202c40d531f9bce06240bb8d7100d2381298ecdd31aa205dc6a64dd3831205fc6e9531b901610b440e53198d9e1bb298bc24f1abd4c5613680ab01dd03563e0882c81a3034400580d4a627204c33087df10994c463de87b70d294c3e2188713104120be409845b0cba217442686d70872190c41786fb09014c2632e9308a61b09b418d82eca61718ec3869262a613204c42e930788b6213a0f5c1d517bd07960f58bdd03ca2fda0f5c1e103d63172982c649105d1206408882d105e1e8c359869488ff07e401f86bb06de0852050c48107fe11fa04fc0a10012027a43cc069013d21de003887910ed4c0e92e8946a6030c6c94852ffa35246343fb91b4a3174bfc8c587f523594bfe3ff87f323294bf62308850a5f71ac437852f983f64be296ac48f25a94be61d2822ca5ef15ec2ef52f58f32139c37a459d8b1a167431852f383f61b5411552f187664b5a170c0ab05c203ba977c6ad0ddd4bb61d487e8a5d70d1c20e52e9891e139c36984c2a5cf0cfc1db52e5823e05ba428c81310a14b8e24681f9009a0092970c57b0c614b7e322863092c309b415848a5930e22922eac98512c114ee29a853b0baa18c296ecdcb1b9218c296dc6bd009a12b2489c94512254b663cc8332a5af1e8c3f452d58b9e139426140ad837602b216cc2d905a6107249cc96512714b4e29f853d05d94b4636f822ca59f07ec11752cd823e05a2965c13f028a0092964c68b0f894b1e13682eca58b19142d352c39026198c3ae884ea58307ec370822ea57f15ec2d652bd921e22664ba8898a57710e423e52b99222229e4b288a6a56f204441752b5930e2432959c6e1045925764ae8975121d23464c688d09267254449952b1910a24c2957c913128a22fa956c6490a654aae21b928a9097204c42552a984360b42953c7b3085a207a952c6e70406442a951c6fb0e5d4a8694d876ea53f238c4bf898e932f265c4cc88dea53b09b4174498b8d5a1f1434286ec8def19e43f246f58dea19e437b488393161c3c44189690ee54a6e4cb899912cd4a660a484a90b5d25b693e870f13221dbc443c88712d949f6217927ca52f49744c4529593364a4e92f9282975f073c5d75291886e11da941c42b25054a3e1f29258a51b07f40ff841ca51709b415b528982c606c2943c811087e1cac41852858dce1dc2938c80b24e14a0e405863f0f66207a456c98d115923864c688e0a503124424986308193032410482b8a4ff0d8c93c5261a4c21dca93ec63f0e1e208293dc33f24f309b421d841ca4ef202c1e787b308ce207493ad25f120549ce19c8396a4e318fc40f4907828e06da445c88b120d254e43a89530ced49be41d926d933e23764b788dca4d7051c0d95269859e259c46cc99911b1499e08f8024a4cb15ec2d452638ede2084930c96924bf26344c548b1933222c245bc951116d49764cc8996a4b710041db5259886a11da457c99713322402444c889115d495e38284170c61) (q (ReplayFast.packedGroup 6 0xb6c9b4547fa8fe48caa40c039093951fe11b824128fb45048f6847f28f71fe492652a790e2219c235885085cb0b9436d92ce8b2b0b94953458b8b2a162aa04c06328114bc636f92f0a8f30f8c23b53cd80be4edc16193cca8ef0cfc1bb54758dbe08aaa39c5a306f14d261a39348a8e309d434a546f824e0092a36c6830e5951ae3ff9102a8d31fe488852bd8d42028c01a8285017a4af424d54678c3e169aa32c6cf0d56518e3ba86eea8c308f4899545f8d5a4cb2a2ec7812659516e15e8330a8b31b449d5545788be10723c2c4750f0a0ccaa2ac4750669514e1b885a4a8a319042d3544f8282049aa26c04128971abc25654498da21bcaa23cced03a630e2a22c0370bc5510e5c48157174d510601d809aa87f1f2c890543d80d6026a987d30f223243d411e9102a8774e0c2d65391a72212d2a1cc06b261550de25686b90b512ea65d481d3168950d63cb86f4a86301b44c64e259c46389431840079156001aa11c06902d54fd695a849ca78f1b6426153bf834202729c4c6b509594dee37a935790ca0282987d30f0482094c879530fa21608e487c530b85ba4a9e36d822aa5331ab42d54133826649f64538006a4af2fdc0e88bdc97f31aac37649998dc2130a4c6c6d30985261e0be93c6930b1b7c9ab497f90164c2a4b6c80b12d9167e36b859e826b063409a47d580c61f524bbc4cf17f125d6218937a92e7205c92b496f891a50c24acc6cf27e9255e3b293be92a31aac4bb494f890e4e223f8c7ed0fe12516405930e81ab204406a482f905e4c224a1c6452531208e4058822840f07c41034497890a125a24cc4850931127e242849e844707cc11144b5890e12d241bc80d106d20f6406883c9073203441c4835901a20d24a0c80b24f924f640592a6903f202c40f44b7890e12da410c80b104120ee406883a9213134ca1148f1921223c247cc95111f124b64a8894e91ff2544496488191fe2202449c8ff112521fe4a2887e913b251444e492b92de24aa465c96f119524964bf892491c725fc47148c992fe232247bc98d11ed21f64c6887c924f263449347a193321e8247dc99911f5239e4cc88e684d725d41354897930e225a439c98510e51e864b987a08cef256433b493b92ae19da309c9410c2523ee49d861291f3250c30948f7927a184a1fec8fb07f923d647b83fc919b23e41fe487d91ea0ff2135c8cd04d5001e43e800690f721ec003487390e6001a43fc87f000d22064408006a8671a2c39753b780be4eda1c0c1ad07014e162479384a767133c9d9537783f24dda9a4c81526914d160329344a60b2044982530188b24c02983c813260d4be603a92f8a5ab01dc96a52fb8daa4bea170c07105c1049e0dc81268f5b20543d6427983fa09e2424c81310912136409884c909f204c427422b83f608aa114c1fb0451085e0fc8216842b07e410a421183f20842109c1f90425089e0fd82268e0b205c382482d902220b2415c8111055130e24784c2869307fc1a4420f83f2083a418c811106149c62199270895b123425652d180ea4b42a00c66328014ff636e93fca73301d49cc53bd80e24ef2989c45f26254b0603c92c0a5b7123496d52878c924a1aa18c52d095950be208840b076d50b65a887cd168150ae0128687045550a62bd85da90f3068443c542780d607ec16d822a8577143c31842b5856a100c15d540789a6501aa12c0a301bd508e01b94068a631ad4298527b88ba49eaa10c06b274d231647f88c4a83f0e7420e541d837a02eaa07c6d7281d506e36b86fb0d294b460fd83b325a1506631385e4a82f0af406f5415874a01d4966541383f60e9c36f8228845b07ec116822b073a0b629d3c1fb274d50262439408a8231b7c1d392d68b3f172c3f1458f8b3e163a24ec4850939503e41f87e2845f01d40fd83b3045d503636184b2a80b07eca02540b81d60092a04c5b7096933a60fd83a719d1501e242869d093924fe2df89318c2624c44bf893ea80b0e9467453a78dbe4e9aa01c6fd0c6150063ae92fca7df04740be81588baf069c9f745d38bae174a9ffc7e90cfa1bca9c0c0772701162e2c586308a8f151c31853fd891e01dc2ec84c2a7f71e5c37853f98c8a16a2002c00501bd4fde2629382a7eb1e0437853f381be227e4c2889ea77f0a14350851b277d4fc60d493ef807a02729f6c0e9013d4fae26286f291e7266447983fca7d3116c42d847ca7cf1a0c37753e581f2021a9f1d3cd276d4f7e9ef8086a7c31aac37d87750e614f7e44988ff124212c624384b0a7bb06a401e8098a7b707ec67453d9833a02722d7c03d012d16ae2d586170b5d4f5e21b82b0a7ab1ab49e9c77d265904d601a811d037a04d29e8c1bd17ad4f3e25993cd81be228c48d53cb8d5a4eb636886ee8c43189c31085da8e8f1bbc34a82750e8e0bb2486c90d130e01949d653c988ae0ed42008476a74713ec9d153c7806e047424e8159121622a64c288a8a78b0ea40b753c38c4e176a298c48d008e14c29e0c2bd0e854efe37c8714a7031b4c24784eb27014ef616d92f2a7771a1c34480248a6314c425645d38ba618c29dcc6c70e854ede36384b2a76b058c0da53b380b24e529d8c66310a125de3c686ee87630eb41d8841c92ab0e8c20e491f930e255433b47d58d96121c9c485bd123e1f544a28976a75f1b4c27093a2a67b4cf404353ad9232) (ReplayFast.packedGroup 6 0x46ec9c3803f29164502a4dc0072376526c1229140a937526c00391bb1e3a3c6ca50823922fd526e91e800704a646eaa3fc6bb042951ee36a9382a49b0cfc22e83b88e6f3c7478d92332936450401f873700da527c91e947f22fe4f6c92686e1045649eca3d524da93e48f4a4d9141007e48cc9268214a8ff527ca3f923ca94b18542ef54a38cf2084aa4fc7372936450435884ef0da61bca97ac14724c94ae60ae81268e6f4bd439b92232936450495c9233293e131c907855525b5527e78d8f1d29364504a50917f007e1ac410a87372572001c8dd94a320ea019c083809d293e40cc39b922329364504919836d034242c487785e1037a16dc63354a39e363c74a4d9141294245fc01f8737000e46ec0e3823921de47b49dfc069277d528601f806b10f1527635882128e6f488ca4d9141007e4ae491984c5012a527408681130a0241d4819923d01461cdca3dc213249b1aeca3d47378d86483c81980352936450401f92b901e248cc13d94a1042a1aec92685e31216243c9928899281202e487781bd0e6e42c2a50d49b2282001ca50847f06da16aaa50d1bb04a647b2a4fc23923d9243635280371219527627d92f5a5ea48f2a4dd2b9021a001c8dd88a5291643ba9b3c57b26cd501e9c185aaa5734ae4a035497837a2ceaa4ac069012d523e0348498a57301a400391bb1e3a3c6ca459141007e4a648f6825304724ae2a45c2490462091491e917f273247b2a3ec06901350aae155820ea5eb4bd49195407a1de2294a039033007643bc91980072376019c04d8097098a51f48bf80612916488c2db86cd096a246495a823923da069c858823125ea450491e847f09f64934a22920ea917001c8dd84ef047a48f2a3ec067280e40cc01d8097014a07eca3e9223091e1b849ed8025045611741a283b9034e52162bf8126a8fb019c2ca924b280e40cc01d809b098a43bc9198f1d1e36018c2db86c7096a246495a92f5247a13ec43c920f22821aa401c849b0a264d42a03d233292241d4a038067015e001c8dd809b008200fc9079141056a0a04a42810316b5501e9198501247a4bd600391bb04a60924a3e52b9a47a45fc43cc6d50d6213e69cb822b042a49ec10941338d7a085202dc43708ee102c15b400789f245fc0358007022e04d4907805b2466134c263923d019f4bd4911405b819e41d400384c509f245fc0358117013600ec81980a3007e45040f88135241e121404f8175004e4ae48589393034647b48778353037a016c08e8132800f033c83a8117000e48cc27f948e800f13e48bf806b022e04d490792b9216221e48198031019e41d4a1c924b000e488c9db8919256a501c24e923d0d2e1b549e8c5010f321bc243cc0cf20ea13e48bf94392496001c91193b712324ad403592b9216200ec088809b0a0213fc27a923d2466242490744ed8d7a084a003c4f922fe01ac067907527b6001c819803b0222026c27684ef246648f43ff91ed074a5242003c4f922fe4f6c1c1806b257242c40679075014600c408b84e91332026c04f85b1008200fc0ba8163241e4504877848503e2016c08e800702b113e608b84f9247a140443c49878542084a43cc98700d2026c43c803f23da08cc8a04987930e43ba27cc4f928fd4a6603481a1012d13e694c92b921624f4427c84ed0a06483c911923d006e1a7448653d1a5324ae485894950222525c8f681ad291648f49e8817721de4e1c01f823722814f4685893d12065526601f820ea92f522c120923ca92b033c83a948f813e068ca485299a532523c8a05299898a4a640679075007e4e1ca48c1c721dd523e262811725324e4c11991eca533045c2629233253248f426684d32446483c036804101354a6691984c525721e64a47920f098e488c36992990de1523e3cc8117098a033c83a805d03e64ae485880410d5e12644b786f100da01a481986bf244643bc0518031090e04742db8881124212daa45d43524a1520e0358096a57300f44c390ef00d2067408b8096930f033c452c1c720e9033e033810b019e483c09ac04109ea026a067c10b00ce4ae4262949123da261c8bf948b012e069c0d681a1216248cc87780cf1232229448888a7026a40cca41923d09de488c3669408914b52448f680670216522c04b81a7216206b49198909291e48f2067d49123da019c085948b012e068487781ad2466069c85892b9098a4ad445280cf026a40caa45c98722fe4ae42628027007e45043548237291648f2486c90d0939261ea4891ed257213140858067277a509c16d923d0dc2089c34e922307060e948778987012e524e00580ee930f018c24281a7035a42c491985b7130d524695c810b00ce3c7478d9491228200fca47923d048245fca1382db0cf2089c1098215067e0a7c14b841d08ae1564199548f8a024ae2a46d48d12214ae60858067013e026c013803f007a00ec8a090b120661aa4a4792b923da52461268233247a4ef48bf52b9835a21e491990ef026a4ae424e548f80ce042c04d803f2282027ca47923d277a45fc11991ed035a48cca42c4c72909523e12684d323da06b4919548d914e06f409d548b89de127448692228933010427d809a819f00dc24c849d0a261aa406782a1228152260338096a90f0b6c0775483814a00ec085948322820a84065548380ce042c11b9482a90b14fc9115483a2fe))) (q (ReplayFast.packedGroup 6 0x539e94b94daa9cb23e44d054e38642538622c847ca9bf116417654dd8fa620e2a6dc44f29b31f3441c54d7867223caa68c65929a153563208672a9a744dc9bf9026a9a317e433954cfa2c2533636a8228a99722144c754c9a04e044c7e049339266268247fc8ff1325531e35d8210a98b263c4428808a98741b40e390e4a98326444958520a97f1ad4a5ec2b104e21cb2a5dc5a929731694a5bc04b271152d635987c529671a2c396525988ae0f7c92c54b18092083aa57c455039620e40a694ad8f8e0ee2a55c713206952a63588210a8bb08441078679001208aaa18c45707c611ea99cd33909694b663589267807e084a928c4ef286148f60379266824304841a442e580e20b928bfc6bd09e225ba2cac0710b2945063bf86f09f9b1af402682128e03011410940cf88da1072003c0071f9a1c048bf80cf048648f2067c0071f9a1c048bf80cf046a45028ddc77f19351e16262849c89d713ac37a40cf819e1ac43c2945d23751e160038fcd0e0208ec8bf4701800e3f34067870123761e14928923d048e4b62a53c0492445526e3549480a7eb002410a52d9a2821ac49965251800e3f34380825523750dd602486bb06ea08528f6c92f0b7d3c7622b928e8f0b1c048dd80cf0f0a48f43be92508f0b001c12a8fcc8f030d2433e82148e03033c36d80071f9a3c7478d82dd045608a400980090f0a1e0491e8257049e47b48a083a1073a52ac20e82970e0209e23c2c0cf05ba1b6c11480071f9a4fd433d875f0cc6117c42692d9247a1ac48a0824b23da1e14a45c55b0de94b6606782dd0db608ac0048229000e3f3478e8f1b04ae093c8f69141073a11d4a5592d9065d4fd606782dd0db608ac0048229000e3f3478e8f1b27ea48f412b824f23da45041d0839d29354fd699680ce87470b6c1d152e986de0852925c513093548ce35784f312df011c4b745479256184a2a2c5450a8d488e358920f86da0852877c6ad0dd942c6354849aa0eb13cc37850338a121c1243cc6d30de11b2619f83b88747043c19842ab898a1bd2152c6af045b13dc37940cfa496001c7e68f1d1e36033c00482ab247a21e41d19033008a450411a8247049645fc8dd91ed0daa08b423782a5022a1e6419a43a3855648f40138009000e3f341d191bb04760944123810122fe47b48a086d527320124358939721de42c41c1805502f20474043888d115205642d892e9244616dc91984fd0de50e8e155923d004e00240038fcd074645fc11a9141009242c490783a322fe41d491186c9000e3f3402b8799270248cc0c8948aa70313f437a520f800e03fc7e65075800e3f3490780f320e9483e9c080071f9a015c9078086a7e71b4c27586f2a703001c7e68179032243bc9c09232a41f223444f920f20eb14fc83a520f800e3f3402b80a3058e037a1d1c0071f9a4ef49799075057a014c05180f327c6488c1d1808727e622321d1c0071f9a0e8c0038fcd27324e048f6819b24650aae01380090016001c7e6824304ae0954127917f23da46ec8a0804d0092011490790b12066135c155922300b24fd487783a5044e0af416d9075014603cc9f153f5800e3f340bc949120ea0b6c08780ee85571a740038fcd09ae095c8f6824322fe529ca02907521de014c0798179010e06169fa888e819f492c0038fcd1e3a3c6c1559033030a033c8a08879247a090c12b825509a245fc8f691bb295a488a43cc0cf22821ac426280071f9a21e48dd823b22fe527e36a86f290f3131416fc7990de9033e0038fcd049e08d4123923d22fe46ec36a80cf000e3f34265920f0f32326a0c2c0071f9a0b7ca4f923d030a450411a824b22fe47b49cc83a382fe43ba0c2c0071f9a3c7478d86b1042a084c21d818521de21e48bf823f047647b48dd8297074521e603a88788747061487781751e3a3c6c1b1841d08d20e8c1f64185800e3f340c2817923da0db4858549f800e3f3416f81751e3a3c6c121825704aa093c8bf91ed23764504a4f801500ea43bc0bc90b106da052aa4fd4ab045a19e410a821306c60a5c16c841d0742089a16fc0071f9a00a478e8f1b293e488c16f907500a603cc043888d113e52a491e824304ae0954127917f23da46ec8a094ad80f21b8411694ab853e0dac10754a9800e3f3407980a300a652a48a0823522fe01e4a0b92f2a9531b4c0038fcd1e3a3c6c35884e70de21e648dd823b22fe01e443c42dfa94e0b7c91e54a780e6001c7e6824304aa45fc8dd82db29431b84115549f800e3f3478e8f1b292241d416f923d0486095c12a824f22fe47b48dd914100e20b6c113822b073a0e8433c949b842a084c1b592d9852e107216fc0071f9a3c7478d949b2376043c9de917f046a08fc8a091ed0d620854109829f052e0d8c20e82df08d24b62a4dc0071f9a3c7478d823b048e45fc8a0807110f1524601480f31149522e39b84b2914b014c45242ab800e3f341559141046a45fc12391bb049e48f412591ed277a41d49cc94908557001c7e6949b23da0aac8bf82430476522aa4dc0071f9a094412b948ba37648f4150949c8557001c7e68f1d1e360aac8dd8255247a1ac436a86ef0ab21bca155c2ab0542084c9bf86790cf60d8c11682d9002608a413c83a1083922969db8737a672021a155c36b0555001e00390ef0e6e526c8f681ad09fe027c08688a4800f1cdc27f8737000e) (q (ReplayFast.packedGroup 6 0x1c7638e87170d2955663298ceaaaaf112441c547988ae51e2aaac26d2aa703a417355518706086c1e4915d2a62478a290d5030ede18442908968aa9f221c660554d8dce1dcaaa5c64f29b5552619493e8aa830314aa0554784da0c74074875d08c20bb21e6c3cd062a119aaa2c6d50dd9550e3a0883aaa83030401240e381c602b2a7bc25f29ed54fe3218c6caa7b195ca6d553b88ce49d441048ff91fe1472a9cc39726be20e2a9bc6e7100d54d632e88550ce554ce0a681b0aa4310b4a9048b591d622d2a98c6db045154ae3e6883929d2200a2a5c54b2a5654c45cb81cf18ad54c6a9581d12a5f076c5a2552d8e9e0ba2a95c54b0abe2db2a94c23522a1548e112950181ca0b9a675c7cb10712db6a808c5703be31a22a5c43717f62db4193854b08b653c49f4847708fa4a3c1de83e310ae340ca9181d32a5231b46358c392a2a1ecc21686e7067233aaa94c1d304be30e40e9844d067231b44058637085a23cc4c4893caa4711346938ced1a5210b419c880b2a46097c136887d19a2236c474821b0602549e1c981c70591548e69386e718d234a467687b3085a4a0c675c98f11c622141af835d101204a410085e705660ac429880c7296a16aa2a5cb6d0a9633ac2af8d2a99d7074c6374ce1a612116c32e884d0dae4b5a5b6cbfb0a96331421b8ceb2862510ca91845b0cba53c423d884d0652504c37a9527039e33845c4952516d9549e37a8c6b1892309ca92c6e7043645f2a91c54b175d54861af88e3131e207a675c85d175f2ebc6374cc18dce0c5c3b94ba58e1a206e930881a8a9710dc2a58ba519824c04a90847708ae340ca8c876119d554861938cc5998a2ea22a5cba5198a2fec1f18ba51a062fec1f283e3077a33045d2854aa88710dc18d94e08a97195c22a944706721b9c3e68cf1107254644ce831b04da11644758885072a0e5c4038219029a179c17482e70a92152c07494432a3f15ec2ee4cc1974a195c22a8bfb086e3314660943119c211f40508459077a0f94681944719e2546666881d3184d33065d2951f174a2fec66083e307ca340ca8c92a8aa3f2184a8ecd2703a631aa660c83310ce4aa41948cc1086e11dc22b8d032a33195ca6d899b24be5454634928319d954560e98637127a30e2660c43708ee115c6818cc1255334a40e98c6c9a0733fc0e98c48998310dc23b84090cae1154a6d87cd1336267492f88eb1982340c63492711a4b051c3d7837a9a0718dc0a3837b0f5e207c1f983c919a7086c1ca4cc5839e07746344ba58cae11545fd8437174a50c46628cd3039e31ac624832926ae11f41de83e508b230e46138cf186721f3410d839511d62674a6d4ce186520c9c5d54cd3886e50c432b8cd30abe2d145c48bab175a536c19493570c7e266c1f2925f127a2de2669c4370c864adc390855f1755331621b8bfb174a50c432b8455198a073c62487cd1072267c46e8cd301424c041798c270e824aa2669c4372862073c6248761077a0f9461c86f506721b9c18b9519236e0c6c6134cc5886e2fec5d29431198a33846248b45077a0f94a718c39184e0ce4a8c4cc58cae115421b8cc51336267492f88eb110a33841de83e519a6190c41687af0abe2e24a8287cd0bce2012670c76101420c9c37a8b890dce0f248f44cd3886e33843e6951f19e22eb419c83c329c60e5410d8cd299c3340c9418ce0998b20ec41c87410f9a3314a718b88974b195c22a8bfb10c621945d283e307ca5474692883b10721ce43a087cd189233140e7930d01d22e22692c65710c621945fd8ba507c60f94a8e83bd133a22146928c6d189230e43e687b32a2934964cd925f0cae218c4328bfb174a0f8c1f2951d08d611d41de81cf2a3e33c42158d030dce267444288eb1336115440687cd067221f4a8c8397072a201c12f8cd3029a055c10c85e71a4a0ba417386590af615242ee551fa506157c5bc551d98d634b46808cef252a536a5d2c86510c6195c21b8ba518d634b40e78bab064e11dc20484571a02536c4cd925f24e24a0c3d7951b19dd2e96980865708aa2e9441d8741184e073c2af8b6c974b218c4cd925f19821d045d24cc1a60210dc6138cd3039e49c49418b6d0f5e3304193928f028e10241bd4ba590ca218c21b8ba518da073c5d6832708ee115c6818ceb8dea1b9c18083c923192e964cd925f19d654740e784330c7e2084383870d00b60c9c2a88ba4aa3b266c92f84372a3e0c9c23b84092a3a15ac632551f933e221c5a28305250933ae4cf888719d60bcc9424ceb815e266c92f843708ee1024a8e855119d5547631d870d127a206c41087af086630e4a8dc14706f533ae92f88ad18ca49c494184330c7e07143d78ceb02520deaa8cc65708aa1d04180821b107626744cf88eb11ba545e1c981c705a154563738802aa2701c401252a981b24aa2a88c7412a05543e30084bf02c21782a59c67d2965541632d867297f754145fd950517ae073c2af8b2caa1b23744764bfb97f6074c5eb550b9326541e4968666aa0b07340ec95072a09542606382b6aa0f157c6345505839a07545a25503a54220ea290c9270a4154060e981d11a2553fe387894129fb4de414654fb8672086c46688dd059553e621c94e2a9ef080415854f59336497c49e54f388220acaa78c45b10ba11f2a77c713191153b694b881ea9d72014a74c8851339) (ReplayFast.packedGroup 6 0x2512670c2f504c20a4266ac85919a31d34633473b871e1cea662c7df2b8132b60b081b498cf11844274bfb8cae33aa5cbc467115e20e239dc55f0e75265e38792768e771ceca978c568e77073c0e88b968a97116c42e95d6871f152c5fd873b132e157c1c74bab91ce237a4cbc73b132e2eac635499797f6152c39d855d071d223e32195b4871f0e3c662832d2a390e3e656888f071e10041ff841f086a511c95489971a060f8c0508c670ca2074ca8a8c6b1312216c92e95b708aa3382633c3e31a4e31a442d92832b6e262422a865718cd265ea2387b3198a0f0c19c89971a4e080c1ae88e3131e55a42b68d20932f0ce41e187b32a1e54521c7c88f195a51e4677838f014211f41de83e5088211644cb8d2b19fe3344676865719e1265e6809446871f51e41c783c91a050e3ea3c899708b211ac68194792a4e54646978cd50862098417a821b2ae623348a6838f044e01d486455198f9a5464ab9c2f5043646548a68d298dbe08a24cbd47908ee4a3c1de9447085234046948d2b19fe1ecc32b833904060d744cb94da9a03340c0e98d010852113419c956b11be238c92e898f2ae634bc696c637127934063d98c6c99df51e422d93e908ee4a3c6938d011a5a0ef467784310c6e563aa87c203253d223e21c888f08b6215c23e488f995a547421c947910c20284aba847d07ca1104a2395b72a32340c2148657111d539e4cd925f29a7349440f497584c20be44ba4bab839e2eaa98dc583024d338641c87c70f965712633d25d10721f1c3e583b902c6348a447c2612b591cee39d888f19893196228826101b21d04aed4baf88b20cc25c4c20307a61b9c95284752231223e39d8bfb0a9657645c4845b10ba575c5d395df2b761c3c44781cf1282534c5bc488f8e1e30e43d9888f26352e9e42e84390c8620b4a9a8bad0c0233825c4c73b175e2fec39d854b2bb22e24a7384310e1e0f8c32b8455174e073c632898924ba20e43e387cb2a1e319a5d3c65708aa2d144a0898924ba20e43e387cb174e543e30081632a1e06d4af1c1b32a7f00f404d54e7abbe2eb621c886328612e2639d8bad1712073c6244bad8cae152c39d95d9175a54fca738940aa7f152c39d95d90e1e10c432b94db1336497c632c8210c7615446324bad8e76578c321953f039e2eb2af1c73b2bbe218c5fd865b2bc3181c33955df975a073c63655dd88724adaaedc2cf11ba267cab255d996b6073c609473b97f6152c2af873aabaf10d41f2847aabab01c411355d385f6098438880b70521490e3739242aba3086c16555cfa1d2071c83855cd8e825592ae2cc672b83058c1dc556588aa195c41d50058dce0c2c952820f26fe012480281bd21291cee39d9565195955f6373830b236d559621a94470872107cabe95651a5155f60e98c6d2acb1c3cae094d38f66223e4c7899111c623541e995868e7732b439d8711111e1554690488f8e761c440e9855518c91cee39d95bd2b9e56f40e9842f2a320bec4478d2b2b925734694488f84c20bec22886570e8220ec4cd899f11a22374abe473b8e760f941f194471a06559419c81d31a42080c21487610dea0ef444794d31a5155963b086f5077a3194a238d0308520ce4101888f18da534eae087b3253d2b56471835c911f080c18586e715aa11d48d8888f25492b5691f913d111f1c94108473b81e205d4ae283bd07ca0f8ca238d030852113439d8c690c6a1b9c18582030ee6259c4b4925d11a2497cab9828d127a56dc1308c6d10ae538ca8c473b867210a43b086f50a26074c05b8ad515ae1b9c18582032aca0a54a69813111a6234439988c911c625a4323825d04b20d7410f82210f5e1ed43d88087105a223c42b891f0eda1cec69555c5ab7a5464ae881d3085e02dc31e956f119e235492e899108a22514ae255d1ab7a573ea8c82fb08a231a432895a92b6e5724add8c6d2b9b5704ae5c9910dce221c3b955c59a525724ae28d2aab93116c42b847aab8f0f8cade55c58cae550aae1c42904060f4c1b055c18e1e20844a0863718d156fe28780acab7b11641908476ab7710c42178c6cab731adc10955858c7e1c3cac24cad995a074c60955b798de074c695557188b255c2adac863256d172e34285caab6718ec41055b186e21f12ad7c6e70ed94a9618592a4ab5b20343e6833926c620e2ad5c99b133a2344475829107e60e52ad4c2fb2a21569e21a847aab4b1f2cad1c97d24e1568640294e9107149563d99254ab3f23cc467828cab3b198c983559b80ea089aab2c42906720efc101835b2aca0a52accd115237a565e35b8210ab2b0984ac9c21b1199549e406880b1a5d233622688f5119a23ac46e9526ab23086c164434f869e0712ac7c33904061ecc49e929fa53e0d72ac6c86529a31904a68558b8c1a2082ac4c70f08621ecc40e898f1322238c46a95878616080c14683fb06b95616abf8820ab071d0441b558186720f0c1ae557f84c226244c888d911aa55f644382cb051a08dc3b655618e1e10c44a080b12ac155ee46b957991120712abbc2110d761adc418557588b20c8c23e55738c9e5362ab8c321251d55be13082fb052155b6323882caad7080c1ae55698e2618ec41155678c762512ab2c8e311a5558e1fd827d06b955869bc829499d7119c480925d19d5038e28780e2aabf051c0d7555d844a4dbaaadc87f1275)))) (q (q (ReplayFast.packedGroup 6 0x9444b98dada4ee16b24b9c23b1c95257e12885d50d9e04043b4800f0022101420b82b7081a165411589730d62257c649c68b0e8d295e28d92bc92e7386c9d38e3b0efe4e04a2f8e270fde38da4afc5950d9e00440dc81bb25c61ac499f895b1b7a3a6428d93eb2579256e209862b274e37b22eac769001e00442028417056e18bc312840d0c3a104c315897319260ba42ea824704aa094452a895b1c663c144af8eac94ab104c3158d8d1b4a366c4afc6b10daa4e9c764495b8c3a18bc3b486250c5625cc20b840d19260ba42ea824704aa094452b853305da009c0078011080a0adc080895b12be146c96e495f850a03a45ae495b92b63b0435089570a36132c489c95f1226126a4adc6c7090e0a1437c86d51b5a386c74c86b10d42255c28d869512b629543ce89529b5b1b54209862b27324e9c6d686b11d931a546f6d2770f5936b631284af0c56179470f8df11c76146c2de8cae94af003c00884130c5601347158dad1c35175620b840d19260ba430e86250c5e18ac4b98769001e00442098a570baa12549e98249048a35c46b08dad8daa1abc9d386950f5a13cc9c145d594ae35142028417056e1da46498dad0eca1be415e8d6512ae256c2ea93b92a5d295e20b840d19260bb40748769007e511c30e862f008214cc2028417056e103464982e91b5a18943158a5727a6367c12482451d823a64a10939907023b3c6ff8ebd0bbe16e460b8caf01662d7a52bc417081a324c3b4803f288e1874317803d0eca1be417482bd004e18943158a571b1a255c4ad85d50e861b1c9698e2494af1d9430e862b0492091452b851b1b4a366c28086d527060e042d44a578d421be452b87149b5b18bc30e8dad1af20a14020803d0a663b246f6851b2a1d54be20b840d25a635a29e9d3d3009a01046aa53d39aca00fc70f53a9874a4b0a96ec53f1d71324e96e8c9327524f4aa93ce1f0996388a9e9cd552832095411586d51c554ea664992dd2832091c124822b0daa35c2649d2dd1926363412482311b4a4bcc6c94cb383764f4a649c61d0c5e1da40208533080a105c15b92dd2752511c0208765192632cc70f4c93808209241188c930a363b049798e4e99271d9464953a99c66092411893a8a5bb1da42028417056e18bc0dc861d03764b8c024853325ba3b246d68ded0a360a14a87c1bd18294ea673092f31e094b7630e862f037606e497185330ed200fc2028417056e4b746a2823b1b2608ac36a82551b494b763b2828525ba32ce28d8c93992632cc17f856116b94b766b2823b1c9e08ac36a82551d814aa62e683b894af257c489849e8ed3101420b82b729821da42028417056e06e420681bb2a1e4ea4a238a5725ba0bb417481fb004a549ca978dad0eca298c9548da50f2a36baa97ca050166146c4d7952f0aea074c52f5527a88e28146d48e2f016626bc0869519848e35d296ed447037206ec522951925ba3c541608e5d285707eca1552dd948a295c28d95270c5e06e431281bb25ba07ec0129569891e1532a93c1b9037603bc2b0855b2a5e00943408a61095a549aa97c48d14c6549e3b28ec8aa3329140dc81bb1b5236b43b282c10586364c6c481fb01de00942b08a62a88f5464a238da8a753543c3b48405082e0adc31781b9081a18740dd8533091a00940fd82e920ea4b745229519275236a2a8cc281050a38ba96ed2dd05860afc73052dd8c5e189430e862b1b6a0b0496e5075837641d2a87c769080a105c15b862f0372103430e81bb1d0a365c7448e152a320a24299848d004a07ec1748e45148a0b1c6dc90758aaa03ba3b4c405082e0adc31781b90c3a06ec3b48e851b2e543c70a95190a66123401281fb1c8a1a2434082371d021dfc83a55199c2a0a240dc81bb14ae146c73a848d004a07ec3408e45095a13d4a8ac2351ab9543e2028417056e53029d4cd931b12363415f828314891da62028417056e4ea42a1840d0ed20b9c3b481b90376543c1428a45060253049909515004a1dfc53055158efe298aa60c1b903765302a87cd93046208f46c6949d1b49530610981f90cfe009252bc1b90376295c52c8024a833506411882471ab15066708823b1aa94c869908249047a38429d4c405082e0adc3b481b9037639749d4802503f250629d4c405082e0adc3b48e5d275250661188e2ea7a704340774769837206ec0fd80250cfe1da49e982131c5d4f4e33f86db04923c043bf82470de214046ba47698c3a18bc246853328320a0c52c876927a609246d253d38c3a18bc2468533050629643b4867f27a636ba3b4c67f091a146c3b48ec127a63b4a3b4c283091a1da453187831da5506633f848d29820a1452c851b0426387a954c405082e0adc6d48d9725525062a60c2131b1950666cb823d1b2529160dc81bb148a290c01252a9837206ec0fd8025091a367ca0c92a9288f0a0c6c6541983f606e40dd82551a8a00fc01293a98cfe084a954c48f1b4213242ac8a5281ab191c21e80d4a4ef0dbc1084d2f8d6a1acc2d247bf8af617ec2d347b984e60bb214ac7b90f7e1a52147c29507ea0a3a690c65f28321532681c1dd1a03074c5a14cff8a0e14ca677c77927511cee31d94c12ad10e3e1c7873b16d933b64818466932f108c1878447132d33ae201874e85df3dc489b824321f50bae177840b05d51d3e074874f064a0bb24a2c6352a16) (q (ReplayFast.packedGroup 6 0x35740b9802901fe16c42ec8e790d86016499c808697fb1fcc74044e190ea04ac7408bfd1c8a4e9c27044a390ea04ac74081b9094605a41d484e0894721d40dc81bb094641d42468dff004a07ec72250758bce18743158ec98b4e3a560dc861d0c56514c0a54dff82563a040dc81bb25c637b611b8e149bc313142698e750d6a25ca251c87502563a046cb84a31c8a2ff611b82431c2a00fc6ae44a39d02128ca1084e18fe63a3a251c4a31cf237dc2f384170c4a10343158d5d030e4e9c74785df0b7226642ad92d309c22cc24bbc24f1c29128e0138df70bce3a04312862b095e1b0c26685b72812018c2ee891912424ad44498de11aba061c4bb8bdb010e141425180b317f93786020803d1cea24246ec487582563a046cb8e7d10ea378473c8ded1aba010473a84c916b537b6013824f04ae134412180591c2a39bc7228049274e37647478ded02ea06946fb80ff0e6f1cdc4a74ded80b2009c07f93a91bee253c0bc87369bc304ac7408de11bda35726f0c87502563a0401f8e15046e37826f6c2431bc33914655c6e10456105c20692d299270824158495f80b2015c02a8e791c8a50146fb4875837606e473e895f004a123c73c812b1d02000c52b8e7509922d6c6ae80590d861a746cb803510ea12725f2c257049e39bc9078e1492bf04ac4af8e8096b713fc1c74a578d6a13c44b9c52b0959257e0fc81fb121f385411b8e44825704ac3a3890f000522760e88aba91331e2c3784747837206ec9dd412b80061aac6cb8417080a1034013812b1cea1d1c6ae88991cfa13543c5889d121e1a0c36786d50da61b443988e4505d239e474782b100ae13849d98049124237644498191010d243e3c593aa913b1e2c355889d117f153c378489d882e103436786d50da63a2472282e91cf2015c27090751b72028c16393e2845b08b437748998baa000a3a3c12b00061d1c73e85030ed31e2c37a4747807a187431585e70b4d17563c593808257000c355804d0082012c70a8d5d02563762270c1bb01e203cc0778db8845b1e2474a412b8c4a18ac12582351cde39149d393990daa4e5c7478df7070601541168e7d0bbe16e49f788ab123a4ecc73c84e11319000e3b4812b000639d402680411c2a35742ea824f046a3a0472284f78d5e13dca4f45d5808235740268e150096187431584a50b52093c11a8e8128f63912001c12b1b2e3a143b48405082e0adc30e862b092a1a8428d85d50512385402485a70092125430e862b0006084435d85ac800700fc6ae820d0006135c2658e8127e639e2001c0491bb200fc6ae80270936243c48a889911261d1c07f8087000650723a3c0491bb200fc0c48d5c8bab187431784950a6604ac6cb8e850a361da42028417056e175401f80491aba1d1c44e8e6f04ae08fc7408e450daa4fdc65584fd092a295244ec74710e71aec93b4747892a25ca2eac61d0c5e1254299812b1b2e3a1428d8769004e101420b82b71c2a17546ae804f0e8e357470a824b1cdd1d1e28d86a10e8e05d40d5819f1cfa37dc26a805501fe4cf424d47478a362f94042823519563914a0a8df702a2061c65785fb1cf9175660a803d037a3762095c769080a105c15b862f0c3a17546d4895f0a663b143a38d75007e511c7178a57025614041248f0082573b7c01f812b1b8e04344398b5b182602cc65548739c5e131c2648ef11e020e041228ea882573b7c01f8e2f0d5207c401e8deb090a009c05180f700be06f459d80b9011e225444e8bcd10e622fc095820694af14f42ea87690e8e35d401f8e2f082e1894206862b046209141248e5d1d523c0436a940504565084277925105da177c0d693ec8e8f17542028417056e1da400780110e8e09547804747848e38bc358862f082e103411d82511cba3aa436a822b12b61a5438285950e8d257e02680412a3238ba2eac76919261754315861d117b010401e85a68bab1da42ea895f14ae22f428d93d31aca37b476448bd92be17543b48405082e0adc52b8c931bc214f46b48d6d050a009c8dd93d31aca012c6a68dff117a226405e85431a9102f605180f7017946ee317861d092a131c2998caa9bc31da42ea895f14ae18bc30e91bb092a146c2998de0a3774f4c6b284f31d9309246b84de18ed217544af8405082e0adc52b82850a86352407b811916b9324e4af8405082e0adc3b485d514ae0a14317861d1926125428d8533182a101420681d303a232c4652867108f9324e2028417056e1da42ea895f1926295c1428d650096353408181bd1bc22cea6ffc6a304020a14103941904920d6436d8d71270635f26f0c5430231324e52b8285008200f464993d31bbe040c0de8b3b011e2f341188245049205dc7278e991d824e646ff4c938c3a18bc0208533007a0a1428d950f0a361874317853309fe14f46558de10992379c367877f21de25ca52bcd45008200fc01e8d8d04923694367897314aa140c9c14a558c3a18ac2d3495f92be175452b82551b4a1b3c6d28769001e00442028417056e103411d824704a2364c6c68a5504561ac46494a57847616546c9495f8baa1da44af8ec914ae09542a18dc294af095452b8ec1009a3b3e1238e2a94af04042658a569d9314f412a8eda92bf091c4af4ded8d9e46ea4b9c61d0c5616b24afc95f00fa50643b48405082e0adc0dc861d0c5606ec97180490d62) (ReplayFast.packedGroup 6 0x331a09cd27d02714fdea4e9418a79b37fc6b8522381ae35146ae810101ee002420b840d0232362403a8d5905ce0afc59e9419047a08e40de8d711ac2488c6a64d89838e3542080c0f70202365c07f80f51aba019c6dc4101820a040c07e8d4500ce362207bc003020204ac07b4e53839a2692504c1d3141136864d581d11379340e6818b9c9b3f367c6d284c91b4132ce269838e99570e3c4b9ccab12e613242698ed699573ae476084cd1d7925ce9e68eda8ef319fc340802482571ad402084f512e503dea0a812b0ef20404659803d007e03dca0a812b049236346ea8cab080a105c080803f056204ac08181bd071e02447294caba64232ac9fb4e538256000c202840d28a62cec3c7830708fa2d0a659d415020204ac0dc81bb004a19fc65980971ca60c4ca3d81cf1431394e04b89ab0cfe0744a3d89bc996703dc09581bb0372009433f848f282a04040018417080a10340868e5309fe32cc2b980950562518ca2f8477039a1382a2fc61d0c5611fc2d24ddf9b3e3a640de836d1bbd394e11e82530e8e02741c793f7042a394c2648e4f28be3a62729ce5328be3a729fbc24927ee1324711547b8e8e1014206928f28f208549cb9320a8bf0f849cb4cb38d1a19fc2b985670e6103de0808cb327ce03da659d41502561de60fc81fb264103dea0a8da5020204ac0018cb30ef2150c6e180f728be518e20b81b9081a06ec35b803f042a1d1c0128a3506020c545048a1905ce49649cb545fa64238ac36d8245038e3a9497c8e04a8a704040958417037210140dd8b4d13560c2c0128b3b007e0ac207bc5431b8603dc3bc81b9080a10340dd81bd1bce00f4012848f0cfe3b6ca2989d3012e0c540d384771379514e01e87790df63b040dc861d0c56514c04e814b0ace13fc2d287c10e59514e04a81a9071e4f362638eec99675054080812b00064f34a298417081a0bb46595453a82a3694080812b037206ec0869453004a026c2a785590aae517c4d581d31399517e18b8a3501662bb2a29c101021a50546d2812b082e101401f803d056238ac6f382810206525a659c1010c5e189465994a10a994f3630e862b1cb24c8411c86b7007e0854752847f279950760de8de6a82b0404001862f082e189420686ab0f16140437886cf0daa1b4c1748cb30a994fde76082491c3d4fb601f94c0a7d700f40d953e7837206ec246804100494f8e4fc81cd145d4f361b685aca77307e401f8024a0eb11fc2d64875940607344f2459589920e3a155c1bd168d04060958875055635c408084170b2a103429f82ed0476528472c410190ea0aac6b8812b1b4a165420b81b9081a06ec76d907505d24ee47828edb0d8e35c408080291d82132c9e653cf837201241b681ab02954f3602c84b304a224847528893010e05d40c4817f1bce505470253bb84a23a9283ac875055635c42ca8f051b4a04ac9dd8ec1099641d46e18de1071d4eee09581b903764ee69718ece85570aac2ca862f0c4a4ee4369854ca7730aac2ca80030f161aac96484e70de14ce674e84cb1d310aae001878b0556105c001878b0d561654206838f1bc222fc1745319994e074c60852dd880a103423b52c98c5e18942a652bda5921cba8ddc6ab27ce1cc26f0c1bb0ab603ba4adc0490b5922fe36a86ee8b2b000c3bc859512b61aac67786cf117d256e001859510ea04ac4ad8d7097fb132c8dd4a278a9e0e3a4adc6fb0476091c1288e591c563a940fd86db0d6e53044ad80110d29165600188750256105c20282b117fa37846d287790d6e289c2ca524b8a0a0e3a8ddc53d1db516562ca86db047639622cac53d1db60164080924b1e1a1b2c11d8e590b2a08ac6e182bd2375492e11d82511cb24e9c75251bb81464f3a6f0c6cf00061de4202841705621adc3774bfd90ea000c2028417056235c436786b728c5289e0dd81b925c6131429e8a27263235c2513c4c5144e132c98c8eda944f131498c8ec090eb000c20b81b9080a06ec43a8a271bc24b8c1588bfc9bc314f46ff84d709a237826ffcd6909923592513c12b04aa289c6f6812a944f21d40958417037210340dd92e3144e35942648d690a7e0bb411e94a11ab135f605b8b5290eb04ac12a887497fb1ad45fe48759afa21d46c24d7d8ab20e3a43ac12b1bfe21d46b68003047a35646be82531ac135f63388625274e360495388250fda35f283ac0a301ee4f326ffc0031b0a37fc6b28d45025600d429e8d690d8641d46c086c30eee1bec34e85431a921fb402f8d7d09661acc41289190e5a4ad492550758eee1bec36b883f0a861d7c6a482bd014603dc747c05f279d37fe09581b9037637fa43ac12b037206ec43a8a271aca37fe9718ded849235526f0c53d1d712ff62958cee944f095409548758bce04ac00184950ffe1fe43f982550c3a18ac6b08d7d1b0a360435987a3104a56c42d344a38df64cfa095c12b1d0221d425187ff1cdd13864f181d113e1128e43a812b1d02365c00181b90376128c2708de117fa3a3c6ff8df720ea46eca1081a71c8a37640de8ded004a123c51385b71cf137b60fc8deca377000c0958e8110ea13846f0838f1b2e128c5fe8e8f1bfe179c0dc81bb1aba06c48dd80250d022f928ddc48d091e141283acd9702563a04251800310ea13846f08bfd1d1e37fc2f386250c56177425c838e9bff05d40dc81a10752))) (q (ReplayFast.packedGroup 6 0xd662f183588ed34d6c9a64359813e0d6401e804109fe29522f1c359001200ec08b80f689db06e40dd877887034c844878e8086b304ac2768113022e03dc045806b00da0d6435b821506da178a1acc76926420e3c7408e4506b213241c045e382561874315907489db04ac30e862b013e13fc76443819db608dc71143599c3e08dc7604185854656e2001c359030a35d42748edf0a023c0436184ff1de213140dc800312164c94a0487f31c123c6c3ff80691d520ea40d0816880070d641c08ec5000638bc35480390f0906160018e2f06b2061477884fd2a5d06162768edf00b201f41c08ec5000638bc01c8359098a179c28285e31c12061c0c28087046a091c72e8e85277a03e46e345e386b201f427683810bce14140018e2f046a092c72e93991d5113de2a780d089db000c717835909ce54ba0c2c0031c5e0d641c08ec50d5200e4262818480070e047628359098a13b40048027008a00fc02480031aea37ac27b8edf09ca139c7788f01032224242f189151126090c0438e5d00a6528416d8dc689ef13b401f8d7507023b141ac805909ee3bc427e8f010d8636a4647888c9b530d6427b8ef109fa3c042f184ed007e35d402c80491bd6009c2628087282a095c0ba81791d524ea470445e389da00fc6ba8009008a000c6d480f101e657b46e344f789da00fc6ba8059009237ac0228da9004e0d64262819109ee03fc04344f789da0024022800306b200fc25783810bce14143cc86b11aea223499293b3275a3c6a276c4f706ea0d642768f0109fa0e0452a44f786b213b478085011aea139c76f805907023b1401784fd1de21ac426281bb1e2e4e7c4858915264a224c9d98f1b0da213dc6f58191010e03c437787990aca033408044f786b213f47788f17294e1ff475444ed86b2178c6ba84ff1de213dc1ac85e31aea13fc778847f09d9178e37185e31dbe123cada94148bc70e04762802f00fa1b8c1ac84c5095e1414a0a825504ae3a1475493cf1bd64e2c78a92e91e2e178c4859325276e371c03882db1bc14ba635d92e8a7170e04762930b0db60b7403a8229282638241c18007023a05e49c54c8fa64a57921c0c35909ea35d42798f0109e2187431583811c5e013435e8c8f04ae3aa497485a8991f0d642788ef109e63c043fc85a31e2d13de3fc8f1689db1ffc754438186b213d46ba84f32a5d0d669dc800907023b141c784f71cba0d646e3807300ce3b7c6ba84d1099e3c0477884ed29810d6627b8e5d071e0e0476293b90012105c202840d0826035c0e38e0900d201dc6ba8edf09a2133c7808ef1246616642cb8deb1e2e13b471782b906fe0d64aec8e8505ce0afca238c8e89db48cc20b840509da576415b44f7871e0e0476293b900f201ac76f8d7509a2133c78084f71de10e061c783811aea135c26584d51e023b7c77893f32772006400495b51cba530611a8e2e87034ee4004862f082e1014312806700d601b472e8edf0992131c7808ef129821ac4a4e8381056e563e4ac854c8703044cac783811d0a08e475454c19cba38bcaec95baa773101420994c11e0256c46d480032bb657ac76293b92bda371c1c784d709a635d4778803d007e4e4c6f58e2f1d520ddc0de80f506a62cfaaf6c1bb01de0b6c72e8243046e35d401f8e2ea773576cad8800329823c040dd93b901de0b6c72e8243013635d29dcd5eb1d8a576cad88da929823c0420b81b9080a06ec1c784c909ae3b7c6ba848f0a7a00949dc82b91b8e07ec72e8417081a3c5417882c71362281c0588a42abd7530478081bb03724b8c717848d2bd600940fd82371cb957ae0dd81b925c638bca608f010082093c6ba55e796aa02dc5bd55dbab62000ca608f01037206ec08b8d75071e135c76292e3049e38baad8d4c11e02105c0dc84050376576c08981151aea0e3c26b8ec525c6011c29695b0abb7530478095db1d8a579c01d8d752bd3135c1c755e7a9823c04af38edf091e06e40dd95b5004a39740fc82371c5d579ea608f012bce0e3aaedc0472bb5579e26884c91aea3b1401d95db8a5a4bfaa8cc417080a06ec06680d1008a0acaa60d5db298257046ba54c1abb6546472e823b046a3a14717804505425302a8cd5db2466105c206861d0c561b5411595e7091e4b4cada87990086546437855e7abb648cc76295c51dbd579626584b2abbf06ec065855501a5576e16f8002abb31e649c055c589960e3aae0c113288156ee1188e84ab6f07340e98becab6b06e40dd81fb00f20092ad8c2b301a5563e02281bb0542044406553f38d624fcaab9c6d30ddd54be1278f00a77306e40dd93b8aa331ab42d6550f80ea0e94113549f86da16a2a0ace5d04863c02681d4151a05525e31f8433104139f674084d11cf139d63c9878b0f1e15641c7856101ee002473e8d691cea3c4273ec12b00da027c0d689729ceb135c26c82551cea295c73e547b89ae136475e49ed839a27b2a31c0792941517e46a8904a8a738cc1278f04a82b07440ef8b4aa7ef4fdc72282551cb14fde11d82431d01488e1288e4a9ad303dc00492231a9201c4a0a8405082e35a415b93f71ab935a6a0a80f724463524039807100de1aac6ac8d5d082e1034a328d7905d20b046b486d10f161bbaa0ac0f724463524038927d9ab2357411e8d709ad335446ac8d690c4a1034209862b1b020eec2f285bd0722) (q (ReplayFast.packedGroup 6 0x38da0c9c24f1c4e13644d9924b00f24e9c3f98e3a804f02e4013819306b2374a0c9cd61070235c2013c0b912b21da410086b7030a0a8c02480450012009c026821126160d2c3c983a3114a4f4c6b08d4d1a8a35c46b68193291a2422452c0b912b235546da80531b363bb47528da51d8213540cd80a301e6021c452888d1db6227ca0b94629b37014ca3d82571bb6366c74c8ea103222424079933c92b325646b88d59048235826dacead04ae3c126aacdc304ae36f23bcc7791aaa35641198d609b5b1e44a2a44e1837613826d0ce61046a38ca647ce3f046a39aa4d9cdf31b6a35c23b4c7690ab636e46478769022a1e4c4d986b7030a0a8c0249381042206ec0dc92e3071e02146d0824304ae1ba426b84d11c9e3a646ef8eb927b60f845ef4da1871e06ec0dc92e30c3a18ac76084cb1db636846d68ea4936736e46478769021e02e431786252bb20d646f98dd326162ff44d9854c9b73323c004818514ae37c4aec8df300f20e3c6dc84cb09a23b026f8c55b0ed137ae6e1824f1b653786702824f1be136e676d824f1c45323e3b4855b1b712ff6375838e92b3323c6f047798ef2092c11f8e108ef3392c11a8e1a8ed31de427e8bfd0ed22564004807100ea06146f5824f1b66071c6f849598ed225643bc4dd39d4a093c70d435984ae0d623b4cbfd0ef213f43c98df3030a0a8c19a87690012374a3b4c4fd080a103423d8de10ce2065430487689be737cc72c82351c5537ce121824f1c21378675282431c95374e15183350d6e08440c280490372101430e927707be0f9423a8169105a374c39985630ed12ff63bc84f109fa02e430e862b1ae22ff46ac8241046e35846aa86b705464f3c6d64bfd8ef202e44ac807100ea36246a4495989ca18bc312890f261615323bcc95917fa1de26dacd59046e35523bcc38f0ef202e46da4bfd92b21de41c78793010602146d08bfd14ae01346f94da1881a104c1de8257047e396437093db00f24b5495484c297fb0e3c375838f0ef21e4c20b840d1d4a3b044d98e59046a38ac151833117fa14fc17849b3a80a518c70282db1bc125661c78793017226cc6d08db9010602146f98959049e57646fdcedb09963b026f9c4050c3a104c52b852b0b2e012c37a857706fe19c4303882d164e2cdc37587b31e1136e61c780b92bb236d63758d709b431e4c05c86b7030a0a8c0268049008a084419a8da12bb24f326d0c083010a4ce4aec83e51b3e2c84375941c93671e4c05c862f080a18942068413077a26cc35b818505460134024821106620cd41bd847b286a209439786fb0a9a0b6c9e68c8f84ae08fc72c49b38f2602e41c086f506b12566a938d548703093412b8d5486b335c41258e2a817318bc3128381017201aca1c83590dc2045c487854c86b30e041ac80b900d625641c787851b4250e43178625284e4e5c2a6806b081a104c4d98c8e9b4307ec03593e712e6123c9ed8c8f2b6a00f46ba8bf982c606ca3c2c78d0daa2fe205cc95901720e0443c83591d1e1e14754495981720e0443c835912b23a3c2808ea892b313a41c0943900d6045c964890f8376521a24ccdc301ea369205cc38106b212644ac8da1071e02e42748e9d28723ab475286c1022e1e4c1998335057a0b6c1548dbd121e366a6d0cea500d607ec9f38e99081a104c6d084d327b6323c75089b38b9e4aa205cc06b03f64f9c30e80b9091e323cada803d0f7d02e64d984c5081a101423d8791287218bc3128e9d01720b6c2a640b990f2386c03581fb27ce3a6401c94391d5a06ec11580ef06621d1c6de827b055200f49db8d9b1bb6246405180f5037a225c05c49b380d61014ade80910e8e08aa4acc6ab0f1a1b5428086f089330e0443c8359080a10347478ea50f1a25646de80671b8e126419a847b0a0250d224cc0671b8e06ec077878d05524c044d984991b6a4d4a24ccd9b00ce371c4d9803d1bb606f424c8dfb02ee2c846dac0930de926ce280809a8933019c6e384991d3226cc0de8ddb007a36a60ce80969367019c6e38b4303ae2c8429f850103463a741c784c71d4125661ac838110f23a3c7528e4b082e06e420681bb01ae36a403481171b6a0aa46cd80f512b20bc475682c713662cf44d881bd004a00f46ed49598d5614044ac4db58f1a105c206833128ca0bc26d4c359038e37ea270c2a901950e061ac84e10702019c6d48dfb038e36f26d4c38109c201ac0338df3038e36d411c8db89b433a9474e84c91d310abe35b82af04250e0607b803b1b5206e40dd8da1004a07ec76f83809b4303dc2068359080a11dc72e81131b4132ae6558e2f83a2077c5174cab9432074c55f44e1881a0d642028477037206ec03480f7007636a4778838103f64b449f38025091e13846558e2e89c3123c03481b90c4a18ac0b5809d09c2176c2ff8f009957068c04a8caa9e0307640eb8abe9de301a407b8edf8a025702764c6d512a13b160dc81bb153e2a840124df39be608e41198df710f237c2754ce2b04663962747ce8f049a09047084e8f9c3608dc7254e859b4239760e781db143138be29792fe9c3f2724704c1cf145537ae7028de1838e370a6e3c107021603da1acc359035a069c0958a549b530abc9f64d75822e027a647c4e91331243e05180f51d1d21e601f81848bc74d4c2f147858f1a1bd23bcc78d0d5621e22f1d3231641) (ReplayFast.packedGroup 6 0x9c420e413982720b2a76fc06701353b3e387826105193b16331884e9d7306dc754d47d03653a86076940a9d3b06e41a092789d33180c0da4e9584020dda73ec14706ed39e61fd82c89ceb0f14627495d80ea08aa38ac95d0e2939be0a3837c9cd7104420184171c2939760ab8c029c9f104420183789c8b04f40124e3b892255a271bcbf502a2341a581c37906f601241094aff95fe2c0c34a4e2b8e1e32c2713c63b0c7e31ca712c50d0e09388e1a080249bb3051c6ec4dc78fba371a70dc2e91c0a0bb2284c5090a1609e270ad28d28e21072708c0452939382e03893a69c0b01c49cb43ed828e0fb26ffc461258d37de1a1841c9be719f433c87e89bab10ec6ea4df1843645626f6c06b044d37ae136843b000a49fc1584de187f60b2a6efd1b7299a45626edc2090569376625086090b553756159836386c610723a4c74910a1374e3ac86949b8f1f6434a4dbd84e240ca4c3c045130d36e638692611b6b1c34ad947498e720b2a3a2c7450e921a526d9c4532b51368621994fe9b37113ca954d978852558a6c6c4532a8521de0ea8876998b117c662480f87a656223eac7d51bfd1e8640787a084d707d41354d458cae3512685c44f1a15246e036891a9b1300e48584d81887257226bcc4d5273d35a632195349ac31744978494f80c6253a6aed2390fda1fd43f991da9ab3123cada488f8872223a27dc4fb2899266603c89989aab01349bb4d5188b64c1ca0d884c9a9b4b6c29882b09a8b115441c4d23887a051c3e0837a9a17194ca6e4d0990e2328209cd25d106e0e344794031814600c409c4bf386064caa5f2c32708f92a8643092ba94ab0ba417680a52a2525de21d94f306f1257e2da903c92a31cac982492188c21d34425439ba72212721ccc39b07ee0e6248dc4e92b81243e322850726cd22a6454890f04aa090c826490fa0aa08ec82848a99e8a3d1c11e8f4c914b3d141188f429143410c82682351e8d227e2fa85f30bde348a44bce050ec6382a07dc1b9037603ea448c825111b19c44334877839a07645a547d589a2135c75c478d83a2345233ac0671b8d175653a81d3140d1386063872c89bf1c8c06644b380324d1a116c1d317a903ee0fc80450049037e26f80bd8a564b6a002c003000a08b406f93f701f60abc07b8079045a037c07d82af01ee4fdc03880bc81f703ec4bb8e8081f7095476740bd81be18bc31280bd0a99037e11680b91ad235746b882af1bd902f637d822d082618ac9fb86db09c24be42598255048e3b6c6e18e051c56121c02c80fb0d6e0abc07b8da50032002401480a3267e0854109836d06de09ec6f387ad02f20474a0982bd01be2284451889710ee246c44880bd0cea579404385131d82131496d44b3845a138473e8df71cf23a044af824f0d86385425986b7055e248407b81011b2e224c0048029010e2f940bc8dd889c3138412b82551cdd13869dd8e80845b519411682af01ee02e46b484e10f1a01c403c92c889c31384355822d055e39d49d644e18baa138436a822d0d560abc07b8009042a02e46b4878d06de529c315861d0b511e363c692231c891e3611d823f1cdd1386209862b045a0abc07b8009293a1aac10a801903f21bbc38b86950f761eb2157c045055d08b605c80270daa08b41c08d84845b02e4013822d0daa38fc1c0c6ab274908b636a86ab048e08b2013d4191c8a545470a40058006009c002419388ea21a2013c0271d9213846478ec909c202e43c687790dea1034312838103261ce442884750aae21ba270c6ab05461e344a886830e620e8e2a786f487031e34a2c4193a8ca3b2401386ab0ed239846d08ef51e4a08fc1518ead24ee1fbc790417d8f3e1f52013c78d0d5622fc05c87690f1a1aac01381931aa235346b6817d1ab2189420684130c564eb42ef83bb1b020e442dc81b117e5064e05c80271aa235643b48d6d0f1a1aac20b8625081a104c31583590ef24eb42ef83bb1b020e442dc8d0903263b14a328d7910a2342c3a08cc701da0bc20c9ca9f154202e43c686ab275a36043b481bb00124d2c1b892cb07d5009e05c802703261de41acc0490309064e3b4878d0d5606e4312862b275a067c0c98e95001205acab985da804f1e34013819389e61bd20c8c04d0309009e3b48a54800b000c00286b70546009c93b8769030a01340c3c0490b55001601380b91366001405c81591a921da40c98d8882b301c41d140058ed2009c05c89b3032637840c88005001201c46f5815901e203cc2708da482b31da401380b91366064c6f081911dda001403c8edb0b6e133c715802d030e01549ef40058ed2009c05c89b3032637840c88e2b005a3bb40c380550c4a18ac9d38f0d0bbe0d64002888d010e131426789991db500162dc818700aa4c9444f88a927663b6ca3193db057a0b6c1c18deb000a05621acc769004e02e44d981931bc20644078890f1bd603cc6d282a90a5e03420c9c1b90c4a18ac03a92d1074a50142ed817283231da41278e27017226cc013819306b237540c884d90c4a18ac0a683810012011c9d3930b1b1a177ca2988a51c46137c4cc48a5a92236cc1d1c10f121d0e0602a8769049e389c05c89b3004e064c1ac8dd5032200ac24684d903f618bc0dc86250c3a18ac0dd95b5004a389403886c31bd650244908893010e03c407984e11b190d6671385a30ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x456203dc4bf00f55a8e21388208f4f1b743d356a191d61f341e0569f889a1154688569d84c210a443e56098c7624f2964c7b310390f0619c83c125914f7627f93dc904710b441152a38a1a1cc21a8c8d110fa0d441464e2ba5461becb404d359c5634d465e87111a7d38aeb04870d1c555826b048cba92a310fc4a8569b887e1072b4cc01d002e03bab4bc45f0cc65a4c3a88850ad2b1c643938dc6ab930fec19b95c90591535e22594d68f4b1e943e25663acc618c2b49c6630d2a371c3ab88508f571eac2c18348ad231c84b15882aad1f4a5ca9e568d82520d6a1a3c347076d5a2e19c835cad13006c00680ccad0f191c95b568590ce510ab35c72110c259aa41ec6531079151640886470af617f42a285dcad0710b46da566187f60cdcb30403b80760332b40c6790ebd59fe1a283b8acfb10dc23e567b8fa20e6256ac7df280123d656a88f4acf30f3c1ea8bf6acef1c1c3d788308f471e8c3f256758e0e577293cc45f24f11ec63d887b50ced59ce3698694ace310041dc43db99ce0f6c5f8566fa4ba3632b36c7af2ad959ae32395dcacd31c1c388930518e55576aae8cc9089e337ab33c7070e224c1467956658432035c17356638afe15f41a452bda3264af48c75661876e0864165565f889e1f4c9b08d0a910304b40988880a57b1acc95e565d8cc6058c3ef938cacb70ac4b28c6b72ca1596611282e6acaf0d1420e565585660114b29c6b10429594601f8214a3e3262494143f98e8247c2168d1f52c6647a2166c2d107f20b32b27d2832c9b4a5caac564b8d5a1bbc34287c4ac931ac415a5647a3ea531c891559d84065672b22c1630cbe4e32b21c57b0f8e177ab20c6790f8958fe694953110a158f66168cdf2c7718fcb1cd4f52a79404e809937f224558de12791e88267013409956358646116423c56338d5a1f12b18c459063611e2b17c00d002a025ab16c63f2a4158ae15b82b328ff0114a3f562989d21772b13c01d001e0332b12c493091a1692b0dc7c12c35588e022804306ed341eb108d071a2158863e687d11a79587e42b8ca0ac3b11646e9c32315411d4e3a98dd2ac3710f45818830ac330dec0248378ac2f007c00880caac2b32ec65186e71b35584e01d943cac23195c37383c91b35583e32285330c4e16b2b06d5f3007e0ddab05c2411f1158263898d32ac0f1a2c34187e8a58b17ec2bd84a125895816359872eac0723c44c1420d841a0df2b00c6df0fd157fe13995beabfb07f40fd82e8abf7221c3b655f9a6f22072afbc66110a157d68c7910305124002af9c3772b76084aaf8d37905254e8635b872e907b1f4c41e475b902e4e823aac7550eb61a52af7c57b0bf6191425085a4abdb1a0c3975543aa860baa6fbc8151bed53fea7f82ecabd71b6c9cb52e18c8a4b82af2c57b0b5a16a42fd8530abb724cc2df55c984320ed2380d5bb0e020dda7a3c7af1e8d56c6ab393792b6156ee1bb86bb06f556d6218829126f2208aad9c379083a080412f828c96070de435b8b02ab6302d4389828e8a13142420e55a98d6e4a8a09cc45311b204e2a94c45b2a515676058958984c20a2aac1c45b10b6575aab9c80d1016350aab4c86108f50b3e3a082ceaac71b943b9555d8896114c68855438dbe1f92a9ac45b10b611e2a97c24d22a13d9e7be8f67049a3e0230ac6150b4d54ae314861b0b4d54a642d8f16a82f1b3ca0b5527892612342d64521860a114c3a08520a6d34da40049350a92b525488595291f255256a4a8243049e43caa8ac6571b35544ea989158a9ef02bca7b54ff8eb64e5c17354f382be5572a6ec41106d20aca6eac81108763754159861d06de20c291cc44b2471530623a80d4a9433e648ac8235222952567b482371ef5524e1e483dd17e9524636d875ea91b2184050548790c203529cfc6d1273e1f92a3ecc830e8230b2a3dc2ff062e336aa38c25104aa08ec8ae487b8f9a471a38ec71d1c4a1a52135c26b10f5515643380a0a8a719844388c669a0f1f2c683544d8eba500436f8e1aa88f3e247cc823d1f9150e619f83b489bf137c1585427a83a358c1298d72a7e710ec9f9541d9abe39cc12b8e82a83701a40b45419a65a1bbca0bc6d110a1505610d83c922994b1e9638f88a817086c68653f384161ab41bc53ed9d6e3c4c1268e42a7bf1b7c038822a90971bbc99686d110954f4e033949301354f3e28086f4a0eb1ce483a53bb8dca1dc2961d2c329294ee639c959ca74f26846a253a588a655629cfc67d0ddd0d9e1b3841ca71709c47125377a2ce3e241259100a69701a40b753478dae172c3f2533f88b611ea4bbc20b12ed4cf6a988d2910954ce60359474a6470bb417386db25e301ac9cb52e98ca63632964c14f072d348603a8d20a3ef459c69491f6a58f3de411b8fc8a4ff0d0408f8376897712ec68752798fbe214293bc42508463062925c647106148e63e69582a447102469151db87c22fe23acc75925f942c63728808a0eb1f1c42850518a1a1d443824f2584363c9281ec3e1067e348a819d28109013d1e10083789e03191c21e8f009e8b200c3e394009d3301f474c4f43904a0df2792d14d1e4353348c64f1b88be3c5e3a58ec48e3f1c7c9824f158e460aca786c85301a93c063e088308977086c66e413b80ce01bc0d8413782c212ec2f040018276000409b4ef58c2e189c2994ef1902e) (q (ReplayFast.packedGroup 6 0x5554a218cdf06021b9c6ef55558432086c66f84592aa953ee6888339077e321c2158cbf04060c2c4078d4308725aaca718e172b2a337a8a2ce2b29f6313cb4f8657228a510cb238c2caae70fac0505145a9f64dac6788e411832080c185914508725576b559114a28b451460c54fb99e2390471594fb086e0284a2183bd2aba5adcab95599acda366aab9ccc90dce5ad2aaed55d2a2658f466e555d9a1e332432b96d32505544e18087412a2553ee6788e411c564daca7d84392d56538caae96e51946325c32b9646a9f753ec8a2963b197953ee6878ca30e1e080c1859598a8fb0c041858c9699e338ac9b58d4119063434b4f8657077e58ec69f843929c633c466d4e419c564dac179832706425574b74947d190e32fc66f8d110856080c13083bf0672086ca7d84392d561b9c12c88c71c8223caa7dd5731a861c3cacf547da6d638ac17983270642557440694fb189e3064616947d08525a9aa7dd36b1c560bcc19383212dd253ec6648c970cae0efc101963d2d7e3372a7dd36b1c560bcc19383212aba5ba432b94fb08725aacb7396eaaa2f23644739516a9f75574a7d96eb9946591e1df8cf0a9f71d04215880d2c8e0984a7d8d0eadd3350464183db1976336c686880d085609841df8339119938ae9b58e2b19ea33e461f96e92d7a5b72b74c45505e60c9c1908c9f1986591c67b843928625b72b23c741085e5612715c3d31c56591cb5ec3e3014159d630e96750009591eb5e84392c8d5b96101830b22295ad63a0830123825ad48db56bdadb638ac9b59647086e404cb34914584064512b34c1cd17cd45161859144ac8f38ac22b847ca28b59a4acc50a38c8e4c444164e2ba6d60c9c8a283e3286210e4b238e2b2d7a32fa715d36b064e0c848a283e3286210e4b238e2b20275b946424e2b9c56448c80994b1037a428a715c203192e38acb34c5551a69591eb598d3f0f66591a8fad4c723e94516b68936b06420c9c17996db228a30b460c865704c2080c21496e5190a10e4b34828d2cdf59bc46756e5901e30628a2d6db26d60c8419396e508725aac0e68be717da080c3a086e7228a5ad489e56e784061d043739145265a44f2b72d6db26d60c8419382f3039a2f9c5f68c07040609846d0536b82722dfc1e9936aadc71c4405b828ea6d704e45e196e326d6116423e944308725b945e256e382722f1c32b8bc316fe5b8c5c796e706362d8410196e5178a5afe21c96ab0f9a1b9c8a58d9b227a1ebcb5f93acadcf04e45bf8b8f178e195c22a8cf116e55b8e09c8bc32dc60c6cb728bc5087250c4b7056e596fe203c5b056e3866210dca1881392dc32d2c0e68b32a6d704e45e18bc716e61d0418086e7238246dc996d32d0d9e4daab6fcc3f2dbb07345f856db99065b660e68c04adaf10b4b6acd8d252e36d2b69d2971b195b4660496cf839a321ab16c7b32c595b1e94b8820ad5b0ce4b4e567987b2465a1cec41d073a0b9a72ec203223d0eb61d682d89c6f397471b540b8dca0e3a9dcc6bb0f894d7e17083b0a11f5a6484786949cbb053c72e43dba816336a166d67907b504e6936935f027203c422d843708f6510c23e83bd05e65b0c9ad932f0dce50c4aeb96ad2d8e0ce4225821b27720b3447683950f8e1f4442686612cfb073c63d42cd9196237412d80f905994ee69dc8138ac5f116cb3e534bac5e4d2a819d28d0c8e40ca00dc01b002a03bab66c7b32b45423e259801f01dd421e847909d046e421ab64d04f208a08dc82e547b8cc614f4983533f886e4cfa9afd26d28f604e4078843908b64d7c23e4c678cc2319ab62c45b0872212c35696bf8d5620aaa3dd47b24d955863d48348a8f74d6c09c845b2bae5b1cb6496c52ac10a2e468828aa6bf32841984139827220f60e78c868fa7113c3e9883d26be334a950c7072d0d04e6936813908725afc9ad94312542510caae944328f610e4a1896c32d5a1d043e69239133a267c47588dd1bc3086c1e48de119a551661138ded00ea06ba950c13908724d6ca1896bf2d5a5584b6692a108b2575cb5596c704061f34373913d229651648a152a188725584b6694312d5a5b0c182874125415b360e79668a5434a8491c5513a382086ca894139827249b293ad68f2acd49b60ed81cf18b90fe693a932a82730fe409c94432d7e5b34b6196ad0e820bfc93656cd87c64d6ab65d4e9100d585616588dd133e48e21fcc1392d7e10dc23d845728860fe2936c21b24d90fe6b6196ad07920fe2936c0d92aca49b416643f984360fe4a98916682735afc9ad8139077a0f8c1f296c92d96327c32b9614ad97203cb63413982725b260e78c84827304e4ab0c1cf183104e69ad96bf2d92558409c84592bae5b1a09cc0a105e610c4b6181392d5b073c6275561ad925afc38780a105e60d2c10196ad2ac20efc62756c9a6b6115caeb96c52d8f073c61f56c5901e5afa9bcd379051d5b0e0e78c2cac2b1eccb0a565f82ae597a09cc741101a1c3c130813912ce1dba715c3f91c5647ba45ac339077e195c22987d302ae334c45a81caad830efc2298cf0ad7f03c499756bd901e350ab5dc6e71b715ae61219158ad6f1b9cb369514ad6b519499686ad10555ace1018cbaad63531cacb937f1aaa5abea58960e975f2ebc23d56ada3de565c89156aba98e565c41556a98e825a9e13094faa5931c3c96456a5858e) (ReplayFast.packedGroup 6 0x1ebc1de88310e0e36cc3b98b3d05e6245a943c6392bf6154c5a6854f168a1b943e585eb2e124a1c3d7880112f249746a247258e4a1ef4418572f88aa55629b1c80d04c24d8c6c6572d88aa072ab8ad71509ae13448cc53f58452089c33c93f4ac27083c10880090cf24e5a448c78f11212fee2268bfaabff0444b094e278c6e389a075c0eb2bfd57f620b80050e0e101415b54af8cae52baabfc3012afd2956afe8a54aaa30af4aa855ad889e56b2ac3c4292b0d51c633f86f29edb3db4a38572b83a607644f149778d5a25dab94c431103d5c9e3328caaae4b559c60856b783be5adab53c2092d4d4ae609e92b8ae3f15843cd971eae4751cc1bb57218b2e0deab8fd6f32e3e0f94680571f9a025c2c92c8795028e51647bf571d8cbe1772a7bc61f29ed5c6e03b84c2ae33004c00480caae2f1b8434a4705a5a2176a13bc2770e095c568ce84cb23451c7634a82710e3933b6410925f089233b2b89d1f91f5f3e9c7d78fb8ae233e4c7c684c91f1d5ba6b7485acae1f19e426154b9a972189c30c85a8ae1b10f441853c3a7861532b80c1f92e01509e1218e48a83b509ca0e570b886a245ab84c6370c722d3ab83c00d06820504af956f38cca5bcab81c5f12e05513e2bf944eae0b15fc0b957038be62cb2afdc6390c6a2d1aa13d42704a209547534f7f9efe57ea8fcd1f92402132c909570183fa0acab7fd1f91f4e3ebe2648faea3f3134426b91f8adfb1c1c00256fb8be2309ab7cc6ad0d620de2b7bc64f12895bd63e890e6ade74d6c43b81d316415bc63e68c4caddf221440356ed83b22ce2a6ec43b29b951c6884914f046a3e427bfd4711efe08f41298f7c9eff51c47c082391f393db6b768f7f04623db2b76c247047643dab75c5a70b521f0c25652b98afe4ae2b74d2db06f95b9e256800f0d295b76b1180d2ad9b1584b6656d9867e117c1da544f8682513ab6bc6810d1e1cd2b69c6b724cd4ae61a092b8ad9b216c68056c5828e06c2b5fc6370c7218d463b45938016002407745898b261622b5bc1d314295ad60ef81d318b108b60ef81d904595aa620483ff06fd391601e8e4501390d1e22f87d9068d5a9e0a1804eacdf10942118427183959b60369667807e026a1b5cdc710a10d8e1b58362a8af204c19f94569ecf599cb37966d046e093c7b3566facce095c1208f66acdb3dac12190f4accf599cb36823304963d9ab36d15d046a3e72b33d11921f208fc7b7563dac7a599c11b824f1efd599e7b6824321ed58f68998fb9046a45cab0ac41108060dfaafdd5fb229a454412b8f7aabf757ec7c982411f1557ee121823f23193a8609e81431d4156d61a0813d024d56560378071287134060ee81df1a014e760598c10a0274ad49ce4c918af64d9c29a85dc96a72d4c6484d178c6e18d468b4e23a51a388c20e4c91a02632441848b6a96a70c4c5a955858dd62022aaad1ab2a4b400c1449108aa2719444a254fb8896334aa7bc6270a992d4e17e830716a54cf632685be8e7710c439d50338d221a1c3f4501385fe0bd45ac4cf1885622b4470887d038a53dc1ad4bfb8caa055c0e54be588922fea1edd66f2add0b466788ca10cc64c1c3a8875729f60b4467a884b193e0f6c61f484b88b62f921edcca1198611445468a910cc64c1c3ab87510e72116c426842f07b6339410d8e4111b6234492f894119ee10e4b3384812ade192405b8cf287b710bc2288301260e1ce4b6e83e31b02561467b42d199e2328422d8663260e1d443ab94fb17ca0f6c6788ca1109610e4a89884b08720f6c18082d0909733c46508663260e1d443ab83db109629e453a8c97101e428c66e484b99e2116c33193070ea21d5c23e82f3109a204c81982d185a233c4650866308b62134983873907a61f1c228884b1a1e32f425d833904c20b2ca868394909733c4650845b07b60b44425867d267a203c8098ca32c6642763d9821b230d212e99e884b0422404c65e84bb04061b9c87c5013901e549465142d199e2198c65093070ea21d5ca7d845b17ca0f4c1ed8cf10cc6116c42687d92aaa10e480986e707c60b446428cbd0406448ca54937f296240340de909caaab33c433193070ea21d5c1ed845b109a204ca189013206759d48195513992e203c66e5013a02659a40e6880f180d0f6e6418cf11942336c33193070ea21d5ca7d845108b621343e387392a2634341ed83bf0672334c47688dd1c8232ec5f2c43717c9390617a8e40aa2733c46508cdb0cc64c1c3a8875729f65b641f194311b0210dc69f87b30c7e32ec17a82610aaa34cc69a80b72b6953ee09c8bc316e60c045bf845b109a1f1c9838739169653ec5c783bf0672112c10d8cd311d223b492f88dd059609845b08437139a27248519283178953ee09c8bc3139a27245bf845b109a1f1c98987d90dce0f4ca7d84372a260f8c8518b7f178a0b463d982d0aa2704e45bf83d317762d2c4e689c9166617bcb6690a3178953ee09c8bc30dce2dcc1808b7f06622d84101880f178a10e4b5596c522154daeab28711228b57ec4cf4e2b889e0c2c214880d2d51377e32b96d699e34dac7158cf119ea33e4672969f1bbe451464f94432a26330a8a2d36b19e233d467c8e2b19ca5a7c6ef830b0f9a55f49cf91c69c8309841654ddf85e60c9c1908c9f19861d0410d82612c2933c6715936b1c8233c48a28d1129f6))) (q (ReplayFast.packedGroup 6 0x394473b82391d35015e26280df0b9a59b408b84c500ae037c2e68d7b007e01b404e966d091e1064316840f082a18a40fc891b0a7a043417680ad28c600947688e452572049c9c281a10aaa158496d8cca9da31064203820f042a1adc15b4ecda70e4fc40934d7bacda230420c84071d863f3496d80c7022e1d0e09582b68db308ec74140df8e86230402b8ec30c46123c0fc861b102e18b420d86bd0f4e3c3cb8b8e5b0266037c77786d90fde3c2a36cc36f047e3a9a06fc7431182015c76186bd098a25bcba886d901be3f3420c8407056e07e4311848f0c36205c316841b0f4e04cc20a85990b2e0dec31188111af63c4a3a1c05709b2123c40b862d0836188c30d881103f21d0c39c895b1f9a1af43d38ecd0fea1fb4bb893b91df23cb46bd8a569d9b188c24781f90c36205c316841b0d7a1e9c0998fcd080e204420a8efb0b32295c2cb837b1e6235ee338879b254d256e40a88131d7e2314bbe8ed0918b1fd43f68e9b27723b323a1c4af1dee14f424788170c5a106c311861b03f23b2c35e87a70b2e3c9c3f68f228b9b23043758d7289831fb46bf4057891e205c40a81f90b9a1a5426081f9102a205c24785cd0d2a1b6435f86230c3618b420d87a72e2e015c26984d70d3a121426288c51ab6360c6bd853f1a960b1c4ad81f32eda362c6bb86f90e86258c48f879f1afe09049dc8d6292b708f46af48c583f2123cb8b8419082a18a401f966d042623149c393f1024e0094aa080e2918b045c73f823d1cad1b169f881ad06f5173602b84d309ae1314111c6bb0d6e1a74242853f0b9a014403b807900da354c6ad8d6f1aee35fc6a586c50a7a35ec37c82c704465e046c1422383e61e7c1c88677118a088a2e6c6bb092a186c314895b0cf2130c29f86bb0d6e32646b78d7f0b9a4f1e3f68d829933123c20c862d080e07e4b36891b013a045c05682b7004a4ae410740579182131420c8407081e015c6b9966d278e1adc781853d021a044c08b85611e0e37146d38e8325a60adc1428765058632629e3c8c100ae35cc262806d007e59b424781f92e2e085472d88c383e60d2c04e8175090a1064316810d022637146d380ad00ba0094722811b006237a2460c1f90d624e8202bc4d5098a3bbcbc680570a7e228e6e282af838e381a02bd7811e1e4ee4785879f0d4a121403b92d50b9e50149e386bf0a7e396c7838dc503e6015c163978f0706088c46088c3123e228c37c8f03055e369c0799424af1f06940b6578d898a3a9c95492d50dc25e2a954cea7081e1054954978b847e396a954d3db25522662bc4c7831dd55e1e75987f91d455c5e40b8815091e5c5abc2c4770fd55e0e40a88130dbe1f8abc0c81510265df2bbfc4c928895df636e85cd0fc55dee3fc8ed8aef33b94bbbc7ed1dcd5dd63f68f2694af013420c840714ad4ee640a881127715dce40a88111dce1fb477293b986de4ee252bd17f14ae0adab39c7cb1e614e8640b8815091e59ca6c5c793274100ae24787a6805300a40158d8aaee31fb4ba985971d655dbe4088813111a5d4a9d0c81710224e8277bced91d7e3bdc36c9750aedb205c40887610ec635dc9d0c2a327415dae29e8d7aaed3134426b8ebaaecf3bbc2688d6e998f0e442de8cc6aecb3b542658d86aec75d8c6b78ed909963afabb1d7631ace133c75d5763898e13546b557619d46133474f4cc78582331a5cecd0124da2e740e88b4aa4af08b492b975f83ae073462e575d9d6e1fd479853b7ae9e4eda665c419081e0ba420a83b71da2394474d8e771d960e243b382c119954ede9db8ea2aeb75d6c26484cd1d7d5d6e76c84d31d755d663ff8ed8aeaf3a7c0328e4caeab13a41c757538fea1fcc7515751902e20540fc848d0d7a1a52ba7c7ff0fe63ad29dbc7f51df536de9db823d1b6d4ede992823d1cc64edc72a574d9dba3b0c2658d728d371a7434d8eccae1310e4b844ff385063fcab33c06b2ccd5d2e35c9264976b5d2c5e4871317695d2e388870f176d5d264cc853526cd5d1e21b832908f90dae22e836aa5bf141c96f449f8d52127aa3fc4ff2b814f661b7947ea40b01a401e93d89f7f3efc9028fb6a6ef4ddc11f82331ef148668d791a7098e467a902d1ff09aa48627dfd7471f7e132c9025747898e133c7d6411d823a00c29a1c23322b138461508e10a3af24c42e2495788b2569a489c6cd268500d628d80351226255a8e6d1d7098e4732ba2c6c712a512de99284b6ae8700e410357419336497ca4b573f8c8a14cab59d6b319e95cf628d828919395cee31386190b495ce632c951ea8835c64a205737ae6e3dc47cf82331f055cdeb9b824b047e43eab9bd11b046a457ab9acedf0a994abe32285a4893f4abc24f5733a3de450c1199180ae6310e4415570990c620b2932c6410bf24992a01cd2f0e5a205ca0155fb8872218c23e551b8dce0f24404528787ca4a3c050845b10cd354619f83e12a35245e18784668e4b340431c89a713565c24afd863308721c9448b8b5110ae577441687b70cc6354248bc639250e1f345a087c7122e5914b7952879a8a18e448b857b2e1257ec38f8b4d087218cc4ce88850a9e2d142f886e510025bcc3d785fd106214ac2d2471f8872218438f49178c722d243e58d450c725c249438b3b2bf6154c5a6854f168a1b943e585eb08721834319899d133e22144438801100e) (q (ReplayFast.packedGroup 6 0x3b0a6cacdcb277212bc000869b1b3a39446f28dd7288a242c736878f0f361e0c72f8e491cc600d412a8db71b2a356c08484ff272537966ce8dcb22820db40d594b109361adc486879b1ab609547244dcb902a204c36f83a70fc936760008d9d0f36090c11e8b5b1abd36769dc861b0c52126c2d64d7b918a331c00088151026223424d8d7b0d86372c3f187e50b6217441d38d9d1ca2375c6fa944500c64e426e5c8c5111a1b7c73688c50002331c446849b1af6367646293b9111a0194000940d12324ad48bf4d7b9d8637a434bd44512164c9434b86df268a396a34bc81510261f8c3f285b1074e244c72d449b998e000440a881322820db40d594b10d2e19e435b83eb0fc60e9c2d8890d1cfe3b0c6b98f031cb600bc489823b12323a0c95a82a10936146c6d3490d89fe00c404f48c5898212bc00088150c46204c3148ebf1df64ee477c88c51bca450433c87e326aa1f92462c4af102a18a44098623130a243472b44c1998e12bc6ce805709823bbc6bd85048983015c6ce8cc7277213fc46284c11ae523166e58d9d118a4ee4663958f1c8a450434b80012dc2381c809894eadc3450433c836d296206ac97c8e5b07de0ca436c558f9b3a4ee4a12c61b0c5216b2722c2550fda39143cd8e8c9b3b331c6ce97531ddd36766ce94251b95404e8098918a84b331ca4f879b2849527e0008b5b283950966638f129b3b23146e58cc70fea391434e80010f1e1e6c3c18eab1ce650747578035047a13fc6ce8e4d0226599a462ccc7118a3b0a9f8c4ff022e599a793c7ed111a3c9a6bdc47f1af50b7640b881305ba52429e3cd771b16357a9c3c03f09fe4e1a907c4ff1def06b46ba4e7f9b0e090c7364e458f8e36fc9dc975c9b9739fc77b8e451b9545fe7968ed52efe37ba8a0c049241d3c9e9dc8ef89def1fb4768c8a71df13b362a888669cff331c777888d1e2539169dc87c72ede5d726e5ccc71b95380e27f81a901391b16383862d0c36204440987651e263a0c338886d064e0a846d3853301fe1b12700c88d1e3d373e27f81a91ae9372e4468dbf9e261fb4796488d9022204c4464d7b8fda3be2663c05709fa18a430d85a5114f0dd4a9546c593b21c344e1405780020e3a018c419080e1b12000c4c500ae00c400088a725b65d8c66380bf2ec9332e40b88110f161cb2663c031098a229c96d805700025d8c5a9c0bf1dd5229e00084c5114e1bd49198028914f00040188057080e103cbb1811b114e2d4c23e80bf8ce202fa5a9c81110263bac52bc79510d1229e000803100ae5d8c45385692701229e0188001017e5d9244dc6cf2281046e316861b1b16384429940bf9022204c3ca8866805318b430d80291f9a1e2c29940298832101c3918799056d000608d803100ae1314ba68d731dba3f3409992db099e09ec1a585132ece45fc2cc8da71bd200a407f81bd031202fc00088a71135046e0188057080e204c48d81330236295c26884d91db2165c2fe8ee51aa21f9cbbb4a579236101c4098d6b099a35bc2cb85fd1afe35443f393c68237015c018811b14ae35ac2668d6f0ce2361a52bc4d109b23b643388eea92375da46b584c91acd228e408881310cd046e08d8743a6b65bccb7045cd8f1e11f208dc0570062131420c840702365d8c7e692db018e02f42b580df056d046e01884c50b9a1344264811b1acd173602b8031098a35ac26b8ebb02373f3496d891b0ad6037e19392568063015c2628419080e00fc01880df2ca6083c09982150d6e046c76e975b0b9a027c362c113022e0ada2e6c06b1caa06b41208e9e8237037c099803f2ca600c403584c50b9a3b44089809f0236295c761411b8992131c7418eef035a046a2e6c05701be04cc01f96530062019c034806b022e173426488a28b9b13147618e512eb64e4c1208e9a81bf00c4033806900d6015c2628419080e037c04f8113022e1b142e684c914ae1d0c7e64a579ca208f473b491b94ae3f322e6c0570062019c035806901be131404f81170032205c31688150c4607e448d85cd1c0d246e31188170c5a20540fc891b0b9a396a48dc6c5081e10641738817102a188c20a862903f2071c6e28dbb0d621a5436886cf077617946e78cc71b951b166e081c71c05037e01880670c46006402b88170c5a20540fc80df0d8a3b742e6c6b10b9a1a52362c03100ae01ac72a82411d3e06b436240df806201ac06f84cd0992246c1de8241080e105472b8e5103525c8248dc407082a1b140d681a92e423a6a362c0570c3618a4bb0847f293d037e018806700d2037c451803100ce015c262862d0c461ac4ac740df8062019c311806900ae18b406f88a30b9b1b3c2a6411b9cb608e475340df881e1064018806700d60b9c0448019102e20540fc86950d62082c741928f16a500c601f8057098a1064203809b0062123433f868704260854ae08117056e037cbad88991dde3b742638ec281bf131404e809b0d0e045c0868407102610549c381ad0d8a22449c18f1301be132474f82531cf5037e2468dbf038e3802018c4c5007e026c20c862d00620176ae0810d015900c601f84c5013a05d404d80570832101c20784150c5207e4012811b1d9a045cae0810d1da20d2c72281270342056cb0694ff056e516409580311cfe3a8c11c8e568063037c72a8da31b823aec6f181f300ba121401840df898e) (ReplayFast.packedGroup 6 0x46c3fb87ff1e1e35cc36f978a82373a9c6b1974f0dbe090c72640f39d6e1ffc7894035806a154408d4035806200d47e680f30237000401a803102660dbc75192db09ea13cc6b782571ddd03ce20c84070a5a14ac15b8eff00af2044409879b10cd0006018803500021af48a0861b0c5216a2000c0350062000427980572f0e3a9a02bc031000213cc01a80f3006a015a079c7fb02f63be202bc0571e1500060188133080e10541bd8147006a1af47e6841925b602f44b782b7000203cc08d93b700623f3405e8419080e1af44b782b71aea095c01897510dbe09046ad411b9022204c75b879b1d9900060188133080e10541bd81471f9a02f420c86bd12de0adc6ba80352ea21afc00088c10d9e1b4436a811b1ac63a7c7558ea31d5e3ad472684870df24ecc0f989191d661a7c3cf891e8237105420786d10daa0edc08d86230c52176c6ad8d831ad635bc1c485b519f9046e36a86d1047e395c3fb8e6881e73c2c75380578ffa3bba01bcef71b0d00d601884f100ad00c601b849b0e0e00d407980311dba13046b940318d6223046b5850125b2226c01886991dc503ce01a849b006e00040c78ebb1dba121435086b101e6529c9dc8de31dca5114485811b1dd6066e3ca86ee82371afc36786d10daa3b8c7738e550df21e7c0f9895281e700dc74f8b531db203cc36887f71dcd03ce01b8e9f093607e440a88170d621a54008949d0046007c25980371d76094411f8e7b1caa046c9de8987285637046d1831d0a3603cc4e1418f806a2304761818f0d2e3a9c11f8e5b0dc2088c460946305b6371402981f92e2e1aec7858ea7005e00040cd8d79122a224c9f24697831e230401a8f130837204440981938f36064a111ceef09ca4b54954418f806a2304741823b0736396a01ac035031e088a1bac0691b51088e01b822306ea35ac74f86972eb1088e111837589825daa111d3b9006e35ac77286972ef5063e01a803704463b8c20d93b906ea063a20dc0370d890dd6bc4888d1dd5088e01a8223277214f479183750486398a1bad3db074e5dd2111c0350a7a095c75740358dc600d434d8223283a00d411187870d36126c3d3841b256a1b041ba84e500ad0dd612b8e9b1d463acc48483751bb91b0624d80350f0e088c34d87a708364ad436087fb1d3635e475146c1806a088c3fd88c51d6d106e36087630df2258c1218257083639323d3cd630ff61fd43ff8d7f121a35ba111c7870d36088a20dd3c128c5088e1118d5f0736509a111d3b9091e205c316841b0c46186c0fc8891114e1fe43f587a72f02372c72b82430446256a453cd7f1e52090c6e58e6691234ee43718dbf0fe61e6c79347eb9df6231479847878d3600dc6b586c5048639546e597728d8b095c74f469b806e130473d81170d3213fc76c869b0ffe3a7a34dc03708fe1fe47724699807e1ce431686232e6913060009754806b126c38384c1006a00fc03684e92cda04340188c992e1e084a01ac03504aa359a01ac4c109361a6400080350d3609546a393d91afe1fb46c1823d19d2356a111cd6f09ca088a34dc2f30dc65072260c03704a608f412a8e9f1caa1b146b5449b806e126c7708d8b1cf6130476e869b1ad6094c11e8e9f1caa1b16a10847f2ef11a6e2608edd1b16095473d44c19b1639ec35b8ccb0f164f3c6b5823b1caa153c97d449b83f2123c460849b1d863c0c35b8d8b2e2e3a0c72d823b1ae600fc03684e92cda230c10a449b8936362c2608d8b118a3c7a260cef30ff2229c78c449d89d2045cb36449b8832103c16e8001093639241219755278d126e000823d04aa5d546ad439b8832103c16ed2d328c505ee3fc817a806f00dc2f388a7006e179c0c7c61b0c5216920bdc7ff1d6501260359299074a043408b94ff1bd900de24d8037009205ec3fd8ea282f7012401b849b02f6126c3388407081e204440988670fd61e6c23b417b8ff63ada024c4c1198e3c3c7778ec3006e126c0008815081e204c20a80490cf21f8c3f285b10ba2381c1da817b16b635ca0bdd49f02f63c1c3c382dc82f700bc03186a500021b1c1cd40498982331c787849b1dde3b0c01b88170c5a205430d81f902f60124109818f0dbe1a542598e03045635cca4f8d8b130e4c2c18f8f030a66369c78386c50a362bb20c7cea71cb608fc6b98dcf293d05ee3d79424806f126c2608cc70002103c40984150d363b0c7778ea71e163c3c1ba8de9006e224478186a1093a242c992817b1cb608fc4898d730b62353a0bdc6bb102a000440b81f90dbe5e0c0bd86950bfa17ec0c789f2918b1e6c446489190262244789469b9026231434e86990d363afc76388911da92316768849b118a0dd4361849b098200044868eb51d36377401b849d12164c946a98d612f0637f42d880630969354e36184af0002103c40984152eae393425a82430b62358c6a7c7e7270e0ed2486c00104ae09040bd8b5b1ab505ee1ba86bb0002205c40a81f90d2e360c6a78d610dbe5e0c6a986950bf617f40bd89f2918b3acc12b824104a635fc73393f11d19126e2608cc7118a4ee424d8f0b1e52372c7338243047a35fc9078e8c893723142608cc709363c3c34b8d831e6222343cd82551d251b660ee8b368d2f00045ad449b918a331c0008d7b1b96365472d86971bd245041b681ab2962126c35b890d0f361b646b946978d2e)))) (q (q (ReplayFast.packedGroup 6 0x13142fd94810fc6242c7989325129e383c6df816f074a140c73682351b0d2b4e40986870d222d6c5708b530bf21f8cb398ad296b7123c775848d0032004404e976496a727cc50e81e315b12bd6011801102952a2e4098a9b0d0e1a443f1967315152bb624884931e563cb431849f1a606199a4f1c9e313e2073450c49e383ae07444f14a59959e2b6c346867f0922124c56e872d0e1a000c78f863092df25bc07f8105200d25be7ca81031e7d258e07a80f91e7d256e7a780ff1fc1247e0e78a3a92330c6c9554915820a36e2460caf52ace29aa44cc0011c623c0c1248e869127073c51a47eb8fd62bb43898a628fd71c343878a588f0f155c08e4699849208c48b944f98d324682241c6590bb904761c7811b89f2120c3f584c50d0e19fc08d93d11232226208dc11d0236131c24684cd09f23b0c24789730f0e245227cc11d09f217c42fa89f889f3047408d84cd098e1fac26286870cfe123427c810d02261bcc83290190be2071c870819d145e06f485244f9823a17c4269c9cd039e28ba241c483023a23042ae8641098a123c32d86870cfe123433984d30dda25ca269c49109261a6c318881110d1046e44984d3091e123400884c500321fac4b9809b091a123c8fd8ebb0d0e19fc00c8011022e466408d912509f208f48b448a787ca5c2a08dc48d091e046a269c48f023a134c76e848d12e61fac26286870cfe006400888a723a2026c08b91a3048a08e489784f922e1243622c93369213004400c809a914f047426987eb098a006400888a7013523062f88abe914f123c086891e91334d5c37646e1865a0282241c11d12b613344608909091e1234370848312e63b0c3c388a7113224343cd896e921b2424246848f090625cc460811d12b6133476186e11219120e262848312111b8608e895b099a230448487eb098a1a1c33f848d022e258c370896f88ca46724b1c909023a1314343867f12c61b8444c496380221fac262810d023a256c26688c1091a24649df9065038e43824adc8c10fd6131424780190022123404d810d12b641848e493bf038e437a453c11d0fd6131400c8011013206840d388a692b7123c246811708ca4662486c463098a256a460c8c1023a134c263890908c61fac262848f091a24344b98edd022e1e6c4adc7870aee1244249886f10e2198c3248630921b1a1c33f93fa91831fac26280190022243404d48a7918217c4453490d9212047426384d3098a1a1c33f848f121a119437091a2921b1fac086811d09a6131c48484c5091e243448c891fa0d2123c00893bf038e438a486c4d3098e1314343867f091e1b848e84909823a1fac0088019098a026c48a8919121a242248cc4c50fd600642eb8687091a501a48ac48d122a131c266920c922b123c24691ff09a64882486c7eb091e123408b846524312426247848d239923062f6811c914f123c24684b315f122662468899098e13348e54899891e12348e884d32391120e343867f0dc10db62de8fe682f75cac9f1411d898a1a1c33f86f3113205ec000801100321a1c33f848f091a25cc27c811d240208f48b5411d8fd6004400c84c501361234453810d2b8205ec000867f0d0e123c4b984f91132027410a834b02ea120c2649173204241b40f98065047247640d0836d21ca047485348a7802205ec00080190cfe1a1c246848f12e613e444c9213047a45ba44cc011003213143f5809b091e123444c88c1022e468244cc0110cfe00643f584c501361a1c2b086f082f71314343867f091e22640bd86f3242505ee2478899225a004400c87eb098a026c08b817a9133004400c84c50fd6026c24688a71132230608b91a90992466a44cc8a71212131433f86870de2004400c87eb01361234ae08117113215b415a9003233623048d54909898a19fc34388a7002200643f5809b2b82045c44c9554914f1314343867f0de6229a47fc4372a91229e3f580110032131404d848d021a02744539133048a47640d094c291870a0481148c18a362962453c4c90492449a449c4c50d0e51c23f5c48d091e1fac41084c50d0e19fc376848d091e1fac41087951f7d20868fc84cf09b213548fd47eb8fd6229c3ca88211125229e246848f1f7d2086247848d1042226e26384cd1f51127e01c849e9127123c2468fae91231a34343867f0d222bfc574870d16111fae33f8687098a1fac246848f2dfe1bb47dc47eb8cfe1a1c262848f1122131c3f54891891a123c26286870cfe3e947d384cd0dda3ea2410cfa50ff7134c7d847eb89a61bb47d847a793a6276438789ae8f3f15d437647158df21c523c3c491092619ac33786308e6f1a1c33f86ec8dc31e5437846cf8c7e23fca4b46c586424962360c2f30ee51afe32296248d7b10d423e469f829616aa34dc8130cba4a0234cd1ad0b7a433234bc1d903a62f7a30ac50105bd0e861d0941e8a5719e43418730898301ac2eb44b38af61854a8f405580aa1cda24dc10501fa3d2a1b7d7152e21088e218870f0c6e20820c7d4370b4d05ee12491a0823709248cc40f3814211dc21c886680af1becb40872c806b1b9c3758d2680630c04a8840298c865c22000c03102661af47e68419080e00041b7803502f6046c96d80bd12de0adc02b80f300521bd208dc031000200d4099836f023505ee018813300020dbc01a855125b6046e27984f52ea2) (q (ReplayFast.packedGroup 6 0xf7c23d46bf8c7218d451141a39c5e2afc0d18a2e8c971b9c91f44d38c8a051c2d6434d9022191c9404217887e1c8441541a3842e192c1a6896114f2068c35f84d2939b215c16844d38d2219fc343868d15fe134c37783010dce425235fc6910cfe1a1c3468aff14f2008c00c80110296069c10a822b0dde0c04a4a4217842e10dc325834d034619fc2478023002212344e6814b034e06ac08d89f9042a2b6435f85730a0a1e2c9ac49cd842e192c4b081a31522134c343867f0032004410a822b139a27e484c9093046242324fcc67f0d2259ac3e242178c960d344b081a3042d273624684930f5e1ecc4488b08842f19fc008821714be29e454884d30d0e008c00c822b04060bd487990850436052c1f18aa68c970d344b08a7903462a4426986870cfe008c00c801108de11d44fc832d0652085411589cd2c2e297c10180b11fc63fb40a5821b0c9527e61a6847513f10d364b08a7903462a4434686870cfe1a445698b09069a2bfc5708857161e1d7c3a086ef07a61b9c8f14ae1869a27e60d182d08c9750c4553434d869a0bcc5698b0912c229e40d18a910856134c19683290e3e273452f8ae92b3a02c431e957a869b2b4c584948d01421a4433f86870d1a2bfc1a68ad3161210e44b08a7903462a4426980230022215c587875f0e82192c18289cd16b62ba431e8ae113f2052c1ea90a095c3258453c8453101a068c54884d328f22a9cab28339078633c44cd464b8e822a441e99190869b2b4c584881112c229e40d18a9108561a34343867f00221244348849314be085c5708aff05f6028442b8b0f0ebe114c3a091911d12443c1a6864726c6192c3184ae195a652345844ad383462a4434686870cfe1a440e789cd15a60c9c1968a5f101e2bfa569c17b03462a4431f893d131e238c4c4925d0f662b4c52f843728f211dc553845b2a7a2c3a569c1a31522134cae1496183462a4421584d30d1a1a1c33f80110d2225845878ad310ae216c3e28b0915fe1ecc941863f132622240e281cf139a0c84570930114be085c397870f23720a0489f4ae195a625845878857161205ec0d18a9109a60ef41f1962d06722a9a569c961161e11640d18a9115a6510c050847d14be100c21c8b0902f6116434686870cfe1a441f18e1b101e1d3457f4ad386420c8c09c89cc92c325840d18a9109a62b4c58487b32506263c47194432b86297a569c96108b2068c6e982d092c32b4c33f8011034608544198a910856134c5708b0910ce18fc3d992830646263c4c988e31112570c0e28a5f015e2582570ca9107a619fc00882150d1a1a1c34888110872218457f86ef0dce2b8498091190406297a570c6e71522134c011801108ea0f8c952814b14be42246f3909504da08c41d0909095a719fc00881a3042a20cc54884d30d1a1a1c00c8691154e4e5c19c83bf0fca1f34b168b0910c22bfc37786e722f644ec11891e708ea46d2545c26105f636820d1cae11a9e2a2c0d18435069600440bd8ad307ca32649438af508da331a6a7c14702f5331e343867f00320044ade847704560cb419386ef04263d9a0d1c4d30d0e19fc00c8011198e353c56c86f3013a026c08d83e52ae2051c0d18a7904562a2c8488af51932219c10d96d9154d353e570809502f5331e57086eb15b21a4433f86870d1a1b9c2b98afe89a7134c0bd494f886a253a269c4d319552a2e24684930f82224632385ac89a7331c54588911932134a67ec3c90436459264cc32d19fa028442d8c989a8f1f2c693d2951a893266584867f00221a4464c94791e3a10dc54887c5042a297c3d983d31cb93266587868700321a4455387e5272e1f341e48c9922ca55c410d8a7899fb2c24343867f0032004434881ad07ca0f8c54887c5154e4e5c10a87b31996080c52f84372a922c3c3f287cd2386091c7e84ccba22243f411d8f74998f224454581290d0e19fc00c80110d2210e4430961d286229e455392cf09a60cb457a93e90142085458787e5035a086c3e6915721fe091c7c34c99961219fc3488a910f8a1ecc1e191f2912322442694af98786366a448c6910cfe1a1c3468aff0032224458484390aaa2be464c943129c61cc455392cf0dde29e419393289933224458484392d0e2be64488b09145e215c58786910cfe1a1c3468aff1516123c24686090bfa2b643768af90fc61b943e5920b243e06f4265902b02263f1a5adc491091a1cac06392ac912304a440c889116a71a3433f84910d22123424986450b5a1f149438327022a58142994891903228bc348867f0d0e1a3457f8a8b091e123439688910c121bb456c86e52436481c0de84cb29912bd621a83e52bae028420483272be52a2e6558a8b145e04a433f8691091a2b4c1a58af495a7046c56c8a9107ca2b4a57ac7c50b552a2e0948a8a95a72b4c570c1cf13992b4e04a81b69517123424986470b4d253e19f83df06f51e7e19f83df0d4b115c1da41a98d4a4a04b1281a9091a3b4c2478ee90d0e19fc00c801102f618141c784cb09923614788879f013106a63529281091a124c2d6848d1da6123c77481a91b0a1824ae246a5882a101c00096250d4a253ca9380011c86123c775848d035206acbb28eb706aa0e3c3018a8a929f0dfc0d583788d4b58942468ed50002390c352848f1dd6101c40984150d0e008c00c8691092616b457a837915a6) (ReplayFast.packedGroup 6 0x2922308c56109225af405083e50c221a1c33f86ef0022084c348843908fa116c3f287ed0f9a29ac58c96e515351846008867f04262aac52696e5150512463c381a30ab61844248864f2a96268449689d90aaa1afa248c49110ae1e1c4d781a28d1b03a41754611892210e4a3c87870346074c50944918ab604742b087870346179c2488a5315ba194456d85cd8c6e542c11144918cfe1a1c2b086f10d1a1cbc3c381a3146a1ba430891b10616074c502448f8f0e05ea246c459064611da0d4c7111b65046e3c38ad2817f02fc08d8a271022204c3c381a90d1a19fc397869b091906a62ac8553017e046c4088add14a606a4346867f0e6a2b3c3898a58835306a440887870d1a19fc53e872f091e153c34d448f9022204c246c8671e3d06a605f811b0002294c39b87950f321e2c7218f1f05063a5a05fc6230c361a1c24684fd017e29f487781a8891b101c20788110d1a19fc50e848d0b9a1cba246ca1d118227cc30d848f00320044248848d0a66042444c8715098a1f5238ac51300020d3424687151d9639dc7108ec30ec60a0c531856514a51c561a68a790d4200047838e2d1d061d946c482830e2929e6000801914f23864127947f1abd29e6000824904aa51fc6ab4a1d918227cc30d8811092212340878a1d0d1a19fc3c9872e943b585c29948c18f0e287434688110cfe1cd44f98a7d14f22b4c408848f091a04342b988c1159e294c3898adc94fb101c20787950f3211f253cca590f2a3c7a52cc8990f363c7a50ec68d102219fc39a869b1c0127ce311834d1c751f5604d88c08f0f1e1c33887d49213106448447d58f0e19b43ea49bf88d211bc1908a788fab1f54447870710221e1c334800525011f562ae8a670f0e1a1c00c80110cd206a430290ef14b202643ea8a1d13e607844df47d5891e12343ea4a598d0e1e1c33481a90c0a43bc533848f00320044246856b14b202743eac8c125021f547884a7394ce068a0d4c1a915d91e9e123823104923e021a6c34d0f4e15740d14a678c0e1e1a4fcd0f5220608ec7b549bda29a08dc8c647a7954e1e9c35f834d137a193c39c9565134224b42b989d98cce0e3c2f3811a93a70f8c98049c387ca1b824dec34d13f226be0e98a40923f4454422d13d047a44023f6d1c7249209248a547eb8d0e00649cb9247230e08dc8a444c99f5a13247db47a7869a15b4553473bad8e5592249c85725750d361a68abf108a124c3d387eb1956204c32e87ed0cda004400f873b019615ac06947ed8c86274c20292b68fd7124c55f867119551e9e422868d0cfe1cc42498551195513262648fc88e771a3433f872f0922123494085330d36000a308c1d3140a1c3c51d4493869a116c4228813157e1a3433f8491091a26f4249883f10ba215c39786110e764a0420280030d3614cc08a847702f606ac5a9473b8346179c322873b140a288ca898a3a8e77074c0d14611908a1a3433f872f03462afc2f387392c2e29f434d8007123e18444d781e71409184635f87a7044610c44c8899324c6221c49683110ed6199c4d589c30fda184405b873a8f4f276451d469b8fd62c4c533871115e5124e4de834d10262afc34d967509251a6e4de8845069a2afc34686870cfe123c00c8011091a1cbc539961714fa2a9c0d186410c0e181452c869b01321bb46cf8003279a03fc3d34a7d89221234b9f4a73908a19fc1a6845b137a213455f868714e619040bd86090dda1d7433f80230032004400f817b0bfa40cc109942b2d7a0f8c08b8f6694e721144de834d10264a04202845b109a19fc00c801108fa4eb49858213022e26ca4dec6630699224e589957d14cd211658f89bd108a0c9c6554845937a156c58f8893137a0d340d186870cfe1bb464c8813157e1a3424780230d221234b93838f02f610dc22d962f08ee29f49479479108a06b40d2834925020dbc20e826d0c8a150c39683010dd229ccae74c998d0e19fc2478019091a03dc089855b0dda22441c74b1f8abe26f61a68abf15a63a1442e866308b6213421b867f0d224eb44de860128624e3a4dec48f0032004424680970aae19b41c7869b11231f5444841e983ce07a44de4b0f86024a12584c43729e1274e321869a9127274c2af889293a728d40d148939126274a48fc1a303ba274a48dc3110edd242600082b2869b1a1c346875f157e19fc2a0834d123619c42ab866d0aa224244089281080a4adc67794431d09242633686710d0e19fc247848d14b2247c94089090dda230248fc68d0cfe1cb40018e8528861fac48f87a6912337ec9e6449389221234249858b0b12224248dc1a3069a2a9a460c91b2e990d362af81a32e4e1a34343875f0abe0064008845906420d3430e8405082e001407b95bd15d21c1caef8dd52c5620c21a6c6870d1a1d7c39c8abf0a8215542af834d03461afc2f38ae9086e2304328866695d3219ca7148c1928e252492e925f2aca230458f4ae180021064203831b05652b6621c885708f1243618d890c95a72a9c0d14abf8f0e068c08e855b154f074c0ee89aa94fb204c011869108b6215c21c94e32bae50c41a48a7894e729cc3868a7c9523109c6da4a798d1a007c23e841d064e09e251ac1d3146927660f389d894bf5b3478b485390a63c6a517c853087e1c84b4349f98ac2123c00c8491003e198c3a5854d01de2586b668ca09057))) (q (ReplayFast.packedGroup 6 0x64c024841a89834a5c6a2441b8002130420d8e1c8983000412682411c25106e12682371c99064e0c98037286a064c01b8049081e101c23b88111026295a1cdc6ab055d0b7600087851c3236641448e86855f1e2439741938092064c0008e2d1d4e09147414193800238b40248ea70326092c6b941939aea00dc0248001080e10543cd8117032601b444682dd055e0ddc0a1809a85bb01b408b80011c5a3a9c1a9953f1bd10abe08b861b0c52578c0ce82ae83271e6c4468117000238b475384070c3610543148193033a0ddc6f48353055f169c6f480011c5a10642038041025626bc781852d1b4e0ae40de82891819064e7778edd000238b475384070c46103c20a86291c0e17740d9838f0b6e00f4263943d1d860ed472d85a3070e0de4785835519c5012601b881110261694024839b03263b7416e8d73055e019c086841b035a3bbc1c784c7026a3b0a20dc10d013d0abe74182dd1ae600047168419080e371420d81131b4e0ac414082af0abe017220dcdc505ba35cc20d82af83420aba20dc2dd013e35ca1cdc0371022204c0c980490b4a00047168e830736205a16ec81110260b740c98e8285bb00041238e2c80bb07a4b348c1880930b7445582dd006e012400082491171012602489f31226004420a84c10c520bcc4f9812700d601246e581fb083218b4311840f1022204c086805d004a023c20d94630bca0e3cbad86710c15106e17687830abe219a16ec037083626f472482dd1abe278c4f9c1a127524efa4f1c04913c6244e04f81ad12260e3a4f1cdf9021a071c6dd40498022130403581fb083218b420784150c52010409a804900ba51ba16ec419081e0e3c26882dd1cf5136626c838e937b08dc4de441b883600da489c9132eb526f600088111026064c70c48178492205a4d7c61b0c5250da489c6230c5250842ef8998917309546ab4785800222e43c28e3091730a0c1408daa915708f400082491c25205e1188e5a8f0b0a146c846cb8002392470c82351abd169601b82a58f2a1bd201bc037137a0a94a954037806e3c4c0008e430b4a361c12386ca8b4b00dc78982a5137a0004721861b0c5226bc74b82311cda1b54a1d42a5806e3c4c0008e430b4a0a9436a8e6d04621b2eaec8e968b4b00442d28eeb006e3c4c3c286af28923cc436589bd1bde00047218817102a188c3148eff0bb616d445c891315a2247434a88ab0daa39b411a80651b0e01049df8e0f07224fba45cceff006e3c4c2d28eeb0002390c26789e31b0e39b411886151d2d12de25b88b89227244c25a8e6d00c64e647074037806e3bfc4f98a04941313441c749af9dee1e1201bc7850002390c124824f006e3a5a2d2c7850002390c31186290b4a28247898249046e093c74b8e6d1b0e2664a0285df035a26ba504c9bd0c3618a436993830b5a186c31482a50b5128163f98f308b4b27cc78997810dba186c31493af270616924f9c7850002390c4f98d87284208dc73649f38002093c72147859d6e000472187850496361a3c2ceb70002390c3c282451d2d278e00881fb102e205426684c71e263b5436a86af0d291e1608b8eb70002390c20c862d080e186c20a89bd27da08cc6f783771cda0d4caff806b0f0a36c409a8f1f057214ccb9e8ed493b300f4034819d013126fe33c87e2937b000472189bd1d6e092c11982451b0e39b474b803d022e50f24dec0011c8626f474b89bf1b0e093c16f8f12937f069c6ba49bd8002390c12382311b0e130473649af8002390caec8d751e26093c6c349ab8af617e42d24965acea1072460c0fb05651e66008845d04da0cfc93d8e9d037657f4b1180252b2a59623c6c45b2bed1e1e208840306ed07be0f7931903a23062147c203051d1a1e83c8f5502ee3d7233fc0110d6e128a07dc01101f603da247c00d12c90e7e0db839f03610f36b5a878d18e507c660c8711190507be0e981df182107a60e981d91799068e1f0924c807307c435480392ab502fe21083cc8023123c008867f017e068c0f481ef135502fe53380be891f123c33fc67f0abe068a33fc0112e4d123e00880bf143207a4539434d90de25420bdc26d063a0bb208ec9f11b19046e32e8848817f00444f1401988be213a008c34d017e046c193843708b611dc3c381a302f61e64343867f0022123c00c928f141228d410a86ef0602525404a81ad02390d360bd878703461944460417b817e1e1c1a687eb003205ea460c8c102361e643c381a3135e074c51a8a411b1a26842ad892d13b126be3c38a090345230608d80bf0f0e068c31b86390c6a288c5ad8a3a91330c1422995108e2b115c38a402387be4b9a00fc64f1b19006605f834d0d0e006422c831b04da274c70d401980460064008801f2855224e22d8ad88fdb416cb5291c08fd7116418d929c8fab455c16391be8f33158408d4763833e16aa39bc9f12a951cd642b9306817f02fc247471587be1b2235fd2c7046a093c8be469b84ae09347bc4691a61e1a44122824904624572348c9bd046654ba05fc0bf023518465d780a08923114c9b14213927a17aca8540bf892202fc23a846d08e6045c66340bf8032008c008801f09220c84a15832d022e19fc10980bf0d0e1bbc01186911ece26cc1f183e5069226fa248c4912d7a02841f285610d0e19fc377801104261a4430888930f8a1fac3d98a952afa) (q (ReplayFast.packedGroup 6 0x2b4c20e80f715e61f1408382e7148a29e47458e65057e37320a5c00f0042069c0a54ad388e21a040fd869303f21f1453c91c5230e08c48a44a8783f607e434880a10f2a07e40fd869114e71a2434086ee94cb2994588871115dd2996389870f15d527a64f48289050a44424f4cff70506402234fc12f13d2299421a869f03f607e453c94a1050629ae7bc823b2201299623e89e983fa07fc4f4841d03f207ec01349e988e21a2434081fb03f206660cd8690825f00149468199025e11c44b7c68f0d0207ec0fc8691055e5cda097c43503f607e4050812f07c629cc523896f294207ec0fe823106161e9c12382f515263e0c5358a6c92df2a0434481fb03fa1a4c0fc896f06160bd45498a6d05d21d344f48a990fca2992539c0a107c61a7c53c82030d1207ec0fe869303f21ecc556896f06160bd456e8a7b05d21d344f487e5163629963e68f7693d307ec0fc823b04aa43e43ba90fa92df07ec0fc94a08d3f1a0434987c503f607e41a9cccb15a6455411a8f96825f10d434086930f8a04bc5058a0316260d4a097c69f0d021a2409786f30ade1bba097c1fb03f204bc1aac7a7292904be21a86810d261f14010800f029607ec0fc8b19199627ec09783548d3f1a4c34084350f8a294421a869f06aa25bc1a9c1fb03f20d4a4b7c9fb03c62c4a34fc1fb03f22a3456d83538406332a0ccc005251a25bc21a86890d02003c0108693033211c41a989e90f8a1bcc9d18503012a1a7a528ca65140527a6002928d086a25bc0cc847106a627a45438a5094cb296c0f189e494a3299434081fb001e008434987c50f66294404a814b14e6424c84c823d2155294652886eb248d2c7ea3090f6963307ec0fc9085210608f48444a878406247e0fd81f9123d27a621a847106aa02540d68a870dd6157c54685f1245d0d5621a835486a726b44da86810d2607e43e2820315b245220ccc199136a0f4c1a94281a236463c140900e833306641a94355941607344f4435381421a3c34081fb03f21a44157911b22be08c48c7419983f607e434880a10d1e1a243408693055e58cc0cc80950de506663448681001e00840fc814b06a60d540cc8a0b13d2140c0f186ed26ae2a321a9c1f9031627a41a98357227d06660fc90a906aa06644f44b059f1608d48a64355a13e42bc1aa908a92df003c00e80f1019607ec0fc8b05163225bc803910d22a603d482b8b1f046e46c258fc00f0a023b7a58cc68f0d022c7a582c005251a10d4582800f003a03c4065868f0d022c6458fc72f0aa65b5a58cc0fd02063f842a181fb02063ffc0fe82e9205e0b0453a81e7140d2c16007801d01e2032c34086930f8a2c1458f8b19020640c42ae8adc963f1a3c340855d0e5d2c6658286810d261f14007801d01e2032c80391b915ba29e405a80b10ad2287a582c6810d261f14007801d01e2032c34787610e5e2c1480391b914f202c45058b138f6628da582c68f0d021d8439786930f8a040c1888a7920612bce0078017003a032c07b4aed83fa07fc21b97012dfa107256eca930f662c4256dca8d0f662c1256cc9d50f6626d244ed6b7113a28aa569c24704623e12568c18b1ea52b3e567818d032e06647aa4acf959e3e6c0c58f56959f06540c4909a94c32984567817f031241ea567ca611eae05dc7af4a61831a065c0c18f5289bf10dc00781fd03f2007419484df2e010c660788a94861b0c3418c8a60957f14ec9e14aab839e2a9e51b870f1405258e0e78a3092b7258c4ad4a9b8d121a040fd81f90d22440c8a686f1046a02547c546a583f607fc3524951801e007406589512c4d29f63448681001e005c04d86f114f92a5654a81d103b6269a54aca15039e26e2541c5db0bba1f1c0a6953894fb07ec0fc8f6694f3291c3d98a6493f727a43d989fa94e7291c4f2812f14051e463c88f1694d71dd41744a678fb60e2a531c7c125e9296605a80b3183d295e5e387cd171d29565da8b5d16c61c345b244a385da128c1734909a7b61faa417c89b1f491dde000841912120ac43bb882e94a7004c00480cc949b055c1e187d1089a49ca524c14724c9290617b932a94771d74986441b8836213251ac7db0fae103a513c4b92e3919fe136817b063a0b9c945867f0561288e32e885d08b6213250ec75d1bfd28662bd92b28717198442442ad8eae1d44207429d853a0ab420e438787160e1c8ab4389a1a20e2485f408d812602340124011814a010c008441b8dae4adc37d841a94271964a1447e98fd2515c3f14011802248f21b5c01106d5281600896e68e3b004438e49f380223a824f1c0111c4526f600890a2935f0044b4a498580225a4a489c0112d2d1d5600887548ea700443a9474580221d12462c0111c2922e60088e6a911b00446e3482f80222952251c01109451e1600892ca852b004414a4695802255022d2c011269d14b6008931089030044417441b80221202207c0110d290096008802480ab121cba2402f805e132c02a419390ce04e2024c10d1dbd00de01b8193118a00dc0c986710092101c2079784877351d41dc82268327064c0248001083638a41268ea28837106c0c980490a5a205431188130c5226149db452d83260124000852d0ffe3872296c41b032601242d2852d0ffe093c6b145a5832601242d282491ce516963ff81928a5b26649ed8d75022e058c9f5943c8837) (ReplayFast.packedGroup 6 0x3c00e8551019911065038a310e8228f21fec55f11390e6e0d081ad0bbd0e268a29564870f0f645f240ef88c203ba0f1d7010702078a186c43703f61fac18d84592e022bb4a3281e284d70f94160421f8436087c13542cf816e52aa160c1ff03f239f20b4c1d102d10abe0eb89de8333197466a416982d2077c515416988c6157c54a40ef8e9a0ba2069c0d3061a26b418789ce81a726e45608311149d027607780d3013a116422b845b07fe1a2400b80210d2607fc0fc87e5033229a453f82f5055e05a41f28e7c855f07ec16083e5059e27fa0ccc693013a116c22b86890fca03bc0698459002e00840cc83e502d20abc0fd81f90f9a0e1c4f3814f217a08c4862438783f60bd410d89e5029e4312157c7cd055d0b3e10d814f217d0abe0fd915721a2086c0a789e683331a4c04e845b08ae1a243f280ef03320aba160c2c1059e0e2486442cf87220e1c8a642c1a32a0e1c86842af8f9a0f248ca4199813a1a4c22d84570d121f9407781fb03f21f341e4916504624482077c0d3013a115c0778a4a825f07ec0fc91152686465a077c45708b229bc17a845b155e0ffc34481fb002e1a4c0ff81f90fca0664097837906fe03bc23583e52942471c2eb87ef0f960abc8d785ff153d066622b869308b61a243f2868103f607e48799113222a11ac34891030de608fc3fb8f690a064422097c4570d26116c34487e508b229bc17a8aaf03f6005c01081f9025e08dc11981992942465c8e391b707ca1f2c9c18169153e13bc28185e083331a2434081fb03f211ac0cc412f8d26116c22b86890fca1a040fd81f922b2455c2358691229a1bcc12587f71ef6140c8a740ef87fe07fc0fc837908d64712069c09d08b2115c340869303f204bc06988190f8a03bc5258a8114de0bd4101911081df027422c845b05822a640778a6885831a0434980d310321f1404e845b08ae1a243f2812f08b207e41608a4314da080c3e6914685831a0434988190f8a07ec10d87cd2309034e04e845908ae116c0698a9914d22abc077ca7f03f607e417a821b040643ca069c0d3013a115c07789b7039e283a077c09d01a60b04406844101de26d44d687cd07860ce4b4e88e919a503be349809d08b6115c34487e501a60b0422c8017003a03bc06c82ff0f9a4162160c09d08b2005c00e80ef148629b44d8845708b229bc22d86890d2607e43f287cd0406412c07e911281a7195c097809d08b2115c22080d3148629b453784290672080c1df835d11be4974a6c8a6e81a7034c2af82c10d3e2a32160c657101a027422b844105820b3cb2381f914960b7610182f522290b3e04e8457088211acb238a4b155a21841e982f515350b0615796ad14a1034e04e84571336034c540954b24722a342ae8a9281a7027422b855f1336195c06981d32a96283a069ca5b01a62a8a157caa303b227aa13ec7390fda0b0c1609052825f1ebc04e845908ae116c22082af005204bc5348a471496290c52d864f2c8d04be3d782af013a0ffc92582af0d26027422d84570d121f9438387af07fe55b422d845708b21ebc014812f08821a3c34481fb10c211ac423827d15322abc58a8a7f08520ce41e182fb0ca209848ca914d232239c41fe82c7072222dc0e5427d901a193c13e8aa9150229bc17d8d8d085209841a8899a84fb193c0fc87cd2a96267c46e827d03f629b4549826105f61f54167427d8f9a10a41e195ad232a09f4890412f96162a8c53a812f15190abe04e845908ae116c53c82af05ba1c1c22d8457102e1ecc54c865729b6266c92f949714150b76349845b08ae1a243f2845905ba2b74365870f07351b2e58d8a97155a38ac53d42dd88b6115c22c82dd055e15a43658ada902f1ecc54046cb8f661a7e0e98a0a81a710a406942dd8d261a243f282af05ba1c4c1cdc0070f662a643e68a8085bb1ecc54442af96362a5c5568a7b025f10a432b80d384c256b204ec00f003a04bc4098811080e0abc04e847d10ce00dc1cd82dd0aca034a1cdc12f1022101c23e868f0736078a04ec12f080e11f4157809d0d0204bc408868f10ca00dc397869f0aa2299234fc6810d2620443e28f191d0e2b74188857115b10abe0fc809d0d021a4c09788110f8a29e471c8e8d03f608c4733409d825e101c23b869f07ca0f7c09782af102627fc5578a690d121a0437781fb03fa005c010809d05ea29fc174877d02d2053c70742af8d26204c34487e50d021bbc0fd81f9013a0abc73682311c850abe408868f0d0207ec0fe81f90efa0abc17486cb1c6a384c71e82c10f9a29ba365c1fb046239a472f87cd0506292a04ec6890d021bbc0fd809d0d951a7e09781e383f607e40a58e831c3208dc724414b83f607e445588171c5904be09781fd03fe10e420e8af303f607e40138017022603da097c6810d2604bc34f8a8710ea291421a8a050f8a003c0fc801d029627a408980ca8297052c007801713f628dc389870f15ba2a9c04c856d0abe2b940f18a1e954f13d427f85aa813b003c00b809d0ae6025a51bc1cd146d281634f8a87148a10d40a5868f0d121a0434981ad0f8a16ac55384f514092a9e52284350d021a4c3e2869f10ea04bc00b81f9026a044c2b6856b13d22b7456d81d3154d291634f81fd002e07fc20e80f702262bca43aca87148a0f9443a4a45950e1a7c34081fb001e07f400b869303fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3640ee8e1f088221746e889fa88831a3c344875f01b2073c352928d08823722352c557006d11a60e78a0683db1a4c340868f0d121164847845b08ae11b404b88ab03f62abc53f80d90436414a04bc797012e205c4dc846908de11d40fd800f002e07e40f6928d0c3a189464789a71b0a074c04d937d139107b6344868103f639b44ff82370dde3c4a04bc8470f2e273c43a86890d0207ec34981f903da11cc2368097136a1a9418d89b1135a276c4fd86ef0f8a2b647478f08935b1a3c34481fb03f220cc3af8741135a4a347568e61046638ca4d6ca0f1d5e08cc73146a5939e275434786810e5e26b438782030006287c946409788da11cc4e7887513aa1a3c34081fb001e07f400b801d012e1cbc4d6870f0006278c50f8eab0466397a04bc46d08e6273c3478689001e07f400b801d063626c404b89db0ebe1d043528ead1d5e278a04bc1fb001e005c0fc89fb04d6025c3bc46a5936207fc0fc8377139e1a3c34488330e821d7c4fc821b046608fc4db8f7306ea1a924fcc1fb001e07f400b801d1cc2398c4f141ed8f2e273c0fd89f9086a11ec0f6845708b611644db89db13621d0410d918293f326d43cb89cf0d121a0437786e707a647a23cbc875108e0ca44d689f90f2e26d410189b50d021a4c0fc87c515b20f4c88f479793f2211c0fd800f002e07e421a8a690f2e09ac04b8f6694d3211c21a89f903fe07e41bb832313621a3c344868103f61a4c23d8457136e423c10d905322ce071c9bb8375218d27e64238329001e007406589ad064626c40fd846908de11d44fc8203136a0f7c4db821b14d239b49464a69800a0a246c949f983f227fc71f928c8bbf15ec2fc85de90eb034c24c89a703a615744e444ed83f607e44fc88751609061e7e681868957163c25584ec94cb1e149664705a7b61c12424c64910610ebea988d2910910eae1d783ab0839298e0fc802504e61694a51822a94b70d1498d4a518d161cc2525c50f0b1d291e32d92de948b18dc3d9897d1279290e1f187e68a5312b4292c5290a4a4cea51ec1b90d2a57f233fc1290389089622e826d05ce0894408843f0cfe1a540dc96568cff10fc408845d04da57f4975867e90eb0bcc43a429d80020a7251bc5fd14c5226e267889a8fab0bec3ea4375807a0dd2509c5f9142528c621b96308047115c01149ab8c8226aa354c6a92e8528ae32b972c8833102c20c471b8e3636f250fc0011c61283e0008e34940b000470c49ff8002390a4f4c4512a2d0d462148350873b11741ce49e7889637821fbc3f72b9126161fb96608a8b197c2a2474588c2513238ec7450e3925de21492c89173117c4c247d588623b3a3bbc6ab12ed0d8e00083628e47077493643c1889a0f0220cc41911711b2e22b8aa08aeb198420dc43908b6106a270c57b0bf6289a20dc85708361cd2260c57f0b4d0ff61a2815b26dd0c3621f872b2a11052e17989e902960afe33a83fc8297052c4f481fb03fa0bcc18684c107fe10dca9682be89830bccb80870709c20afc07782af02d228545628ac9292e0eec26044e183fa07e4158800f003a5c0439180cd00421384a7184590eee1b2a270ca0709c207344f344e1ae021c1c00289fb14fe281c53d947904d629bcb1d8a6c861b052c4f482f30aea138454a830d140e073c4d8457585e607ec0fe83ff086e0afc17380e915290afe0b48a70829727a40a582bf13d2052c2ba889c8ceb10fc3ea457593d215d40a58a94857f05a41808ac082970bcc21b97010e0e001415f89ff0f1207ec0fe81ff03f20bcc0a58675083927fe17981f903fa10dcb8082b1057e1c8cb13847d08ae27fc50781d30abe2a8a4ffc2f303f607e410d891f22021dd4123827d020e3e2215fc43705e6175427082bf0602273a15fc30512c509f6179827d20ee0afc8c149fb83fa07fc409845b083927b6408969a93d7118420e49e985e6027452781d1140507b6347868908b607b2270c68f0d0207f40fc82b109c25c024f2c3392cbd2696377891f83f6247c4b29159046e46da4b2c231049245f21fec5d507fa034a157c96503a20aba4b2c9ed142921d60fd81f913f208c41238f7c8bab1a2434081fb03f221d437785d508da19d623586908bab1a2443a86810dde215c431843901a6204434781fb03fa07fc0fc841d12a226cc19084750cea1d7c7478f051b86396416385d492a32bb404e4875887220440fe81ff12ca21d406994f908b6254451e81d30abe2c2a4a8c45b08ae22ae34786890ebe1a040fd869303f21f9437788ab0f9a452c8c48237249122ae5378741248521d651880d30d1e1a24340869303a6157c57f40d38932034c423c9b9102f07444d340d38932269c06981d31391034e431895101a6223c38384990872269c408868903fa1a4c0ff884713b607344d28bad136e1f943e68f2f083a116440b89b0908f12645d38e52902f11444e786572a211f5639097008ddb10fc15c40ef83f607f407746cb88b20c6c576449989321a7e0ee8e088bff07ec0fc8fef1ff208cc80043bb83f607fc3e387cd0f962a7455c816308ba0eea24cc49910c60c6224cc65b0c8619cc303855701e21a242ae86810dda15442ff88110d1e07f40ff93710872223c34f873112c60e3ca2186e52d32126420e846914f9034e0fe81f905e61a7c069843f05611a7e0fe81f908720ac404e45ff81e2) (q (ReplayFast.packedGroup 6 0x13763728485090e122428e8929124e24944b484dd020a558a309c1cf142d17162a88613114a157c3aa89c11352171434789d69157219442e8b168c27184c452c55d0abe2742309c6590aa21a543aa86130abe26ea44ec64310c619ca309c80d0aa2121424584890cae184c495855f13821474383870d111e275a34ac6330ce61d5434a8863142e18f455b46958d2a28e431e8af08b83122c24385c090eb21d448745df8cb2177a446c50726ce15ec0dd81b90952058425f951e8953052c01084a90b4d21d60dc81bb090a121c76b8ebd097e12a4010485f806e18c2423c4ad13551c762f6871c8b7f16fc8f647bf8cae23ea3ccc80d0916122432994e51a151e1637284da8eab07443aa47718c8254123aac55f03b626a2291c70d037a148a3a9c6532ab224cc2a3472d894a1efa38ec48b090e1f2caac86532bb51bce19f83e1198917062df892f0b811b3e55b868f15851a6643297468d1f1214244868e8b8b26ec04b89dc844b0c7411245478916121c3e585c48a3f151c28f46818916122432a85ef11ee24bc3404385870a21f234ac63f0c762882349c70d292d1a3e38686ce8d13217433945758aea4ac44ce972e8d03122c24381510b8119d621a93408bff1a6458f45d58f5e5ca226bd1e91f9208fc8be44d189a24834265922089a3135c26891fe8b7f122424588f68aeb183c30687cb0b7d14b63b8929b2ac913be211891689db18dca7a954a89bf3e6411f9158893316e42da90d48903435486e85b521ad11a635986fd0049003e0078a64844b003c112441b801e28f2207c00f08350ffe00785748023003c008408d801e0232156c00f05590e460078a3486d7003c3cc42c1801e0daa15fc00f27410abe007871c852b003c4f9423d801e26f2015c00f005507fe00789ae83fb003c45c41fb801e244a0fcc00f0ea9078e00787528337003c4464169801e4f9a0a5c00f0f0903be007829481a7003c34a409d801e14b204bc00f09010096007840e8043003c012401d9732005e0e88b46801f005c0f1800f055d005e04b81fb03f21a4434486810336005a007c169012e07ec0fc80d30d22005c3478681001e008400e809d10ea5c0406382bf0f121cb200ec01d004207e406981ff1cf90086007809703f607e40698691002e1a2434083ff080e2544010843b087a293c37786f3012a25bc2b2884680430ffc04b840712a20076542800f012e07ec0fc80d30d221a2434086f3012a0f4c276400f812e07ec0fc80d30d221a24340800f003a00844dc401d81a6003c04b81fb03f21a443448681003a008626f86ee803b034c007801d08760b0200ec499158a034c007827b0296025c0fd81f90d221a4c542963311560f4c010911e801f025c007801d013a293c06589b9142a0c2405885fe81a7005c069879514e5034e0b481e301de2b04069830b0295034e0f180d307c208f400b8a9d01de2b04373846914e2118404b81fb03fa0ba441f81f9292a45448da81a10722433a234c09703f64c9a077c1e301a60f8411e80ef002d08f654e80970d1207ec3498ac90fca1f3411e8469236a08dc8ab4469847a07ec118824922f508f604b81fb03f2444c89d823d21fd034e0f180d3114a052c18584691581078e00b80970d12027421b81e309dd034e340869301a61f140b480970d1207ec0fc8ac50baa1bcc4558353012a2a522eac16901a62b1434086930f8a22ac04b81fb03f244448aa8237236513be00b809708d62542069c169012e07ec0fc84ef14e6525415f80d30baa293c04a8ac1150a080c55986e9221513be0b4801710c2217cb5b8aba81df216444e4017802e025c34486811349005e04b80ef0cea027400b8499137213bc3448681123e1bcc04a82ae802f005c452c307029513be04b81fb03f252840fd84ef04621b361238f8889df07ec0fc8a6a877708ec7bc412f914a08ec123904081df025c077809d04f6052c00b40ef83f607e400b80ef025e08e41229100825f07ec0fc91230462459a077c017025e025c34486810296247c18382f50dde03bc538412f877a005c04b86890d02052c48f830705ea1b8c3798ac5159229c415783bb1a8a266c4ce925f110a559c4018ab50f5e37644554021812e07ec8aa82332325005e0fd809703f25284097891f22b244543448681002e008437993a3098a140c277919f235e469ca4d80650d9a242c9929409096a4e5486985b1238e06849e2496388a649ba455c7b3150921d604b81fd03f24f5c04e42ef85de21d48bb82351f8121d612782371f05211e562871315691bc688e8fa1046a458235fc82d0c921cc204bc097022e211c35f80970d121a040fd81f90abe156c3788f6708ea2272423c6bf012e1a2434081fb03f2045c2ad86f104d5205e119917c8f2f47a48b3823722451afe2b0809688d3157444e43198862559c38994fc84d71afc9639101048644f20f6c1290b51025e04b81ed06320c8c23488750d261a043478689211e0ca40ea81cf01b2277c501826b0d021a4c0fc8a0b04062c4c3e290488ebf10eca2b469fa9da5cba0f6c1ed12c6025a135c43504d507b60f683198632025a220c9690edd07b643a86810d1e07b421b872f08e611bc04b81fb03f22aacb9941ed812e1a7c22081ed10ea1a04347831b0e5e025c3af86a525191d7e5558002888307b404b868f0d121a04349908f08d2) (ReplayFast.packedGroup 6 0x1bbc35586ad0d5e1ac48af916322b643d438687b3093d066626d848903320b3c1948bbd0386124c5d38bad00522f045c687af2c210b3e0e18493090e2eec5d38bad10c62f045c687e70f9a15445a48b5f1762034405b90368387136c1678bbf03862f042498199086e0c6c2448b710a964c24511885d16fa1b5ca188b8d04524b5c84e42cf89b62efc5af81c3178206645a481d317764c2442e87390a462ef42b4877b059d148e0cc82f312d9070e2498b4903a2074c2198b9b1776148c5de81c3171a58eca9e8b7d13360f9492f92711b6a1ebc5d881470c0e241c6ec89431d51070e2918bbd09262d240e88b9b03320f8c2a384730d1e2d7c9808b712b9a266c92f928324e2070c5be468f969206642918bbd05e6250438795ca8a8f2d240e88b9b08ae148c5de84932862575c21b8b7d101e2d7a291cb4903a22e6c0e98bbb033221941948b5f169206643c98569059f2ec406882ce8333066426dcb9b03a22d220ccc48909b653c49848a23012e2c2442e84350dae2efc5af80a116fa124c1f18df325ae1ecc407820304222ef4888819905ea2dc226dcbc109122d2426d88632bf6028422b84590cae07345c68b7116620f94b608b7c89b72d245e08bbf0c7e10cc24984db16fa10d492c928f07ca2e3420494e72a79136e244928313124974458963b2aca2e3439c845728f20f8c200840326ae52bc5de80d72b9a0bb45b8449396920734598448b88b6124a244cbbb090f074c5a4448581ae2432207c20f298e061a145c45f0fbe15d20e1c7af1aa1070620781d309b6121c26d840f038218f457385550a45070626d81c1154a12242458485161a195c40686ce8383103c244848b09b61214586887513ee070432b880d11f2268429187bf131217f41f18bf9028e2a3c9418b07087256f4a188a7710c2363458041c18a46070426d8af710ea27dc2428b0d0d1e151c2f385ed029a2b5c04a81b507c61e6455241c189b62bdc2428b0d081e18fc58381c303820a2c3a98aa48517136c21c852310ea27dc2428b0d207a0f8ca3c8a8f2b7a0bcc1938a7714ba4e9413082030516266a43ac1cd081d148e26d852313951d4e22781570ea51efe26d84850f7e2c32367c7cd0d0323e49d3448589b6121458386630e3a121a2e0c45f0fb221422dfc5fd0d9d121626d8485090f2af40e8840e890b136c405840f0c7e121457b84870d0227da243c4db090a2bdc29189cb10ea2a9432a83e3081e18fc40584db0916122447d8989090e05342e087c70b7e179c2f681b5012a2b5a2e0c40f0c7e136c38a893d151d121e207863f0912122c40588fb131210cc24385c10fde207a43ac7d10caa055c2434523839e103a243c40f0c7e202c24584870912475a242c40f09b612140e789ca890b136ca948b010cc2116c20784330c7e202c2458489039a27dc2428a8f251e55c4179832714ee297422889410e1e09844c4957f11b223ec39c81c924f20b2410d8aa4890b1984207863f1026136c242848925062644495965d0bfa2a94367833907862b9c291962c8d9f1914446440f881e1b3a3fac871027115d633185748f7f122c244880d0f7d103e0ee89a9081e17c42ad8a1a8c6712fcb8e43c1878223ac4524575909a21443a5887087f3559c17b83f8881f15d451284db145a103c31a8637144228e4408863301e221d42fe96f28c6726a426d8a2d081e18d42aa8a20881f136c516840f0c9e2034245848908aa23e44d081d9107227843e38575144a54f4b228a10881f15d45128a3f0cc222ac50b840f0e3a28e2207ca3f0aea289433088ab142e103c26d8a2d0ca2122c244880b11f6251c333440f89b628b43198637081e28e22bac5750fea1a3c51f47f59156285c22d857509b628b432687f509161224478814d02ae28441f18d811472202c2df88fb0f8e2624364893d141923c64558a170aea136c516864d0fea17044058a3910ae360477e81a51c1922ae26d81df145915d626d8a2d0aea077c50b457589b628b424584870aea22ac99e457589b628b431b8a3908721fd449a88f10aea28fc22d88572bae50c45068a4d142115d624385749157136c5168637147218cc3e58a3f100b198c20747f593c2076436747558f96201238ec647081d1b3e26d8a2c8b8b21b409c451d84360e6226dc75509b6285c28e875509b62b2c0e689ef0c0e35a42ae85510d9e2b1a26ec8551941136e28e871d147e23dc500860709b61e1458e44db91ee2804303880b0c7e137457d855715be17b4242848b090e122432a85c10b7e23ec0ab89231562171426d83e311561fd48ef48f78abe07844ee471d8c82137432e8097144621743e386730bce181c38e89f513c227f432a863f101616fa38ec55f039a07544d445bf8916121c2df451d8a3a13742ab8a1b144a115438e480587aa2012452c99d1a891e1632d889c8a3b1e1424388a50aae14742a88acc91731b9440048a58bda15d4347478589ba14742a88ae28a3b18f43c2855f0a391e16406848b0912194c47b899b2e5d151e406848b0912194c49885468d2b17b41c7468f901a122c24384890ca61f2c49f451d901a137428e89c48c270c9c92c45c5890a121c3c244dd8bf2137228fc5390c61147632b863d090a122c24480b30a3d13763aa85c50c2617140e786590b8a154434a8557143628842ae8a3309ba1c1c386888f1471))) (q (ReplayFast.packedGroup 6 0x1f344ce89a111d624b450784e1029a0f2428e4a11a4b218d40e9865117c22f4449e8993125a1564507cbd7141b17c433348358c9e27c441a4a0b8e2253ba4efc1dd16a122a64ef94991151281e2058aa0937310cc4dc4a03a5b61322500c6db12b908363e18149041905060a081490041228645080b3016a302a450cd7d1679212e52c8b51016e2d9a396c6470e59205642b884a8a470c6c40a44d1877a13421b9c7890a4504be09788a086cf0dcc1b3467588ae19d24ffc31b2e150406078810093a34c041368459063657f421b89d093fb197c55f41f5889e2a0a0e0c1f5038127ee32f8c908063114c018436b88760daa4fcc14d09c127de38696a293eb02dc5ac49f3ae4a31824f7c42314810fe621383f8894b10c417d897e809f129402747378c9e1cda288cb3716722c8cb7b8b2e84ef144413b478188b20c6c136843715c20acc3c0841c93b700144ed95fc89bf1f345b442519aba48aa11cc239232e459c11d8fa28473137c12882389057115c41549eba5b6353415947ed84aa08ec8be427d84fa1fb2495c9251255278634d8fc888f3115c1f1847893bf410c82a8237209927760d0819f009e2492080c0050202276e383951893af058c27049d5829606da4e8c3630561273e408864726cd272e3559648824f104409385a49393198493c46f78cfa1bda04cc57b117a270404c49c584de02b24e0c06900da547a2dfc65f0b7d26f6618893d184105960b28a5a9377595415b4817a2b246dc11b91148f2f1e5c40b8241049a440226bc4d709a23e8c1219166902f205c89e49b9885a31024dbc67928d918a631586289213152448449b5a97a0ad24d8c6370c6a30024d7d2c12baa54c41138d291a4108e611c8f888f570adc35b82b08c5318a43d5841c819f000421b8297019d24ae3018a2690474a7c41147d78c8e28da064c43b01911d2e50c9702804b37dc01243ed8f8624aa1c5c57b0bb601dc97b42af8cbe10ec3a596cd14be299c93c838b08121f5c157820b0f860dfc1f68378935b17c463649a98d760aca286c04127110276323850d0a1e02740a585a8934b20c49a486988a9b20fc2a64943902609b44f5493582ce0594010434986921a149cb492f8c2e52923ccc57b2e3913463cc84d686cf00041b344c989a21322495c4a7255d186630c80ac8f5b16043d641a382c6068a492c161124923ee0b085dd00da06c218fc26d063e0ac209bc1dd0cca1d0c5ce827b03a623ec22d88ff0cc22d343738137167e21d41f2892f167a36045a08935169d04de0e981dd0cca2e7447d8661026e1c745a7413783a607743328b9d11f61d0c22d83d311fe2d3437386610ca21c9449e87b31312263c4c888b1110a221c40488031256179c2f887c7167a2d1409b938d04da0c6c4e994ff029a2d0406b844d039524ae180892a91f7074c0ee8665173a1d0c5a8845512864c0443a89d3077a2cfc5a0954b0f9a0ce4276899d11f62d3c442814d2c3a2d3437388070bce17c45a2857b144d250e0e981dd16a219943a18b9d12862d3c4d28b3f07ca269c5a68b3d12a71d041808952934f0ca4a4649a583a607744a18b4f167a2d443328b9d0e8619440e984372d822d04a18947910c20bcc5a6896f8e82254e373852c9287074c0ee8b3d16a219945ce84370e8620644a18b3f12a60bcc1948b4d10ce57343a09431133a267c5a088eb11ba25b63e689e692a719945ce874307ca1c9421b9479251e2d04204954b0f9a266c4ce925f11d6534c1f98951879253ea4a1c1d303ba2cf45a887250cca1d0c5ce8943169a53d4ae6494784360e4a4a1c437065251e449fc4ed168124ee18d89d3102924d61e4821b038624cea988d290f1924c69a391909157191c455492f8fbe058c38a492b8f660f4c3739285100624a639c87c70f19249ea0b8380924b0574010492383b22cd248fd54b0f9a0f0ca7549138c06244a48bc3d30dce5312489c021011a32b247dc7cd26c2552a366c6cd220122061fa888d10c6220247cc67d14a123de32b96c08273077409c48f1910a3d12455c6e7198259dc40146998e4e1c6401243f587ea066434c81cf0612305a34cc88107ea066444688ab08b21a640e788f091570fd40cc81cf115523c618b8c7c91570bfc615481584da20523d4c3b10f5258021fac3f50332073c63f48a58cfa50ca3bdc06902e5127ea5a962a87eb0fd40e7819887eb22042a8849f110222341fa845918e2229463e832310ca5d1c3bd48a5914a30f421696ba914b21d460b84312d750fd64408551110222340cc83f51856320463880d91149229e372852c914b136c2ae8c7c87eb116c9848739185631c406c83f512ea31f434c8c16911b22340cc81cf18b522360ed819891030664243967c8ef70664068877b201521fe42d8cd090eb0c6c45348158eba1d143f547bfade232023d8c6e707a620223ccc2572c150a7e14b829f08391dee3bd80b50166305a3bdccaf016231c210fc81525d507060e0821e8073070401c476f83821ec23a9c1c111011c5e0e0893a8cef070433b46cf8382254a347c1c110fd127e24f8199039e2f6a2a3c6e5100d148e38380050d5610dc518826d261a1fac38b86d51c0a009440a83a089b71d041fac70d060a25fc3b783f507e249a224fc1d50331124e19c94fa891337dc3f4448783ba0662167c2ff061232520e1d15d282e) (q (ReplayFast.packedGroup 6 0x74460c896b088e297a4b5c711061e25aa52fc423151126a61e78bf292d724144438915aac622662ad8c68827b04f40a180208f4b09bc07145dd81aa339a26dcca7016e3172234d41714ee1bba112c22514be28cc234958d0bba11a454b896b0cb21904a6885f90aae218c1c7803701322264372870d152a136c53e87a501a229c43998a8f122a3cfa3d2c4590af617e43208659086e0c6c13689db13d61074a0189ab29ba26a43d24a958e1a19045908693131249746a287c70bbe284c002853a92d72a5c54a809712d52a6637a84c894df1d04182852c88d315742ee8a9708d225ac44c83f514de1c34b97954f133d29be5908a6f2e5d29ce3d9842d0d3d25ae3208a9511324c2422d865d1446217438687390ce61f1c2f3860514e60e3c21b86e514ea11ec4b583bd2ddd29f60e78bce94e71ccc0688a712069226659b81cf17c11ede3a0896c88d311a42eecb2f039e2f62234c46910c6510c04b8a95152e035401487af111e1c1c2ab87b72bf6028422b83bd0bba29cc32b88988f6f2a5c1c786e5288635d437a8a7d01063f22234c0290f6e223c431852b01a229c42348daf0cb600a4408858911392a5e0f58b34952b2ce4549c1cf17c52a3e219843117992a36104802095130c1c1ec846695075cbc3e585ed133a221445c4a758dca1daa4f7c9ef2add297e2f18a338abe08924f7d45f13dd0896112874285870ce445a82c30fa51cd61e4821b0a3a25440e38e788b030f4cab5452188ae216c3a68a5f124108962b082250e69136e31d870d09b603d42904225a4ae0d445ff8a3317ba4c041de944304da11641938c052a8e03a4604930d121a115439c82192aca266c4ce925f11d622143498c07044a2fd43738a830f9a0e64403865f072a05342f383370b0229d44f64a3397da28cc6048953180925b64cf88dd133a23ac4b64a33a4ae0d441938c0517fe58bc42b8c070e1a2f7451986928e97055c28e435186a21cd69ad8b3286a32f9c5ff8bdd085e18f45448c090e6a495c1908459180a1c440748351180e1cec39c874b05d90d465448c0924ae1cd40748be717fe2f7405b8321180a1c4421c95bd077a0c2c22a8657101a1164a81873905da0bac12f821906a22fd43e695ab1a890d4692c835117e12a265f38bff0e6a495c190848b180e10c460287111b6a290652089908e6b2f9c6028bed17fe1c4492b8bdd085e02dcab788cf11aa497446c89910e6a5734604473588a2301417d82610cc6250460388571b021cd416883df0e7257445fa4a878c8216a2542c6d127fd2a0e5fa8c031c6e59ea540c42b2b5929fe0cd885094fb2c9453dc657006117765938b2d1652195c3728af88b0317742f0858126ba550a53cc43f10623c04b154a77887e1c9c356883094eb0c7420d8009063a09b4206841b1ab25402417d713104220ba539cbef17d22fac32b86e51b35299e2298a6694e329c405a80b3179929c659080b71645279e18089e694df4a5c3494a6daa1a2882522c7d1148926163e389848f7b1edc3de81fc94d7191cb0d4a69a52e088a2ead25f0ba9299e3a0957e94cb0bd4ac44a5faaea028420183a705d129761ef94768c17156c305471d8cc61c721e3c44b078d0a5e14b87869423215c06a4a0f88be297a244c6d70911251e1398a58878f0f1c4a3439d88ae0e7407940758e2a008c03a816a8f5729044a6428f86160a3a3a5c40315d11c86101830b0e1e4432270c4a509c114460949578894b129433285110e4208b421c885729c61d0a390d6f303b214440e986510cca2f8452e805d143625120f1c7ab03c5144611685112de50e0629583808a2314442528439102229940e981d90cca28445ef880d08aa1c8402e871101d21d2c5e9954b13f329044cf474b86420014ade83bd24b20e745e8825f06a328fc1a889688e43074c21c95bd077a18d4074930d121a089439c821917a655943e68737133a17c4475838f13f20e62288c22d14ca07740ec8a67026e1c8459a8a0f166e1444111898924ba35143e385e70e95299e2528a6503b2074c5f08bdf0cca219ca719443086a01744078bd094cb1584b794a5daa8e129252dc309051d296622e934094a34f84398827505d1293e07080e5004129064438a3f861655321a8c8e111a20c2c1a89586947b3a746ea87070e4e00146f58df701a603942514a3981d2089243fc66110fd287e1ef89fe8e9f09b43a747ab81a61eaa252c4a509c3076450f44a5ade6285c2708661045a1c7411684e103b2129251bd563071d28d63868a33932228c64438a2d86025532252c4a52a5219940e9869717c21c34516805d05f6572c1114a2d83a62f843868bd308b61984193962f12660c04373821b144b454c4939150894b54a44e487390c6a19940e9869717c21c34252805d064e49645e8842d0602498a510c44b04363902270c1d909c2287e0e98bd889c3138450b49238cca4d9449144e189c20764508864f0c6a074c5ef95cd134224b433396f3143717c450cc55b071d13862708a1783b2074c5e74a1583a62f42390c1dd16451386b7981d9045a1384430832d01422a8420582170cca01741968aa108ae21840e98bd3135e285210bc32d10c210e410b8721056e4f641594a1585ea37c2507c1dd2dd913860ec8a0f09c128460e98be2941f08b43328743065a2842270c63503a619445f18bd329b6) (ReplayFast.packedGroup 6 0x28fa1a8d6d100ba0d4449789f70e221b9c18587cd11f20e049cf800691f346c48da852b11f21f92498c75313de0174498848b2da20c2c5384931873a1d4c4f794c100ba3604b688a7105e60bec4988bec94e328045f683af17e928064fb83af134524c64fb83cb0f9a268c17d8741126246524fbc1cd189d27be1ce89a9934a1d4a45fc3df067e5be437788bf0da2008a4d2c3df11db0cfc535439d80ba1d4c4768321073a5b7c32484392aee4a942b386f491db01743a9839d0c9210e4abb96df11da122cb6889a90616080c952932d134a443a4d4cbed0616080c9528741265a443a476c64905a2201423a96d111da0f5410186e722324cb488e89a58e82268e0e68c2c91db2fb410186e707a61d0488c932d22390e7602e875311da10e4ade839d07d526160e684552aca313cb50899c92d734dc68289678cae56b21cec75311da0c84245835108722044497871108821b9c074839c8883073461f439d864200141ce825f061656f41de84290406110439c82eb051a086446988c904b124be0e68c7288830c84002839d04be0a34468844091db23b402e4915985a30fc6438e2b189d23b61a881cd11da1f766168c8705f61f72476c9cd0ea522be4b38b0e8ea71d4c45748c5885e574a457c7512ebe2fda1b2c30b06c9210e66f821b1a211d4e0ba8752906f4634a5491028fd3203492e88d911e6261441b47dd985a31cc3a086e726d51dbe23a82d08ea31d443b745478bda151a0d1c7c703451ef640885be8edf118c3a9c55500591d46231975e8d33108c4f746778f8e5912234c1af0ba206da19dd6210fce3a4211ec1d1187d00b601683cc810f1d4c33b876f06760d72016c02d047a021c68e8d1b08d236d44c4925d0e1a18ec32b873b2daa1ce466680e90ea205ec22e86988ea3021c0168d1b047a3474419870d10da329c399830b237a136c08a90348d3354f467d446988663172043c02d047a11a4538883310da021c136831d0eae18ec38689f7000a265444588ed062a10ec74b8a59125d11a6016823d14e2195c0e884688b8722bc05f4469990a30b421396d488930cfc73e423d805a08f422485c308d1177618e826d25160ac4b2881188b87195c21f8d1b106621bc3738a3919f60f24acc4469999a112421f8d1b06021d04419886f0dce4a841c444499a36329c388883310de136c224828f0bb91126388896a86cb080c887423d805a0894538823d06ca20cc18e886f0dce0c54a4591b6875f1d041c8c96d24710d9618a81d1185a1d04ae6896d1346313c445903d11d908f6538808787b249dc18a844908ce241444381d103e2021a077c0d30231021e18a8914805b1a64016822501de347caa380871a36333467d821b0cc621c437383af291645f2043c45f1a36551c66683011a3a1c3443886e71d8a1ce43b6896924be525c62e402d8d3208940778d1f2a8e08f401680871e020fa2043ccfb199a086c2e186790452021a154cbab149900b634c822501de347caa38ccd047a33ec13d8d1b01e21c9c18086e7079211a467385c329160aa44d7802d1a310aa662e95470e321c9c68d86e707223334180821b22a245ec15487d11ffa34643a8819f06c90e4668d8ccd0602086ca098391275a34648a881570552430c7fe819f037a42422e1ccfb0792346c3738ccd0436170c04389af117e34643e891e6810f0f2468d86e7010d170e69493ad22b911a667d83c91a361b9caa38ccd06021c9c383834b07d2170c23482a9282a22fc8c6446999f60f24aa38ccd04360d2c1f48c5d08d204a40de94591ff511a63d28c5d19f60f2419c864706960fa42158d1b0dce551c666821b0cc610fc1af835b0f5e080441687bd08d2102c15887dd011202546f6814b0dea421a3eeccfb0792346c3738ccd04361f7476480868fbb33ec1e48f6723ce26bc3e88d1888d32144234953122b91ef64218d2908d245722e1cd1b0602239444389a48b831c1c32388310f7a09c6138905081df347c07787331a12329c6668d1b05f61c44438832f237903be68f89a91a36329c07784db2802170467385c30fae34622e1c5b12c0e37cc3988f008b831c442e140ef88c2346c65387111026198c3ae940115aa17043ee80050dce136c2e18ce7087a0f8419f87e90eb6231413980ef2df25b7458190268b8725ac14745798af2179c2e149a9994e346c66682fb0e22317426d842f2ade23444b489a59a36558c2ad8d1292d723444b48a3e917718240db46998d3222ec538870d0ead22ee45d8a70925f109c223953b03a239d2476c44703a202fc61f48bb862a111c1ec8757084e18eca9d47ad811200823abc1d119091a66538896b0d3207446434699aa8e1a623a8c1bd0ab61bd4848407b81ce01ea34cc1d1044a08f462783c5185a0c0c13d80f10ea230fc373802d0fae31ea1b2c37106ca06ac3d6892f0bc25c3425e8698810f522c8ae402d8436055c3e8851d11da23bc47388cb116e25e412c825b17f6201c401802d01ba17b435382071176021a3a8cc4f078a30b418184450696108419c89a91202241447388cb149a31ec6278c2d07d226bc373821b0726457412d814d1d321bd211ec45f087e269476287570ea208f2364c45f25ce1b245008850934b29dc3ab8751107e10fc32387bd134929de331845f087e21440ff864710624e2c3de496b92d629c60e88c8292d7)))) (q (q (ReplayFast.packedGroup 6 0x1eda10ec0610cae254c6168cc919862a0412f864714f102be030843f04fe209c41282650e0e02bc53d8cd7185a3324661839d0c7a195c22a87cd08560ce441c965f13363364456867f2bc907b6030843f06a2018410b8a33064e036c10e805b08d60184193805b056a04cc10083bd087e0adc13f855b006a1bd4176828704ca1d046168cc3085607b2176c43f011e022423f81a10bae20c430b8126850f04642a1853f24123f0cae2921c843b1c1c413882500c210fc10b8a3304fe036c10e826599b6343447b8cf4843b28cc10b80db00c20c9c2ad843f04fe08746168cc9073a330c32b84550f9a10acad683391072097cb2f899b056227ac66c88e104025a3495f421d8ab600d43a083010711085e06d883300c20d3401640db8aaa036c030821d0656099468f88610dc2281c10b421d850e28cc030802d064e122c6a082ed10ea0872176c061064e122c19d80c501823504688843f19f2191c1ad82ed10610d86193826d2c550bb668882ed124a17f42bd865f2e3a4e3425e87a286b70184193848b19f2191c06280c11a820b4441282ed124a17f42bd95e50c66052a176c3c305d90cee0308327091635046438d11087e0d6c67c833b08560ce41e18919056a0adc66f93f504be210c1808e4711990d6e24589d1043b0f9466f830104390d4607485dc86770184193848b1a220cec03083272bfa0b4441388250ab617f42bd94b9139d0cee67c83c31a820bb6b108d3d149a239c2ad89790a8e34aa143c0611466036c21f827f1a3e214c016427f864e51e206dc55508c6036c231802d04cb28bc030426390c2270a117c99f11ba2674475844d05ea1cd2110d60d035d036e06d8c86839303843dc40618ac2018209fc345027e521206dc1d11a3d021e8ac8d29238d018606d80871a1a07246a087511a36018413f87cd2ae2336c65d82f51a8a34346a087cd19b6114c4ce899f11d6237439a40878ea2036c68d89a500c3036c67a81c91a8232ecb59822f1a1a0ce422787cd07a610a457e86571a8a56b44cd899d04ca098c47088eb06ba0d6c1cb83950f6a01841108087190508be06d8cf507a65acc3a88d1b04fe072421c83e328f256f4143822f021e4112117ccdb1a82071c85b81631a721f2c890859f045e447416390f4850f191cabb427f81b65b6a0fbc1cd1905072606d87511a36215c06a80db0ea2273468d40db83ee1d4c06d83210916072465f843906a251e4651844f0f9a55c464f83390dce56f41de845901d20cec32b965f1a8a366c65c899d0f5e23ac1cb83950c8e15542bd85fd038e086411888311a5e294482341f78ea6036c190848b039232fc21c835128f2328c22787cd2ae2327c19c86e72b7a0ef422c80e90cae597c6a28d9b197226743d788eb072e0e5432385550af617f40e38219106234bc52888a883931b9c0fb830b0ea6036c21c95bd077a0c84245835128f255c4074833b0aaa156c37a92a50392339438387cd11f10726373830b254a442c8d8905519ca0a1c388827f039222bc6cd87af109107de3a980db0642122c21c835128f255c419081f70e7233e46888339040610a4185845901d20d8419d82ed0e0e5a7c70b825f2b3d07de67c81f706c333e4101830b01d20cec952910d0dea1c442b38d3686774dfca4c811883ef565c1b294652549036e3a9835101b60f940fb825d8872488c23b421d9a221b9ca0a83c91e4107de3a980db06a20f946c082f304ba07dc10e8cdf1e0233243e68d450702267a0fbc1f7197d087612e875301b60d441f28d8106761d0468886e70792522c421915d043a08a42aa852a867709743a9835101b60f946c086e706761b9c179852c8677344442183c92aa24cb4a67425d9352036a10ed1e10e22155469b40db86a21d4c06d83e3043a122c12e8753043a122c1a880db07c60ef421c833b1986337c214820328fa1b9c0f6846b2ab907b666487cd03da330a19dc753043a122c1a880db07c60bec19d8ce5075e33e219dc4290ea60d4406d83e3043a122c13082fb077a0d8419c821b119a0cec4d78e4686c31d4c1a880db07c608742458d110aaa0f6a10ec7530ede036e1a887530872360406d9479043a097664b8cbf060207da10ec25d19860e74101947d0439097617d83610e8209741c88ce4885f1b9c1e9883686c333e412ec3d304060876373883681b70974179864901b607de64b83af1945036e3a982d108da192412e83510872036c6618cc9073a10a410186e70f9a07b619c86571b363514b2f95ad0f5e266c66c825f11c218a42fe864703da0d6a06dc7530c9209741798d810872114c3a0826107b6245421786572b9a258c248899b133e037406d81f711c2237416586e712da08741c48ce50e0e1c2c384820310921ebc1e9808706c10f6e1308915085e22bc38880b70cae0f6a457c96b19e5192612e82f30c9225bc64b47dd812a22ea324c35104ba0bcc3248cc3185a080c3ee855519ad1f76b7188cf24ba5cbc6a2867719b119263a98d8108ae0974179855504c21d0422987dd085e1fa4457425d8ea60d4421c8d8119f20f4c3738cbf0406337c1798c8704ba34dc32495770746446212ec3d30dce080c21487110c7a02dc46288d311ae2344464888912d209740e2956300fa04a445d8d2a873b330c1e18cc886a30e743a98931064253e424592590aaa0d421c0c8870e0e) (q (ReplayFast.packedGroup 6 0x4a3c625840b2a7a1f340ee81d3168e5c7c04780890042038c11780d3182914260ee81d307ca199428486ad18ea31e45a395cd1336497c3eb8c770446184c60a46e1abae10242f946ad8aaa07740e981370fae0ed2284c1dd03a60f9422d86610de636049478509168e0c9c63a8c77182a312cb1f87330e1e19fe10d83c922bd19ee607821b0792193e37381c2876b0ed45a84649ade618b62aa84e08c270c9ca2a45f38bfa051c29b45ad9106088a2bcc08f0f59004600881b4852726244c888f311aa0cdc74a8292842f077c157857880f701ec10b42af83be16b427085410cca1f5c2fe81471a2e074c0ee91db1686318462385f303de156c15785dd0e6e318a2f9c1dd03a62d0c62c86510ab625142eec5f118ad175613082f52b2116b62a98541897a34040ef854103a6317a2a0c5410af3074c62d45418a82286c332865103a6318431b8555079a1c343338a31129915063eb822c8a13204c2df44bd81b6074c61040db942e036c28483e5086a18dc25e81d30a8209fc1938c23251e116c61981470fba5bec39b4541897a074c32883e5086a18dc0a38c0b0fba5bec2e68c2f065a54d478e928f1866308c204953d06f617544cd4537ac1a241a06dca170a12036c0e98c3081b7036c13184bd83a6077459e40db83a6077459e83e501b6074c25e81d307ca360461986510cca552c3e6899d25621f5c6918c2b030f10240ab818701e509c619f86630d921f1c40087af06f209c4105819a8a13077c0e98c24897b40f461144a993e25cba1dcc3b90f3d128e2f5873689231a14b20447f8bd61732220c0b3016232721f7c7d107921474b01880687cf0f24a9b4149829251da0c8c21b010d061e0a387c10c8e3c041be95b90322061c2bc85ac87030bec1c043db8fa22e521ebc7d718b50ed65a68b4f167629a400f43b1969a2d3c1118b3a875f18b4284439d8a9e00da1c8c5eb0f9620d21c0c64f0e821c44a81435b8be617ac5ed43518e6644321a7c5fd13a90cee31f880b085202dc13c95671312264c4798889069d0b3632284a884f31c4c05b95f12acd093e2fe8bf88487219c16842418caa072a10ec15b2cfd00b62aa802c82e357e4146402f843a3dd489c824321f900b62b0802f002a05c40168327064232f464f8cb1192e32ec6ef8cbe82f3195cb6a402d8ac200bc1798015005a0cec0bc8cf719e6339c67c84270c760e0467641798ac200b419d8171005e0bcc00a8179063a34d465e8cb1197e329c216824082f31584016802f002a0cbc0bc82a306b600b419d801510da0d448f741798ac200b4017801506b600b419d801510da0d448f78351005a05d400a89b7059905c62b0802f05e6005413d87331a6a05c41908179049e33dc6798cc319ea33e42188a672acd093e00a827b1a6a1ccc1018867228505e6a4c945d05a252a423a838882e3005413d8d350e6600b44368175067647bc1f381792286080c67b8cf319ce33e40b882418c7633b20bcd4b129525264859923f1f9e05e412190f1074a460211bc00d001205ca119cf9f0312427a10ec21d046e093c7c2421da2f208d47e2402f822e00ba0bec17d043a09341199176843b44dc12090fa82fb478488d823722bd00be10e8327073a52a41c88015065a1ccc69a80030642204c41980f12e6e4bcc36a946304522574009838305a211cc37a939b098a19ec35686af04f20ec4003802f075e092c7e58fb302fa3d8a1d7d1eb23a605f486d402fa2363dc489890bb22560654017439d8722005410e832d064e34d43998321073a08441078679001208ac1c4c389075e090412b8f82875f45dc11f8fc0873b0e741d7824b049a3f021d7cf9f049e47821ced11b226e095c7b84391843a0cb43b7421d8ac200b40ba821d002a0cec43883ef23de0d6e1c8835b0e1a075c68a439183ae346a1c4d1e11f3e090c8af438199ee1c3467a4365809612b21b0cfbb2452090c8ba435b83ae34721a6c07702d5087610e834d06560d461a8802c81230244045802086a305d41f7434d802a087439983e908be1e4210ec015043a0c7419582a3005a26dc0ba82cc86770f441eb8ce6859b21c416693ab224647a43cb824f045601ac7d1421d802a1e4c39942178f4a00820fbc0c51bb501861dc83b4802b0874030843f1022085c193801504da27fc22c8a3c802b087406a82170676005442b88612d9e07dc4d1830114010cee10e80610c26085a176c43f0f823c041bc8707000a0a72132c265062a0bf466d4265999a0c0468d421d84ca085c10e845900c20c9c00a8175087e0fac23b4265843a28e4030421d80c2085cb3580150882099400a821d039a0bb210ec015043a5b3a176cc83185a1d044c2426580c2085c22b826510c25d1a132c21d002a5b3c4d181cd12a6320a10ec061102a085a0fcc0e903f20baa10bd75f002b158400a41ed82be056c069417b86060b2a00ac55500c2085c1938a33002a02841f282d0802b085c519801507ca018406dc32704b901ee95c807b0112034a057c99f11ba267447589e680f7030495c8925135e01ec069401580c207b4062843f042e28cc13f8327015e09b422c80e902f653fc00a85370a82036c1b087810c3a20c206dc26d10221c1c39388270946001499889ec815f085c03081ed087e28cc13f80db015e099410b8061087e28cc13f8327043a036a143d2390602) (ReplayFast.packedGroup 6 0x18240da479186720efcac945ad8dd216b209fc15b027d1bce68085610de51e062f88c388de7077c0e986f30ea3286426285dc8e13058431946f383be19940f785552d6a074c62f86510c6a1dba2a3ca4d2c06151a285c1bb0a151a7e2f88c6e8a171914318850b059902762bd85fd013a273a0d4cb51169a2cec5a381a9167919fe4258bb88a8f0f0c3e885468677098419d462daa0e23ba308c3bf0fa50c662f583188bd31f2c3e88c548b9b24fc5a7431987862912131c0db0b9a098c0ec831884c7199492b8a1104c5173606d85cd03ba1c922e6c0db0c6a1554b5f85cd2d690fbe0ab83ee8b9b0f940a38f010f8240f4691837d08121bcc94743d79116297a1dac1470fb90ec60a18093036d0d6e33f95b283471cccb9b4187828e516206dc1d303b2077c1ad8bd506b6077c0e981870cca07bc0d183b10b9a077c0e9835b030e318433281ef06960f5c06d807b0bd6086c1e481570fa20e641f783b511d21bac3d7925f071e27cc6ec96b48b9b283c62343d786b6061c38481a2876b25f4b9443b183a6077c630834b0cca21c462f870f04462644443830b0dce1db439c87091d8a01ec22f8509188d0d6e0d18187069610d41ad80af03b2074c3328be12de60174a71885b07021a5a1adc34b06b655c403d81a308b64a3c179958307ca10d40e98651076a0ec40a387dd1aa20e3c3d785e907ae542cb9443d798361b9c40d870d0aaa30521d8c34b2ae201ec06d83e503a619441d881470fba0e3c2f485cd18a2055c37583ee876b0d2c1ad957100f6068cac1818703a6194460e8c890bd61dbc2aa8c768763303c2848c1a86b7068c0c3958303a607745a68b4f16760ec43878a4083470d6c0ef81d318c619441a581a301b601ec9d285eb13e1068e33281ef03be074c0c38c6124ae068c4cd925f13e6088cb5a855318bd068ea9e972f1a8a311c0d18c5a86b710d40c381d903a619441a5866506b602bc5f08be32de60174a7186c510ce2f4ca6d899b24be559c2b68bd886b710d40c381d303ba0d2c33283e506b6036c03d83b507ae0cb4947947908120d2c03d85b1028e088411b95f287af11445a88b4f16762034aac843104c2266c43e869f066e34921dac34b0cca0d6c03d85b101b60f9421a81d303ba219c1da94312bae10240a38af5046e08821adc3e5086a1234ab887510c21061e332818706b607bc68081df03a60f5c2f58f0d18be18b43a9c5552d6918b6328876e87af0d6c0e981df0cca0f5c92b435b8696360442b83e5015e53e4b794187830e199406a8f010f1e21ba0c3c18704c70d2c057961d087a07640e996f317c61a5cade86c50dce0ef45e987cd2a96267444288070c5a0d6a0c3c66507ca061c13187c11e0240f46918e6f08121d4a0c3c78107ca074c32881dd0cca2d44b9787cb133a4ac481e8d23290e061c5a0478183a607741a5807b2ae21f5c5a4476f8e221eac333475381e61bce43c86f2875f18bc1d746ad887a0f94356475190d61b7c43346ad90c258d234dd3db0d5a4e5a125c24b13c23e8a125c24b2c6e448a125c24b0d3644f2385c33f29e61b8409e47098cca258468446f38fae051c78087c1035e0df411b95b88dc306ec4a346df886a1232139c32327d1038613980e10a16030c05646ad8dbe17821b8d5ef06e24b1233dc8170cf6211233fc00106f119ee4b288168c9318e431a8bd88c275c4c417882111361fea2f9d4470fda5ae48db44a98f8e568a23fc31d04da10ec64940af80f612f432681d908fe02bc18c81d317c60bb62f584a8815f076423f822d290e074c1168bdf015e0cfc1ef82ed14d502be0e98be30e825cbc3e580af17a5121e0ab96f488ff08b421a8487045a074c0ec864d142217cc92c96f3064e2f7c5f0847f03d117ce0ec81d3045a28445ef8bd317c2142631b86e70bd619343e883c9100e541c4c04487a7d20cb4b7942ed87be0cfc22b82ec863318dc31c8be0842f10d4415407b897a085c03d8319090e0ca447f92590fce12941f280a103a61efc626971f1bda33f2243c4a52b06121c1fa832d24b2074c60b8c81045e3132243c263090d12960ec81d317b50c6603d8217097a07640e981dd03320c641938bdb251e31f422d8c81003e0c9c947845b19021d0492c8c4d0f7e02ba18cc1d318fa074c18c8c1718fe0e063878a4104450c660ec81d303ba06645ed83e508a2360460b8c7d19020bec1c0874118e2159c453838e84bb0f9412e407b842e10d425e85090a2612941f2831900f6144c25283e52b06074c0ee81370be6277c0a3824f169e2cec93a8b408be704dc0ee81d30a261294ac1843510c22cec5a89431045e2d0218cc513094a0f9433281d30d5a0c6432486130d5a074c18c86490be508beaa587cd045d0c6628984a507ca116c33086f31b024a3cb1f82f3064e1ccc3708319183619fc62843198cc258fc33d870d04c216b418c86e3040205f2370c5130e66314c60e867f941619fa356c1dd03a6114409b86ad169a2cec1c08b508d5b04dc2288513094a0f9421a845b1b024a3c17983b116762d3c4c48261101610c44798319066e080473e45f38a2612941f284350cca219c370407b93860cb478e928f081217cc95c971f011e022403d45f38a2617cc25246138c2604da324c5130fae1292284c217097a192495c81d303ba1424ac1855318f22d1c4e1832d1e3a))) (q (ReplayFast.packedGroup 6 0x47400785550ca20c9c245827f1852312cb608c78803f047400781ff0aaa1944193848b04fe12f41388635055e57344d0892d0cce007c2f5807a855f0474007832709160974622427198960a1c63c41ff8ca204740078327091609fc21b826d08b20c340ff80e9121a537ca7f93230ab601e439c838f13d61bd430985e704e255944d0892d0cce18d462585fd0a8e31c2138cc550a8e17f464041ff823a0c9c136830d10ea122c13f8c35188a30ec31a8737003f156c3c0400f8b7e5ad431a81df18be19440ff800f18c25a0c2ea8992801f077c1578c2503fe19442df96b518be007c31a827118b61d44333800f129a27244438739161d003e0ff81df188e0f0c08e85bf2d6a007c62f82af184a09c462d839d0cc2194431a8667129622142bd85fd0c8e156c1c786e5100e20243e387af271a0e2c00785a884e3047432886350bd608443338c47129a221c21f85c11459084632885eb0c5a29320ffc1df0ca216fcb5a8c5f003e18d408e8c37055e150461285eb0cce25344a58887110a08441f081ff18c21c3451641ff8cc610ec36486e703fe09c2108cc2518be084462342af8b9a007e2df96b50c6a077c62f865118c60abc23f8c25003e26842eac92d0ea2199a23fc635023a156c2ee86670e6e2524623925f0ba90abe0ef85bf2d6a184462d811d073a199461b82af087611fc95c831d04da00842ad8089097e0e3c4f5886f15311846631863505d91756b418a3918c1142e19c8610859b142c16645cdaa8e04722dfc5130ea511161f0870a84f310c413c417b888a05ea2d6c435117d088ebc182228b43208499745298896175214fc001053d1486191852086e71dd41b9447f818a11fa278c1d90c9109fe21b827e89c726c411243ff897a330a057c34b015d01ee1a5807a873b03043d243818082138c2c6806d02d21ae496f84ac85bb10fcb48422388221ea20d4c4f10a5104760d488370ab604720f3c64d04250476379811d0352079c111826305ba0cb4a9481d3181a307460f893d252e211216ec38f023a06a40f3822304c6074c3288c0d182a306c60e9683132624b4506411d835220dc50c86f30c8e201421c81a904c60474196961d28f2074c3288843181904763798647100a10e40d481e70446074c3288c1f183617c408e87371816571c60742238c7218d460a42118dce0fba107c39d0b7d079e0e981a903ce30741318c0d106e159c69687b31826263c2f8883483cf06a4379871f183610e44088263181a191441b856718261b940f38c1f0b7e305c54185472e5e1ebc60786c1133d079e21c83ff10ae305ca188547181d06a60e981e70ab206a410888208353083c40981a91032079c30486f304c602542b387330422310463a87b31a5a282c4c4898f0006239c471881518fa17ac526923118a20f8c09f86630fba06d40a285a10b22057c15d802084230e040d4420f835220640f386090de6098c3328867041e084439989df10422064387822303ba48d44c48b3f0b9a49741f18d450fee47ba0d4c1a91136083c41541a983ce182437982630cca06a46448c8d10ce20ac621840f105e5b941f183210fd906a60ee81e7041e08444ef80d10ca21c940d480eb05da2d242bd892b028a1cb2108c54f03cd083e2ad81e783a60e3c0f3820f04c60842117c93d167d0846375881683cf083c0f381dd1689079e0f3820f0de60774415872508722184a94943116a217c439b8b4083cf0e3c0f3820f0b5a20820f3c20f0de6098c10881e718d631b421c86470dea55dc4444211841e1bcc13188211056205c37484390c8e1bd4abb8852841f074c1c786f3041e54a42f88211045e0b743d988a71a590b763798263191a26b43fd87cd0f96314c63f83e30bfa103c43c422f841e098c1088c430f0219444a2856d18750846379820f065a098c21c88610c8e587424594792d5620b43d7822f0be20b74619891f1845083e0e9820f04c622a437a8211191231ac375c63707a61bac3d9893d0be25312108c80f0ca21bcc13189ad11123554acb937f2962531cb0796bf0ede31da107c6f30e3a074c1c7883104c619944578d55041e52a41089499081e002433c85fd0986219c26448af84c61bcc41888a90dea22ba454cc41188630e42d6c30b0b5920c637982630872191cabb81d30dea10e445788a88d83221c41894790e0e1b02457c20307a6222463586eb223222bc2f885fd226522be6458c7d0f96290c89d48a98dea3104622878118721b94185852d0e8212f419080e92b7a46a482a81a5038e433a41ac8851069229e37583d32989226e38e86f291131b9c429476b8be21daa441cd5510e6565c9bf96ae90f3080c1e9911690a7080c5c4913c908b1154aac953d1a8a305c60787c707c6115ca3c81632ce1210e6058c1f2d82303a3e9c7d32b7920de0ee81d3167520d61e9958485db1944176428f8e2202d4147482f84060f4c89141e79872079c5bc482b83ba074c5a7482183ba074c5a6481b903654941428ff2903744d446191aa902f07740e98b3e802300440db47d388061f4a3b5c6e5100224a43b548158f6610c410183d3101e1edc1ae8c51066e0f8c66247fb991a31b46a283d30dd65b2a3f6cc531c5630c2117c4bd03a630d41178c448fa703a4a6f47b984c20bd43c847b78852080cac047b5851621aa3d6c3d306b91eae2fe92888f27) (q (ReplayFast.packedGroup 6 0x17560078cbc8b9b003c65845c1801e32ea2dfc00f183116a60078c5c8aeb003c6434547801e28a22a0c00f18e5143e0078c3e8a13003c5a544f1801e2f12276c00f19ad138e0078c2c89c3003c66c44bd801e336a255c00f199912960078d328947003c6414493801e343223fc00f1a3d0f6e0078d40879f003c69b4393801e350a1c8c00f178d0e2e0078cde86a7003c65f431986322e040e78c408633003c2af8cf4861b003c627867118a23124372885d189a1f9c2f485ed0dea48b2123c6710a09041e0838249262d041e6b982471d0500ee052810700750bb652995c085bb0b445d081cf18c1004e009850f09550b46007855f1a390b063ed8758815b02b4048428586020bf45cf428380da130a140c00f1079098e00796c284a30bcc1408283050a3fc211ec00f0426317411e800f002a34746738d1904a233ec526929311d109460078d19001e117c67380151a3a1ecc2ba87c72506263c44285611a36156c68985ed117108f6007821318ba339c00a8d19199a114411e424384c20c3211ec00f1a3e593c68e411d82ae22c4473811c845b044cb2d4223a0ea1db2109c00f0426157c1114213801e084c121823d045a157c0e8800f0f66226422383cf01b6260c44580be8487157c3ab423d83a2003c2af8561190508b6007855f0479088e0e88c7a8427003c2af8014842307a41288d5d23ca1fdc92241e98f5e1fc46ae922d0ffa479a0efc00f07b20f4c67341dd801e090a0ecc00f0fe9074e1e189e4826f1f2c22a95a0823b2fecb32839281b717b485840c78f960f6a060c00f1a0d01ee168800f83be074c00783192de5003e06081dd023a003c40c813707ea18dc03d82ed16a1031643081e68183077406d80c700f6030438f886103b20314590811d03cf0b741f289a681b72d3c0078210818f031c06083192de61c9408e81370332036c4e984a31681036e59e8b4d0e82047409b81990e4a0e42060c66501822d0a063c1dd018e01ec5a840c7801e01ec0ec8be28183003c92b40af88760f843708445067e51dca798a8c80f702bc03d8d01015f0c6406380af026e0c6c21b94010eba03043f589db0446250a063c0c703b2047413181dd164d031e057961f03b202bc06380db1276047206dc4e10db2138c0f383f4818f02bca9480c1023a248c36c81dd023a203c59140c184da0c6c21b88130cc628eca00875d01da1fac38d874505824d7c39488c0815f1c740ec80db042607a44098353015e5bcc0608327018e57f411684a52de6243c0604353842654a434b40db8426036a18cc5550181084e18c800f03d204dc1fa81dd086e003c33295290b42074c2f5850916820f8ca1894790cc6084c40b86c90fb220fc0a38297867e56eca3b829703fa0a8c7124319801e20aa186c30d250507a608e82632a5228540f48211101e1a5a186d4d713110b76ba3832908160b72158d39d19490abe2f487be84e329b41df849284bb10a43dc421183b2036a0ffc26110f902be0578a1481b7074c5f040c1801e1384252821103a6031400781d903fe138c32880c117a2551c06d421183a6003c0ec80af04222f42116c5eb04271ecc48b8d2c8423003c0ff81d303b2138c32880c083ff01ec38e80c5818a003c27084a4818b003c0e981d909e20bb45f140c184262f8203dc00f045900c60d981b50112052a007c1d3001d007e3d78e6e801f158408e800f04fe00c4628801f086e0c9c644880b0c6e01ec22d928f188226e419c83190f6634b463e8989131e264c471892d2b021944226820111e6097c31482b1018a03044958a0d18d501ee644866510ce322c05084ed07ca3102018c07b003e0474007827f006207fc1088c2318a628d4696421183fe18d40188339078609c41c5827103fe18d4018807b003e0474007827f064e097418086e70436084463f8933055d097600f825c84e300c41e1833903fe18d4289834b00f6007c08e800f04fe10dc1938c31137a202c21687b306321c342768989131e2644615882318662214443876b0402309c2268095126623cc1a9825f093d07fe018801f023a003c13f81ff1896314c3d98d2d0ace263c62488850be21ec20ffc1ff006201ec00f811d001e09fc21b832706720f0c138845b08ee0c3431b838b8f6634b4a908989131e04a447388c9110a112c18086e70436546c12d83930bce01f4a99430d98ee031c18086e70436159c37a89ad235245440d695d5023109c60ff8031003e09743d98d2d09da263c63c88852a36159c34f425d991a1944b6041ff806201ec00f811d001e09fc6188c2318521ecc69683c3131e159c44296fb2162309a018c07b003e0474007827f064e199425e81ff0ca200c422d962f251e310c61a870d06021b9c284821b187a24cc3308a248063219c05083e518861c3401841ff80f612f408e800f064e07fc22d928f0aaa30ea0ffc27f0aaa09c2018c031188901ee00f811d001e09fc21b86650a462ba200fc11d001e0c9c245827f0ca2007c6288c8b00f630bc12e96c1188101ee193848b191609fc628954b133a23ac3e6844d260221d41de8c4106720e5410c80e91219007e00781ff003e01ec31a830d023a09fc1c5895318450e2e50d8736861b003c0ff801f00f618d408e8327091609fc62a821119020474007827f064e122c62a8c33135e0c04373821b055f156c37a915080f7) (ReplayFast.packedGroup 6 0x3b6023832106360c8c07684752cea001407d8a550aa21d0a076c04706420b6c18d832301ee101420981eb001205644ac80ed0de907aea44820a82b316bcb0640f786460c6c16d8321008e056407b81f682b311d4002967501f629542a8807a81f7189430e81390ce657640f586e71e2103de04f80ed8aae1d0a023c15907ca03b4023832308ea01ea013c0270472002407d404782b20f8c0f8841708b208cc1748e1b00e24f6c3a386d501ee011c163838e846703b40ac83e307ca07c41728549071e08cc37a8035058e3a040999320846707c40ac8459080a11f41f182e50a920e3c1f2877d058e08ec11940ed8a7e03b40ac81f1080a092c37a838f058e06e4312861d0376008402380f708ea5782163c973035a2242125c8652ae908ce4d98133112105660f8840508b214fc246847b260211dc0ac82330ce21bd41c789731f9a1de411dc06702d108ce22c840508ee0564980848d2b7a07c42bb80ed0466187400281f70e0e05a4a208cfe846703b431781b9080a187420981bb052a0ddc380960d25c606dc3b4853283e3101422c81f108ee03a41f281f1037206ec0468233004201c411cc0272ca64fdc93e4233800a1c1c00480f70a9e54620f8c32106360c8c0f8420b8ef252744ac41f18aae082c002854f039e07c42a0420b8bd21dac00287110a9e1d4a0fbc779295225620f6c41500020dda0efca59046e278a0d5c98f11c61eda0cac19508ea425c0c48f94832b08cc0ca818b1eb1049e3b584f10e1a1d4a08cc43706523c52087c26111e9042600a887081cf06ac10580e7047a158409340e7849610ec11d81df041606ac0ae8555002a1584073826d2a8e27ac4368239071e26640fb84c881cf1584125823b03be06ac0ae8555002a003c0848b6d01ce04640f6810f036a0b1c9c08f7e858f518c1b781f78eee5512087c43b25b61122084c561035608ec0ef820b021d039e2b0843b073a039c29f8109027a07dc0d781b7004249fc96d938106dd092e0ae83b48477057401683b5065606ac00a8871063a0cac0ef815d0aaa1bd401a91e9071e134412594631405077e0d5815d002a02542b088710dea00d401b811723d2077c8db800f08ca0dac1e4872c845b128c10ac1d10d3d082e0ae839d006205741ce8161124a023c1a741ab864e10dc0ae847708b6028400a856110cd05762b080d281df12ac10d872c81a7034c0ae8127002a03bca09823d04fe01eca9881aa824f0054aa3886700f6084c2d486f305a219346a3847e81df057407780d30aaa0e7400a8215047a082c21b80950112023c2bc85d7034206b4116857f024d08b624f89eb0b55085613680e9121a0b9c22e83e88417057407780d30aaa0054a45823d04fe01ec11688670cc6156c1de8015006a082c8a08215008a08dc08c81b101ae150c2f392a70f8e201c4bd925f04761ca418684930d261cda11dc97912f622c492f8bfb0e3a1b9438586930dd508b6a45815d01de034c2aa801504fe01ec6f9886708d6198c428855b006a082c09986b7071e08b429e836e845b08b47c08fc1097608ec180821b092508ee25e870d09d908b611d916d099614f48b8420b806a07e6a4a87a721f208ec7b741ab90ce198c953415d81de00541f2887102ba06aca4585f2835705741f280ef002a21c41ce80950af2068437a80352b6a19ec8db8585041607e4007415d87ca0f8407780d3073a4f6c0878579034237b497895b501d21b6ca7b410fa9160054438810f2a8e03043f392491fa609548e3410f802a21c400791b70ab600d2077c555002a00b418e832707c221c407781ad021e4f6c1138229001257642ad8679095a160a087c327005a0f8407781ab063a155408740ef864e00b41f0831d0aaa03bc0cf959b021f005443882f3022a156c08786f5006a40b4856917d20e606f425d85a9094615042718427058e25fa077c02d022e5b12069c555073a08b40d081a502ba12fc2ad856101de034c96d86f50c25034e00a81a1124a05740b080d303ee058c4ee82b50d6a26d421b83e883ef10ec0fb8209297e5a9a25fc39d045a24940d08163002a00b4195831d064e08244d788710ab61bd4135422d845a0e742fe81b10c6212fc0a546318bfa1e62309c613071d03be25f853f01dd160e264838e856f14d4318422d873a025404485790bae4ae401681130b06023c044931b024e100411682b6806317f401846d98db207443ab443d884e54ea132c43d067e209443783df2c31003e0078264805b003c0164015801e0052112c00f0449136e00784da8b8b003c2e24193801e064a3f8c00f14ad07c600781f0806b003c01a47ed801e5aca3f5c00f1c6d1f6e0078d348fb3003ca4944bb801e12ea3dfc00f17cd1ee600789c68f53003c5c747a5801e2dca3c0c00f192d1dd60078bec8edf003c66e476b801e2f0a3acc00f1a7d1d5e0078c848ea7003c5d945f7801e17da3a8c00f19911d160078c4e8e6f003c682472d801e33ea394c00f1a1d1c960078cb88e3b003c63d470b801e34c2379c00f1a311bae0078d388dcb003c69d46d9801e3472360c00f1a291a7e0078d1a8d2f003c64f4667801e33ca332c00f16fd19460078bf08c9b003c6734649801e33da31cc00f19f118de0078c028c6b003c5fa462d801e3022308c00f180917c60078bdc8bd7003c60345e9801e2d822eec00f1945))))) (q (q (q (ReplayFast.packedGroup 6 0x9d45e685bf0c0e087459d85570aa2304c60a80d10e6617b438695630206408a0fac1f5182216fc2af81db16750a560ed8c1083eb09d45e685bf032a306c14a8c1503ea197498480970a961ce460e8c0d0e1a16fcb418991110e29d4609860929a907d613a8bcd052a065460f82d30e66306c60a8c1d0e1a18ec0fa83e5042e47bc1e48c0e83eb30742df8c0d14e607d2169cc1f183616fc40884390052223c3218bad0d661cc42958c0f0d161bec37e87e50f9a3cbc9298741181611643ad865b2bae598a14ac5510b7d09d60ea8b3b043b157c2df41f5a9a2305a0cac55d0b7d064e83880f5204d05c60e78c1d0e1a3052049c171032a024c18d82650017002c19181cf01821d5a005c00b06460c842d0400b864604e423980ed00160c8445180eb08621c3c3a18275061a064c1e4801f0dce2074478898e81d7073c3ab40c18946203c287409382e2065416980838106024c06080ed064604e4239881100160f4c13a83588183024c04180ed06360f4c47686508127020c19183210b42024c190874281270c8c09c881108e603b4005831b04ea07d4060800b01da2044191813908e609d418d86f501d6024c1958f6b01fe3fc2075c32302721bd422c80ed08e6204410e80eb05130084046815f0f2508760dc83fd075a08720fac3230272002c076881108e609d418d80c106460c8418d83a301a10306373832b2231020e19183210b424d6c373831b064603b409c831d10ae0c8413280830fce03048f386f503ea13dc80841f5816202d42a7854081070c6c191800b01da04e4190831d0dce099423981f5064e0e3c37a808322323e74a20900d01ea0a2482e91e1052a3d0a193d2b90c06153c1d880d101d6244a0fac26502720c9c37a860303ea0d660e7850e83eb04e442b828108b210a40e786570e8a0ce44b3825f0cbe12e431481f48657073c2df82030a1d0c9e0e785bf1712143a18ec3c9061b073c3a242d383aa06560b88321032a0c3416983dd26990b4e0ca832101da002c1698439102209d41e98664861b05c40ca8321063617a4191876b01da002c27881df08e60b4c451880f07ba199413a934c85ab13c44a0850885a70f243d441df864603b422c95a700f5065619181df032a11cc03d419586420c6c2f481df0cca0c8c3b582d3032a03b40058321063617a40ef86650406446c191845908f617a4101876b10ae20941c88b8923761aac37a86ef2bde1b44a1f888083bf0c84191876b01da002c21a82d528ee0df43d7830d0dce255c42b81de861b03b421a845908f60c8418d85e909e210c400580ed05aa0df43d78195086a51dc3d483230ed60bcc40e898f1322221444388670dce200c3b682e58f8e1f4416dc73905b50b5619082d5028e4d3216dc78d03310b561908876858f4d846a2419586420c6c2f483230ed6002c38380f70e1e06542784275888a51da0efc3912a2a1ea20cac439260a1dac780866507462e22076c32308ea01ec19083e50e85002e1918321063611641798001001611d4237887302721dac0ca800501da565c35b95b906c6002416a82d704ea1afc16340ed8bd20804b9884f101da14220cac70703bd002e191831b0016565ca638195027211cc16d924b2d621f6a16dc1950636002ca4c94a926fe565c1c482db12b5065618d800b298e565c191832103be0652169c80f09e1077e2f4876b01ee1c3c27884391091065600583210cca0c6ca639499296252a4acb80010712584c169819523de42cc1ab924e832b000c1798473032a0eac0d7934c80170c84005850903be0c8400584f106461dac18d85e904020bcc076c70f292e264446a88872dc61d4c3b986e90a9e2ea2005c1df001610d4000832306420c6c0768e11008a261c33c86bb26b6168406897190196073c37085bf0eae4e5c38783891bb25102076c32303be002c190831b01da3f3410082f326b616840e785bf0eae1c3cad8895b0a82499c77a86bb09a503b621a831b1f9a0004100845905e60b540768367083a0da40e785bf0eae56c4b07854084cb073c2df41f7839e15020efcf01001710d418d83230642116438395b906b211ec0058857104e099400281df0ed617a43f8839113f235120efd6d32b721adc000935b035e06dc11b85c90a0e4a8a005c459086a11ec1ac831b2b72002400596d30d6e1c1c0008323114a07dcad4841905ca4d6c0d7800503be197c234885110cd0b96191831b05e60c84100870705ca1ccc28484f10a9e2ea4374823a85cb17043b58759094602c49bc9496858f116445281f708320bc433a939684975174acb94a929320e220b8c4e304720cb425e83270f0200543b7870f05e625044c8888702e21ce4ad74171847200543b7832d097a138c1938781058e25044c888d5131e22144c488e708da092c3878005086200b421a82f305ca0c343a8833f28ae0d6c12f87af02e208043c381cd028e1dd2186c6e70e1e00142188435089a0f249d887c710060f9c3d785e706b60cdc1cb814d029e49ac3ba42e5802a219a163c24b047200543b784e3065a12f41938781005a10d410b847b0ea2116c1c5968f1281092e2718239005a0f94adb423ba4c2525a11cc2630f4908ce43194d0841717bc3aa41f78cf257b20f8c68720f22b420f5c84b016231e20accc150e1e31da07dcc1b141631d207bca55111e1d4c2f487110ed5) (q (ReplayFast.packedGroup 6 0xa4c1d7804d0cc24b82026c0f308b60cec1488167005a10d419080df03ba124c049821b05e609d440585c1086209841e488cd066e112c00a84a305260ebc37587d119fa37ccb03872f0099007e100801e867708b407981dd0926116c4498759094610cc148816706ce4a3c18c833925061ecc4c788e308090a4607885a081e708b414884bd01261164079429186760a4406c816685230f3c13a80e70b8210c413080150aaa0b0c3ed95671322235414880b709450f3e07382f50b810cee0ee849307b60cec09c816701ce170429488dd133e54f219dc867002a16820eec5a104ea128c31f83cf045a115c1b385c10862077425e8451039a18441e88319005a11dc0798401198a0cec37582c30ace54742f6841887a3128c0e68611045a077425e845104ea0f3c22b8367002a0cfc21a8293075e0f44383804d828e19141bb95f30e02013429943d1845a115c92c82f3086a09d425181dd097a0f3c1b385c104c210c4a4b899111aa0a341008448879f08b41f183bb8c220734251427f82fe3d6213cc67d137d094e37383d3100509362af81dc83c715ac11241dd877609340f187c70d8a09e428786391a8a266c92f81dd07a209fc129822483bb15b40ee427983ba15b41dd824d03c61f1c13c85411a4e0f3a13cc24d2c12077422c874f04f10f9e0e6857484f3262492e83bb03c61f1c13c8d4506a509e60ee8761077609340f187c70d8a263c471898924ba10b43d98d450aea105410183fb04f10f4634b95670ccd07761dd86c5002a07721ddc32107a2028429083d103c6510c190824d0d8a0e9cb5e801508060eeca4c867b275a1aac0e683e687a3078c190883f07a20e9c3464403818205c21e8c1e3064220fc3e943bf877e1a5a126c4450d8a0054324824d086e1754101875703c6100c0e685eb002a0ecc1d3864907a642dc0e3813f208a293c047814507a1100e126840308b20c84aa94445849a10dc00a87570d8a19240f18321295252c4a4c83d1088a3dfa1e8c3b3074e06bc2f583d10d0d093600a8757064251e4126444587c609360e685ea83c7157c126801503c60f8c217c5eb083707343ab44198f66229c40f43a18c860052129d28304a5078e12683a103c610641f1856d05a5106619086c507c62064433841b08310eee2f994a906df0dbca5082310775106e40c968483c70e8412683e30d8a0c8422e8813083611c442d81e3039a1944308880f0f7d106e1d0824d07c61b141908921288610660e682250ca218443df88832dc90e862af83a0876b12449c143a187420ed422e832119d611f21dac3a10d8a0304a2181708743206420c87612802219a0f1c26d076a106c4a1821f07420d140f182e888331584251424d864209343e94415880a14842c08352880b1fb43d643fd84060c2c217424d86420934050425184a257d21f3c6510bd61efc3908610877f1924387831884a70734287424d8abe0f9a122c3bf048a44341299136848b093412291b087cf0c8422e8783280203ca1dfd18f23c2092488d43b588ba548a1d8c0df065d02d605a8753016e142205ac0b5016215020f5c27b03d619fa1d1c3a3108d0eb60c4817f21010eae7ad81771ec90ac605982b1016231621d1c9ab009649921cec64126cd02ce05980b502e10e4e406880b07250dbe366915886d74b6c737436781be4a420cdc19b076d0d8e24c91d486b7117c53f42098b6a16dc87540df8abe037a0a4c43b0412052218ed3f32759037e18e80de864f0c7492b4323888e1144255431d8abe039a149c433058618ec40587db0b82525c13080b71326144414942d3839a0892162c1d704490b0e63a82c3039e059a161c55f09490aa62af84a284eb00543ac4167969a1dac0b38bc90c820c8a0b3c2d3033209d459a876b266a059c5d6802917221ebc1618b6305521eda161d3350ed6025c5e5880d04ea2cd45d68b91063a0b4c0cc81670856510c5ba83bf116a0b0c3c882c50a150c8e31f831d05a6066413a8b350ed6059c5398bcb0cba578218ec2d303324cd40b3876b10ba218c5e58d4717910b4e13a8b350ed64cd40b3865903d218045e482d30ce621745e5963b25062e444c4816324ba590c6a242d38c821daa14ac65d0d1107a632c86011139035643180d482cf4ccc5a68167063a1dac18c81cd14922cd20b3c295173e0c740b3899b24be0b4c3b5802917920c643f38b4d039a49c459a83e5028e181c0f481b70366523c2d54295973e0c7418c84351aa20a520b3c2d317960c6421a84552ab254f46a2819917221f1c19f83df129e1c54011961906f2047c0b38935000206ec5318674863b2e7c1698bcb06320c741918d450f8e1f345c8871502c60a52191c76b063a53444cd925f0f5e1dac431832317910c763d782d317961dac0cc831d10c65cbc1938bc8863b1ebc18c8217063a0b4c5c88bcb2a7a0c9e4cd925f064749c45a6431d8f822f22169c31926662e7c3b5854b052b2cd413ac1cd1699087618a830b263107d60fa931906061e020fac2fb061e12aa0cac6bd2ae5064e2ea80150bd105c62df81f5043a2cec0b88c1f10ba0a520b8c195183609d460b82d30af616fc3208659043a2cec37385570aa200dc37a80d10e6605c4001851f03250b4e2df821d16760b4c0fa4275843a2cec0fa85bf04ea3074169c863052909d622a9559133e221c0ca8c1b1032) (ReplayFast.packedGroup 6 0xc34a0a82870652003a023c047009f039c00f4047827210dc194847911fe55d4140826305fe0c343e68190803f14245ce8743009e1ea4226801f09e203cc21c807b10ae0e443f88d45133a23ac06487a50126116494784770cca0ef4215833912ce27941ca839704be066410c814d05ce011c2a240c9973a007c2788743009e03cc03d885707220a1c3d4407b887203243b087a9050e0e4422d95d700f503263d2809329c1007e02787a9089a1d0c5ce8509101610cc00f83c901920f94332963b0f660e4422d80dd0f4a024ca2185e9101e080c0b3810f10fe066206ed63b07220ce4405825d0bd258bc1799283025a2622064c7a90792028404981df0436032433295d708b61fc48fb40c98142024c405963b04ba0e4499f85e8803f1424219863f009e1ea43a18b9d003e216c1c887f12c7254f4332899b133a10d41f286df24be23ac3d2881f0f5e051c1bd833712a1007e28484331032202c02787a9089a1d0c5ce800f10ce116c00f83bd07ca11d4238866506721ecc941880f2c5a26244c785e90252239c47988e3110a293412f835d0f62094c0cc82010bce1f1c3148661056623ec428839b124e57ac1aa401f973a2064433845b001e1424219804f0f5211343a180c908ee0bcc04980dd0cca11341e4821b0dce007c46c88e7025a1cd41fd87c70fa20b6c165401f886618fc463898904b2007c40f412d84360f2447389e905ca53ea06ec45b08ee024c15e800f0866202c3d4833907861ecc941962d131206ac0948131025a239ca6b8a4d04ce09a40cc94590cc2070432740c9801e20644058437086a11cc2f4866505aa1c3c19c83c30f66263c4ca88fd11c6365c95e404f8e862e7428483e308ae013c15e9301012617a492c80a108ee1994200843909e20814407800e809f2e7422b874307c6142402785e90192059c06d84f101ba100421a86650f6608b4102c45707c6216c94183911312351c92e81991a8a049e0b194ac81bb2e743a183e308ae013c064816708f61e6ca3c40db887255a2064c3e30ec217a4198925907fa1992027c7a508a22e743a183e30a121ee421b94790652003c1218d8109e2202c21980c9009e0cdc19f866525060f4c3d9962d1312263c0948131025a22c447988e3110a093c133826906ba1ec41298199040a16cc3e787c90b721c5c0e580dd0d1d013e3a18b9d07c636042788457086e11eca3c83291146003c6628199053e0a6420e826f009e19940a38214809f1d0c5ce83e30a124a0c1e987b3131e221406d8ba9027e0a240468145009d03261f18d8109e210dca3c8329001e1b9c0028127019219941e987b31d4a592c75840c98e0e105c0dc8625037610dca3c832907c6115c23d86c90b5a032441f80212b2a057c6e181c7112d090e21b94790652003c37382f30f4a0e443a0852c845b09ec33283d323ea20ba10ac43514b9079e26d86c083cb1d1410d84e2818b109c2189318809b003c02680f3030e0314112871f03c903160c380f3001e08540f380c50e4603ca0f3c72304ca079c11680d301e2034443084392d560c241958fee845b079c07880d101a61c8c430843901265aac132832b1b1e073c3a2825d0a1d079e078872310c2079cb0e83e5014203440698093039e1d1406c821b07923f64aea8ffa842b003c07981870e3e1c8a0eec7450f9a15d2069c0f101a5061e07580f282bb0f9436f8329028e5164a0a4119a27609547bb410784da116421b832904020acc18f811906e65a2452989db29fe00ec083841d06920d52079c0f309e2158400740f3809a003c00a934d01e621840f380150e3e4d342f4815d0d5a0f9406880b5002a1ea43d2821b1b021fc41e48ffb1a5240420aec0150bd21c7c21c88610f52199421480b50406191caee882d0e0e1ebcac088e511aa3384b0e87a481e7005468140d3816602d42e6404d82ea1d0c00a841a801f0eec2d081dd0926057418c8339005a09d42518433001e03cc405804d030e118422682e904be23cc8f8404d809a12f406981dd0926057418c8275094610cc405824282bb01341f2822c801f003c3ae8186821f0ce447a87b704be047446f40878fb60d42007c087001e0c649b685cb07b609d400a81dd0926219c9a387c50f9a4952007c04d010e05741ed801503ba124c1f28867268e0cbc007887a810f12f439c804d03ba124c08787c7107e085418c83e5001e086c1d88086842b0d2c016804d03ba124c1f482712c5e1702087c21503ba124c25e804d002a21c413a83e506321ecc21683390896202c1de815d0b821fb408742158cc6213422d821481a7034c2e04215897a03cc0ee8493001e086c1d8915881e70854079869e842b077410a81870432124c49986eb02ae0a4a10ac1dd009a061c10a8493089a086400a83bd05521f1c16083e506320ce41ca88e924be0a42160c187002a3422148c29104e90aa633082c125f24f6c230884d25fa1794438847105c60f94314421584321bac10a829384ea01341de81dd09261f4407983990d3e23a41f2925f05230c6494184a2842b07740ab8492830f0f6c13a804d03ba124c11683e5063258ec251404d8946013410a40f383a20aa2026c33b0522059c01681dd0642061c0ee84930676024c1488167043600b407983c908b6037c2e08261089610d419082750862202c00a82f31026392c46683370946))) (q (ReplayFast.packedGroup 6 0x1cb498c84ab01de0bd45fe825b118e23642948a2101ae1ce42b0826710e209f2055c0a7003e025400a83bd00fa111c13480ab2cde032c0e887448197086c06540ab802a1e043b78423015610f41378713001e15b427640cb88ce24144658bfd04b5029e39180f102520ef400d83e5014e0c2418b82ff0d2e003c0268781085a1ecc057898f11c62214b45824910061f343e8835310fe1c92057c01b0d2e4a0c0b840a787ca006c07880cb05b6029c171801b293202bc7f740a781e20f9400d949901960b6c09480ed012637b410d82e51fda03d405342e581e20b8ea20856501a1032e1f280ca85b70f9400d9499003e003c09c847506561b9c9e7910a85ab13142fb42d1898a125a165c4c509690b0626284b0856713541c742a98bea0e3a150c4cf071d0a66266838e8413131c1c7415d8412057209ec84b027903ce1ef80f2852f0eb41d540f78e0e03da0cdc45f033501ee03d8722850b0bfc14242938a020a92148c2d1174107b620381ec83230644b86428988a61fa2143c4510e69046e42c811a84eb1abc1b242718b5613ec0db426f83ea1c3ca9d4269860e0bf43c04267865e037c199426391022234aee83f484bb2e1c0e88b4084ab2d440e88ba2849f073c62f4243839e3162120d28f086a051c1f284090a6d08e600f928f26b508b60e687450a1e07741e08574845713e42db85b521a1082610490e50b7a48b2113d0cb09f216e48d2420584da10dc22c841c82bb438c90985b9243d03ae2d18504810302041c740d392ea03aa012c26501e200940ae872301d607dc4ba80d283d7138c17e85a8827b07ac65b4131826204f20e1c313038507c69a981d783ae077e0e68b4283870c5c17f8cce82574adc339812b28cd07060db8acf0449048e0918125025b06c409641ab802a00920c8c3a10c8600920c3c06d0a6a0e7426140a5814a1dba0adc0c703310216042838e804b1d0c00f815b02ba098c5ce8d81004a0a040a1845724b2036c198414380f60be440c830d009a1d0491c899f110e4eec0a1838f0a9e07da0aec3e50e45056e00f82bd173a0f9406941378caa04da069c0932e16098a065c01b0655020e0418330814f024c00d82bd0662156404982bd1aea006c19880a7003e52649e9944106563f5c057c55301a5029e04982bd1aea006c198879b003e10d41f282bd27a611443b0801b039e085cac1815b08f637b40c383930812583403d830d13b20984294843103ca236c82783852071011674e80ae8003000402282a1019606ec053867482b7206421c9431009905562bd940282a7181c11241458c0e48ea0a1c711123504f659f80b3187504c622095e6825b298411241278d0e06040f841079fb63f542db8fdc81bb07445a740cdae9612b2055c63f09c5029605280ab019354a400740ab81561dd400d880f0f0102ae0e684e2814b138cadb80a5071608e4271928313124974a9e875108ae0d2c01683e328f210046a38d45024e1382052c4e303a212aa03dc0f104ca006c3a1404787a6192201cc6e707a6463200dc0e7003e10dc05586e700f651e4049801b14de0a0200dc0e7003e00941ac83d301561b9c03d83e313a610dca3c8093014a036422b83170ec2011c42b87570f6610b46dc81f70192006c39c873d0e3600e2064d05f2c96417201cc663085a1ecc4058451003e036437383170ec20f4c39c873f10a227241ad87c71102094c32a897912f622c446c88e124be072c49e814d02a6055430783f70a9e129c3d088f306ba1bd48e58267007101ee073801f015602940128047086e0c3403d82630a461d841ac83d30502219c0ee8d45133a267c4428887115502ae05280e7003e00941ac83d3008e10dc007832911fe2184a3c8281030e0c340ee8d450cae1ecc216899b2d82238413181072d15029607381cf003d006e00f86e70ec20d641e9801b0b2602942a191e2814b4ef437a9653051202ac05282b928ca1854378407b857a039c00f86e7062e086c1e482870502011c22d83830ec2039c00f8025086e09ec331963f00f611d48a889270dea505ca0c92ef1376272c357826f0a9e18242d58145019901ee331885708b61d84096402581ce007c023827b07ca21d40128263061a086c06e800f00f60a0422d88570cc658fc064412d838603aa06ec0e7003e21d413182ff004a0574186407b90ea039c00f8263004a0a1c1864025804a057c1f2879f00d6557a012c0e7003e21d41f28047086e01ec012947901e6024c194816302b6003c44092e9050216b40968023068e20fc14b8143027a16940dd875e804b039c00f8875044e0f94023843704c60c3410d813103220a0422d885b01ba003c44086e707921f448ae9165209e392cb0386d11be64c54012419181ce007c43a826305fe0c3403d923902ba003a098c0e7003e21d406c826280f7268445b80e7003e21d41f28047086e01eca3c809301e605340b1888101b21144120412d803e1b9c11583b326161a1433c868303fa0a043e58741248103ce19f8457077101ee073887507ca011c113807b08b6216c947809301ba22040078227133a23ac09486e701e504a6186801e81e7086c1e487d122ba33f44a8833706390376073801f08b64a3c049804710b6003c42b83e504f61984186821b01930f2432780ea80f7039c00f8875044e0f9403d80e70502007a03dc26305fe) (q (ReplayFast.packedGroup 6 0x442c2d887f90ffe44448819411012a525202ac05501df139c883405580fa01fc8848055220a03fc07785b7216a4b44279949481df01640ba807f221203bc160419b80fe442416a8937264a0b2c36186c722164f5488740ff82ea01fc07f9108822f01fc257807d092a1414368910927961bbc8888d79122224e40cd405580fe12bc03e84950a0a05d488481171216244499289392766444c36880550dde4bbc888819b85aa1ff42d885b7220637cc0c2c3a92169015603f84af00fa12542829109264a4ecc88986d100b21dfc3c5910f221a1b1c35086f9059616c42db90b525a243cc0f9823f00aa440c3ce92ec822f01fc257807d092a14148848d79222205d408a807f22124f2c07fd1130b6a4ecc077c91d12720b5203fd11501fe13fc7b4811700fe03c4077910b04ae440ca4a84e5220e19c4373800f0aca089430181a5110242d407c85bd2086382c889411781fe156c0c2801e81ff03bc5fe910a81df03bc7b48503022a1bd2077c185022e441c27e95c5220a48cc7f780ff01de007a0c2c6712229045e27581158f2a4452088c2a9021702147dc40df84f24eb206dc55f0059034e24080d3239e16f48ee40d38b6e0d8a012c025065a157400f40258aa60092062c20f0e3900962ae80932a520ca406280df01660cb43a1826505020094130880d06b210a453288cf29ae0c3422b83e301b6034a06fc55d065207541128025065503162ae81f6815b1c4451b407597fa201a022c45d008900b606f802d065a01d419283cd064607bc00a86d9018a559c3898991132a23544458a5f0956079c670408f83a205c203ac56d005900d6271874507de1c72016c0df05e600b40498015001e1b640f7870f006a159c1e695cb2acd00d6007870f006a08ec3b985a912e2111c1eb405d8e1e08ea016c02d002a037c15e8267086a01741f281470fba07b437a8075067e50c46a8960d2b7614dc11088670f76023c96881fa811f0cfc21a802312b2066c42094570e06162203ac2bd04ce00b402e83e5028e1f7437a81ed01be10d4b83801528b201d405688670af617f43308907138214dc0858111011e15e416684110c325baa056c0df005a5c1c0a380ad1ece1e1c08581112b7e15e2056c0df005a051c00a8fcd022e06bc11b81852be60e241b487db022a3bd4269407587ca2bd43cb803f09ad017615e8267001e00b406f807500ba11d405687eb02da1b9c87694cd0486431a056c015015a155400787db0e66192a056c2bd299a1bd41b882250fb61ccc8c081cd03c9017615e8075001e005406f821300ba533437a80ad09423f3427d87db0345017606f802d001e0af41338075042610d4b8389af0fb20af4007801501be0684100805d0dce457425d8a8b03c906863ec8f670216506cb6486e7038e4362056c57b01be00b413384352e0e01d400a94cd0dea17ec0d0845b0cc250643e196f90d620fb4355973b08221f6cb9b810b022202b2109c2bd0fd605b43ec8213299a4304121c1e50436073431a421382da1fac3ec86e721b101d60168267086a037c2d683df08ae5c1c109824300ea50e41a694230c160926282861280eb00b413380df086a0f7cb838213048601d42d6946326724b449ef860b0a0a00d4a61889f0d2a18da121c267005a0f7c00a821710ce19843ef86c884270cfc7e6947328ed0686049832d002a037c109842f035a0682109c3e70c5906b6219843102e106860078741002a15543ed8e270e75025604a8557025104ae43184390c8604aa094c1ad0342025405581a707ca04a410981e90cb20f8c121839b0dee4dd493242438af604a2109d309052a14f430b8482825302542af80ab02521bd404a81a1035a1e141fa821308ea2174521869517fa05748d489992cda17fa117d40b02cd084e0d68771012902360dd81b901190596244884e819b010406641298aba0252055c0ab0aae0252055c165025201b404d8041012a06b40d38641117a16ac30f857b0f5e19cc055888c837b076c121412982ca02540d081ad034e190410984b30b4e16ac446861f0f5e19cc055c2a5025202540d683bd0d2a04dc0de81db039e090c6318bfd1ad2216416e80ab18be18ec5d241bd877a059434a8137025202540d081ad034e007412a8d6910b2059ca0594c3214e439490088090076055c4bd902104ba497c0de851907c208bc5a74213812a19040b28129034206b40d38041019a13ec2568edf031e187c31382130ce508f62dc8fe4842722345fe815d0a9a09e20f5c041031f19040c741658abe0252094c551012902ae0ed8317049d029e0e1828516d5025605383e3015602545ce40ab814e0f8c0558b9c819709e4a2440ab802a023c07880a707c60f840d081ad034e02ac0b287b52626032c148864d0b5211fc941865708aa2624076d25d0cee20e2065cbfd002a00b406590ed236e07440e381eb149e41ca065c3b5025102ae05383e1005a005404780f107c6068409f8579042608f4148864d0de616a422e8a4f1a8e0724065874d08fd029e053801f0156006c04a81a101de158407641298b5615ec9fc84fa81df158437a40ed806a00542aa810d0e661f6cae740ab814e007c07380aa819700d406540ab87d2029c00f80ab011e02540d08bfd01da513c52740ed802a1584065c6f510e241cc0e390ec8157029c00f8015012a0ef403e8ded0156) (ReplayFast.packedGroup 6 0x262447383c30f6629341af871d10fe003c05a85f1031a1ec205ac04d00a6020c4c788e300161d14048850f00361edc0b8409380a6002c3a2804d2d1e020a048c2bd01265c2c22c928f0be20ef421a804d00a6020c4c8888711aa263c442898911ce4974005874504720414226953d0aea204c9f49547001e05c4373870f06161db439c80910f8e1f443c6871c8123072400283970732200c1fd833704321ebc146841d05d60804b0a80e50281014e02682bd01261164005874507e20fcc20f842d035a11dc287801b077a17c411c81052a8e02442ba404d857a024c3ab800b091607742ba8015003e06ac2878439009a1d0c03d8d450036266c4688053051e565ca6388490a81020e041817126020ef400d85f100161d1405a88ff0aea077422781052a7a195c4ce89a111d622dc1cc81cb0432121205ac08302e2510c40c88670036551c3a14083857a024c22c8083001e36d42a089770a1e4a3c2f8855510ed020e15e809308b2020c2f8928f0a1e1ecc00587450786113440582bd0126116410187b7021e237c38e925d10fe54f42ba408382ea0af404984590016020c05a885b032902d6005822c8107002c3a283cb10ee10d4139857503ba559ca9e8541133a22142b38075855201d2005c00b002a007c08b843900f61d0c43b827b010651e2005c0b509c6093443b800a816b002c0ea8757016a003c00f830108ae05bc2a0870d0306143c216968302f2263c4c88575110a221c33187b30dce088c1294183805a49620b7c555003d002e00585f082771c3c46789890faa3d1c40e400b8eae02d4007801b02e21c3c09d801f02de002c198416f816a003c00d81710e1e04ec22b8239018104ee00d817107c600b41268f1d0496014c28740b58ac2007c05a827b00f502d601284570472143c0b88553003e150405a95670e26264446a8a5a822f009436541158aa61502086c561003d041e6598209243504160a7874481e31b9c1808f2481d70094016945b0125021e04385550449021e0d2874280e72a5c0f1800e80e318b4549855f1671014e185805280df218421c847880a7080c0294065a7ba58a2031c06300ca16e42de906680cb257c81d4063a0d641bc2db903e8087010c83190670b2a41b2021c04320c232cc834404384120a6483240118022040c07e8105011615742a8855701e21bd45fe8f4d05da3f7a008c0430206041404582f300ca03c409d865b0aba154408080710dea2ff40088073204204d429f810c802304ec01d935126d2004406896891ae606c411b845907ca10dc98a8205121218a4ab085da8087040c082808b01e2018c037804300e254fc2ae80738dea2ff479e40718aae022a021c0430aa24d42037c08b00c6155c08180fd020a022c17980f12a7e3ccc037937b0dea0a941f285690f16021c068406f97fa3d32031c063020603f4082808b00ca03c4320806f00da3524799849b1a96294c2b185270a5e068c34a826280df01940458641052a040c07e810500e21f9c037807300d2126c7a485b51ea101ce078810714a615a42b186f517fa0572038c1612e7101be04580f105e60fd413188812bf6028422c8095059e3ccc3958a5280c7040c082808b00ca03c4033807100de01cc0da811500c63cdc07594a704623cd2075cf391e7a0a6407587f91e8104562a88a5281ff03fc810810da03a082480c40ff81fe405c2ca901a81ff0a64659901481df1bdc10840a5a4ca5c14543408b81161c8a048c1dd058d019603286070117006c1848264810f5d1c21b840b137501fe0ed824e80cb03c43038b9c80c704140818f3a80b302941ff405586260c5c1848ca880a701fc88480511ed2014c26c82a10566442c88391050da6045464d405380a601447b4807f2212065c02a405380a23da40298059208614fc883405580fe4424032911300c6442c02a80511ed20b5449b9325276603ba032d11500ca018c88584f3220e01447b491050f2a045a032c06309ce442a031c05100fe442437187ff0fe6440c88981a100fe44243fc9111222a01540cd910680a301fc88480ff0a02442ca3580ff00fe442404a80510ac615c41128065210a0dd4031406581fe02540288563044a01fc0c6910880a303fc04a84e900fe4424028808b002a159c2b9810d022608940c1818d216a421408f9423259a02441d48621138a021a028c0ff012a01441128501221601fc88480650fe6444c1d4806280cb0254028822500fe44249618063830642d2028c51301fe140488584e9220e1b0c0b7890b264a01440c282cb00c6019485a83a521e5061603f91090b6a16dc0c2911280a303fc274910700fe442402885b10b6e4d2c85a4051803e03fc2b281390a02442c27491070d86220416580510b5e4b120b7c0ff0a02442c27a91050d3a0b4207fc07f221203fc883829902dd068e32c92e081ff03fc0b7d10b0526445207fc06d01fe130c32f807f221228146599105070251a207fc07f22121b4c36e910b0fe6444a02ac5b100fe0154884910b0fe6444c3ff9103034617bc34a80ff044a1284322816f216a16dc274910682df01a41d4816f25ca130202ac07f22121a542808054834b1544112405580aa01fc88485ef044a153c34a405583463da403f910900aa1a520d1c07f221216c488587f30ff21ffc889911122065044a4a41a199d2525207fc07f2212)))) (q (q (ReplayFast.packedGroup 6 0x17e200806080a703dc39980068067007c01986410c0a16642c385972dd100ce00f80010c820a5401985a301e60d9413a80ee8067007c32082950066000421a837706fa07041a183410b1a07ac274816503324e3c0ad877b0366034c112818b030241fa019c0f325b500960129356800310d400f83df067e00042ab81788003007c2ab801f042e218c92c8025067e10d401b807b00021ccc52a81830006014c16c94628003007c10b925900f600dc04685b1000200940b3885d10c60bcc19f845707be10d41a5827b143e502c05480cf02f61074778829f0536393c06087af006650e401189d90ba2184a019c25f02ce0b84a488177225248248fd901920ca1a8c01982070d8e017a0bbc17720523fd480e8fdf0d8e1aa402fc05f096d05de28d8b4717722edc5b79271037e1d041448988819f518c02940a9803e496410b8001067e0f7c21a94770546033c0c28002811b0cfc1ef8435011a05e4054408d82fe0f7c00f9259042e023430281c0811b0f7c21a9477067e00fcb0680cf03720234a1194830f3d02a692c801f042e05fc05483df086a51dc000802502ce218c19f817703060a8c067940b018206166f38ec11b4a146c15541838306007a0bfc01f042e218c92c8025067e0f7c21a80f300f605dc0bc817f03071ccc52a80c082ff05dc03d8037004a059c19f845707be10d4a05817b083a0a7c727859b0c2654fc902806b0f3d05ee76d8ec1041257147768dcf1ae105e696d9722818319c406041779332014a079c557003d02a601285ac80032174012833f08ae0f7c21a8a5301a25a24b1180010042169450f92ff042a0de405486750b5a03cc77885a30c36188c01b8375048e518c01185d904f200aa0b7c22b044d029e053831502cd05962bd84f528a1041e10e800e8183059408380c1053247f20b2d2032452165490a415782ae045e08b816682b314ecb8d4117803a1c3408b8b4e82af076c0de807f0e1a0b720a1c1cf0169050601b8186827707340b841398f66064a08ec1cf1849045e0e88290822b05fc874410fa1723d8411a90c2820b1f2caac94e9100103ee41294ba81cb039407d829914123eea07dcfb309b24852078c65927b61c1424140e59f8248a4150921a81b33f3c91295c5242103260648fbb1f5632cc7e040c98192480c26c9206819357a41599228818b03147d98fbb04123eaa062c0c524060a848fe40c58566571490a40c1820e481a05dc3c50f9a2e5a05ac0fb02e21c440ac40a3814606240bb8f62814709fc83e409382ca2132048c425084605c2041d35303bd01ee01286f480a71e7c9fe8022809b0c9c5ce4035a8161a54403402d802a007a005c00b02e2013407380528017002c5ce800b0b5201ec2878307005a06ac01a827b0ac21554436807d8e661f6c8de40538016495a01ac00b173a1584005807b0a1e2e7401a84e30356342201ac00b00f6143c01a874500a60f8492b405380f6143c0d58053005a002c2d482f710e259e2029c00b0b520f6400585a9002a014c3ab407b80f6003c2b0804c80f7013400585a9002a265c3ab404d809a007a01ac03500161d5c00a801f03b616a2029c3f9022900d601a800f0aa6002c2d483c5088615047138713060e10f2026c00b0e4500d600585a9078a1c3c00585a9061e1d8440c880b0886108c2a384ef087a2404481860d0c76389c46c88d124be207401a804d09c61a6413087d5059200cc479817b0d4e028c19e873d0e7e1b3c44a81d90175013600585a9088613bc480925d009a002c2d4844309de2404473876100a6514c38e81572cf5014e3b0800b0b8a05ba01ac00b0b52086c271870f088613bc480925d061e10f43068035009b1ce441d875d0ae900d601a83fb04be002c2d4821b09c60c3c387844309de240421e860d0ec2497440c800b0b52110ca6d81d910e215d400f8c6708c200b408e871c806b002c2d4821b09c60c3c387844309de108c480925d087a183440c880b11e60e34aab85750ec23424005c00b0e8a0134271844b006a009406d800f003e04e423a805300fa36043ab807b01b20984218870f0122202c04188fd11662654ac581ca812300d406d801f004a04e423a807d1b021d5c02684e300f625d42a0800f086203643a1847300161d1419b83390a1e04ec4588bfb0189020e405887c80a7014c03ec575006a036c00f8025001e0bcc02684e318ca01ea029c035004a036c00f813908ea002c3a2804d09c636043ab874300f6055c4ba871d041e150201ac053019200d4287800b0e8a0f0c3b0805309161d5c02684e301e2030404183ea806b01342718053086a4fa4007845b0602002c0f2928f0be21d142258105006a231c46c88e7050e0f1c3e383fb0cc61d2201ac00b00a6116c94785f1086a4fa400786e7009a138c18081e508ee0ef412d825900fa065c0428201006a24cc2fd8f6c80a7002c3a283c900a5020e00d817080a7002c3a280530672143c0418091020a17c400d85fd048102460058745009a138c2ba865729b6267447581dd0a39020e00587450aea195ca6d899d11d6077402684e30e961c72029c5750016013427180530eae00540a1801e80a715d432b880d00161d1402684e308960774a6d899b133a23ac1cb81050be2006c0b881ad03fd013602680930ae9013600587450122143c19c804d00a6020c4c7888511c6) (q (ReplayFast.packedGroup 6 0x16ac41294b50af61ccc0a4818e817301244ec80b5013e04a475c80af1179012604f81290dea02bc05a8097036600f4a9f804900da065c05c80fb2805065ea7b857b0afa1644a0782108133041c073809880e31f2c038419583e2178a0c9c7cb0309063e03482370135063607480e7016d062e07382a5016d061612a81db039e318a0a5c1bb0575050e0a18a54826b09ec39980d104a1019609a8064827700b437a4065820e03ac00d80e70af6270445e818500ca026a09ac10701d6006c4e08134802704e409d857b01d6041c3848a27029600dc009817e8313004c0a54119820e04620aac57b03090466073815481171e24045402fac7a52543d3802f0fde04620a2c145027604ac1f486dd01a61e8a012c23702e6048c0c3400b804a002a078c0f100150306060800a819b03340054187831e002a0c2d4510015060e3c2800a83030a54005415382a6002a08dc11b001505fe1d1800a82f70e740054179948e002a0bbc1e90015059626e800a82c7227400541458bbe002a0a0ca23001504fe509800a827726ac0054139a4ca002a014c029001504de5d6800a825753440054113aa0a002a086cd69001504269c7800a820f196400540f38cd2002a077c607001503ae300800a81d3196c00540e78c82002a071c8590015038632e800a81b7215400540d790ca002a06ac8630015034e42e800a819f15a400540c38aae002a05bc673001502d6338800a815f19bc00540a98cda002a04bc66b00150226321800a8107020c8cd95e91f21020e26c8cb31f1901be2a8800a80bf020c2f1405d8d4a002a02cc0b503c22952027c15b00a5011e302800a80730784157402d8aba002a00fc00b0c0a00da00dc55f0015003e2fc800b80160734043808900de007c06d802d009e4a1c005804f00de007c00d802d0072093400785d50bba1a5c4058433015e1134b1d833913120d4c02c88f2801f013c037800b00360224007802d008e19241df8a411281016612f805e808f013c037801f0016006c04b8089001e036c80240398016013c01c806f005a016400d80970112003c00f80db0602011c2ee869704361b9c09c915123661244114404780de00b402c801b0112003c180801f012e036c373805d200a192201cc06f005a013c02c800b0036022400783e3060200e4373806f005a0164044800f0602007c04b80db231a01740234039812e0224007806f003e036c01c869680bf036c074875d29bd013e027806f00be022400f810919420224037801f0212025c00780db03ea46dc2ad940a814b10d41bf409d88ae496ca3c405d81120174007409781121bd4037855b003d022e4db93aa80bf495c044806f005a007c07380db0aaa017a044c06f021901f64c680092895013e037804e80eb13648d1406f839e002a032c19d00c901861ee8075107101564eb8015802a18040b1813f0af65914b9c86410c6614d401b85d3037600840a588bd0f55014603f8166809b06f400b403180aa023c1858166802b013400a806f00a22e74073828b00c2158401880e100bd0186026805100fa02545ce808902c60184205803101c6030c0454031812a058c018408b802a01445ce806f0516039c2b0805e80fb2e7420883450af2044c071405f90da041c03e405180de013404a816308ae017c00f808b00de025c00d804d012a058c9e4966706560142037c0db013a2e7200ac015173a01bc04ec01b01d501be00a87bd013a01bc2bb409d802a2e72026c5fd013a59149da83e107c60e9c0268b9d081e036c1b7409d82c615ecb22965d0c661f840da83e310d602740d881bb0295017e044824d00be51e204bd259173900ce169801d02ce007c2b7803310ca20cc00f80970332056c3f38695028900ce00e8167003e0b4c1f18024803b10cc00b863d0e1a1cec3a08739002e10cc6da898924ba22c438687611a8a00743e58198803b07341128d450f8e007c32d80170aae180401b801d09be00cc0a68a2b01ae4c3404780d10e6602dc00190350cde27f2019c01f039a089430080170bc214fc986808f01a21ccc05b8fe9038e3f8200ec16325ed005e00e8b7b002e2e645a3801f00662ee42a582d28067195c5a380a5176e02a45c594db1336497c93887af003a2dec00b8b99168e007c0e6822507ca051c30380330b5502a600e8b7b002e00045cc40a5803a2dec00b8b9901aa007a00ec01d014a08940e68b46814b007c3208607052a2d1c5dc80a50332351c3c28bb6814b007c3208607052a2ee45a381e9176e58ec0678b8a811f02340478b58811b007c0468199014a08cc5b240a5811a066400f85f90c82029414a8b66814b007ca68801f10ca059c0548b57014a033e2fc865902c60f8cb9c92f7036606d403686dd029613a40dd81408153195ca6d899b24be007c054855116b902a63498170812f534400f408d811e2d6400f808d16aa025c2a580a4812f023c5ac808d16aa2d9cb97899b24be025c052c13b1645025e00f83e50c0e051c0d98171036e04ac0348b6524e21ebc4a780a4811b007c0468b2302e2025c5b286410c0e0a546a38b66812f0234591801f175a025c5ab81d316cd02361ea85ef011a007c0548b65012e04dc5b340a987aa17bc046801f01522d9c51184a902e102a61ea85ef2b4a05c2046c01f0f5e1ecc0148b6480f72edc5a780b716c901d64ce888500e9) (ReplayFast.packedGroup 6 0x94061802300fa01a400d899900f601240088038806301a43f3802781ce0602012c07d004601a40a080250186006c02480310022056a012c019004600940d8805d004e0492012c081033e01dc037806901860092040c069036e06d408f807702e50066011807d00d2092404180d3012e02bc03780c30a6a00644cc808110be06d409193fd00ee02740b940838186008c050807d049251ec040c02d00fa006c01183e30106004411780691486056c9058fc7056648b2011c0c301d2058c034807d0102266407380b708ea06dc0da811f27fa01dcb8d81730d0a19e401187c504210206073806f00fa09240748069030202dc23a81b706ca168c029c2790421007e39980d1011a014c00f87f7026901f6016807c80d300b4034807d81861bd2034c06500d2024c016807d0036059c03483e5010204cc1f180eb0dce15ec07881f880fb05dc03483e501020f8c0088099013e01f48d98f9326e603e409f853f20a9027e3d7820f01320404034805d01d6039c09c819f13f50266034809388ea04aa040c06907c60f940758249028a01a4075819f02a901f60618bfc80d303ac0da816100ba041c073857b02960d3a01fc0c3001b01bc01680e701de006c089807d001a02ac00480791e02055a006c02d01ce03bc00d811300123c0403e8869028e241c0d98069001a22f401f820d014e15f43c382ad1c4a024a034c0ef120e051c0d98069005a039c08980091e0201f44348097006e061c2bd857d0afe008404085ab0f860ab413b809383fa1dea040c62b0c4e16741b5407d81de006c0a383e5120e06cc034809b07ca10d400d8147001a00fc05394770ef501ee446816307e9013e06a80d70282013a038c07b00e202cc0588c7680e301ec0598cb480c3003c04c405993ea2d0a023c04700b20db480d40598b6a08f2023cfeb204a16dc80f401f856a007a01cc7e7018e00c607d8030803f206c04740198032007c77682b31d81007e26c95e91d7900666b88d6d19663592005c00b01de011c00d809f0032016400f809301a651ea00cc01f01c2003c02386f501c61dfc08d80191509007e01c80ef0126021c0238081003e02d4038804701de006c5fe809f1f9100e60778087003e00e4007801b0332194c023806080e303bc023801b013e003c37a80cb01ae3f4a030c45500c1016605a85828073006c014401f81de006c007801f033201c400d801f001e06643e58029839a2d4200fc0ef03aa021a005c0b501de003c0438599008e006c04f80f3003e002c06785250dea06e46c2931d02d60204117931e8017003c00d8597012600a41fa859901de021c2c38047013e039c96d80a3001601641ef8435014a585435e8413068601f4aec81290212043c01c80c680b300b4023801b01de024c00785970b324e0404f92db014602a404380290016027c14b92db013e0e94135400b801611ec21b873300b201e2051c08708ae5aa405140a9810e027c051c3eb02da049a049c0ef010b006c0ca407d81c2024a03cc07900fa021407280b5247e28249124085810a01e406280b501b10216074818b01de007c2cc80f30d5e000c0d4806f02a602e4051407d80f201f409d80e480fb02d47e7407980fa04ec24a80c9010a000c6bb807901e601bc29a858b025901e60548078810b02a400195e91e06021403cc077024204a40ba8078810b57a408a812080fb01bc042807d1e063b1c35782be80fb000c29a811102f64b6c03e4111805a021437a920680fb266403e82ee810b000c0428fab1aee04447e580e90a6a1672088c1110ff23eea092c0e90a6a163a088c1110b9e04942cc812d8146054a092c1110b8e35dc0018178822335dc37180030222266496d82ee810b0214092412981d214d442f412589b21b8c090812513320d82092c4d902423bcc001810701ce15ec15b412180de054a088c58702f1043e08781750036027a087c10f055200c405a9227016a28247e9410f855248b405a924881f703ec7da82991f8d03ee15084d9243d01d65ed814f1899012602480fb054201d207dcf8f05323e4a05ed7411a89009e206928f004d02e6007848e814f019404f4079824a03ea004c78f001101268d48f9114124682018cfbd245a282490b402f8d2a48b2015d40b00a1002600d802b00121ccc06a8334801302d402480090dea092401582a30a6a02bc3838037000a5d249b3812880571bd402480b50012092429a80b9015e025c3838037000a020c01880a7104a1c64393802b005e06d47bf853b133100be37a82490ec61bd40969141005e266403c80150d35029e05e80b50dea012400480830062092429f8869143a070c05340bd817202d437a80490012020c0188707000a092429f80af006e035421b9479136e52cc9ed801102b208bc09681b507ca11ac090829d025e071c08740318e6603540184083810646748d482b31f25002605c8049016a1c1c01b80bd0d6a044400281490e661cc406a88290dfe00220a4d4b7025a070435a814908e220a421d94b310d20fa41d481fa829314c4a5b812d03821ad437a89eb136a09b4412950f02fe04a644086952c790446a5b81c10e0e00dc23a8dad05360a9c0028009a7120024a5b812d0382044401283e90fae0462088c39f12a903ee29d816a81732ff402486f5016a044411240498036143405a80b90092276404f81291d72))) (q (ReplayFast.packedGroup 6 0x3c01280ef00de0bcc002801d145605340134003801e01bc018940b0006006c179801100160594650875d02e231840048dff02761c3403c803b204d000ea05800f004a006c077810d00de318400380308003003c0008953000600a4012801b01de04340378c610062030ca0580079b7210b40068c3680032f3c0038000803f005c0108007003d00ae21f81708037006c0c240258036017a011c01b005a055a000c11d000100860168072803f0004016807e803b040400040198036223200bc1d50001004e0e780008023040c000400f83b60002005c3110001001607e800080070c14000c0c301d2000c023801b001606640018005106601bc0078001005d003e016801b00de000c0038225000a005c0b3800f003a18ec0108b3e801f000c0378007004a0892005c00f003600b40378003000e08940b382a9281604ec030810a8007006c037802b16860b4c016801b000a00ac037801702ce000c5a1800b00220a44b268692802300b4074801b001601bc00b802b00062d0c31e80ef000a059c04480b70f96030c004869528165564082899b133a1ebc45688852496064401a841f087e2ddc1ab80330389002e00288330071000e00d888d005a006c002802b02ce030c00a8b8728161f346a2899d110a000c00883bd10061ebc009400381d200b400d802b000a002c04480c3002a2e1c0b3940b00de03bc05b80090cae017400b80030e222d6421f924b0f5e366c1e187d716ed000e01680c30012000c03c853b003e033437a80c08017006c002802b00de030c00a8b8710661f3400c40058036002c002806f000e008c112400b800a039c0058180804b006c0e68b4e800b006c0158ba3000a00940424005807a030c016801b00de005c0b3802b05221c341548695165622340028065008201e201ec01b005a00ac148816700de005c3868043165603bc061940b008a002401f80792452262c04a801f0079011601686f5245d010e00d81d6805701bc162802d0036118c0b3804f03a2195c015808f01220c3c0218b41070e0154446402b805a006c23181d1009a012c02e802b008a2cfc210804f0cae00e40b38315017e0e1c48080ed111900ae00d846300960744027803900560124016801b02ce170c6a2404f8036118c0258184809b0744016801b0096059c5a88b3d060625ba025c1d1003600b40b3806f002e03bc08680dd152226544458447007e02fc59f4049807e2cfa023c00b02c500be00d815b005d010e22780ba8027083c0094041801e0462008c0ef002100f607782708073006c22a8447174500ce00d82b100b2005a008c011036900c600d804c805f00bc014800702a2006c0cc81e100e900be3f3800702da00a406182a90016439a015c01b285900a60038086804f039c4fd402581de0432011c1d5005100863d9893d2996082a00fc19d0023030c0084019800e06140168117168602f41484011803201949c2801b01de01bc008806d131a001c4468009000e00b4028802b0d2a008c914819301b6055a00cc13b01de006c00380190bc2223400f815c803303bc074801b000e0064a8f888c803303bc00c809503650066016801b00de00440048037000e069c01e802125b600640358a530d2205f4133833502ae09b43764021805a006c077806f003e001c02687c7002200240608157021a061440686530d2a484c87292010b76145c28a8680803f001c00d802d00550066074818909590046077818c800f03bc0c180c3000e01bc008400785be001a008c02d003601a41fa8011003e008400c873301660b0c34a940b028648a200cc0070032006c18d93d28043006400d801f0a7214fc033806905da03a4013805d012a03fc0208169095a1674029401f803e006400d8069000e0bb401683f5004e00440108025270a01b424e8999050626dc0038019012a006c034802d013654fc0d9823708ae50bc1db82f108020ae41984021802200640348041095a19e413c828329ee061c0ce804701ea018a00fc01900360bb40168011012a14f42a1801f0dea00940208020803f001c013801f08e60632012c04301ea03fa00fc02d000e007c39986d700d2006c012845905ae1f9c3f1821f0286000a012c069005a167a00fc069005a0c6c2cf4011804e00440348019003606640168167000e1f9c0ad86150186008a008c0690032006c0cc802d02ce001c04a8137004e01bc00080310dce18548ec83d3167e2e0c0198b84800f01a400c801b012a00b405080d51102004400f800728f210dc046816700de005c39980d101ee00c401291ab05f62282003c01f005a006400d801102ce01a404a80a11102034c06a87e702b601bc00b802f006246b401c923700ae016c00396890e1a1dec2438b9280731d9c3b2922d0116001a018c0c30d29007e00c801b00220254980970b00d2028406980d5005a01bc39980f72932007c06f8244805f034c3f3804e8047502c017401180de008c034801900360254050888101a65a24068843728f21f9c008877b02de49448c5402380d2006400d80950142220406a802d0186002402d80230d2a00960a190228047006400d8095014200b405982c3281601a4440869501a604f406a8071007e04c43d984550209008625686b90421006600c802301d200941f19479036e06d496e84070096047c0af8a4b0041009607480310282) (q (ReplayFast.packedGroup 2 0x502c34a8005011205940898c6300121154b978105133e1ebc443924b0056002c0564005a81600c401280ef18c21c340738113001204ec914400381860004014940b006e003c012801500de311c018844d0006195c3e68839133e268444388b7000a02b451b8707004600ac92587af1b360f0c3eb8c36800b) (ReplayFast.packedGroup 0 0x2e007c0098001001e000c0148019004a03bc03780310186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41883 : (runProg 6 (evenMask 217) (s41883,get4 s41883 0) p41883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h84 h103 h104 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s41883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3073 60) u64 64),Z6971,(R u1 Z5 1)⟩,⟨Z883,Z4119,Z7748,Z883⟩,⟨(R u93 Z1485 93),Z5027,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,Z6256,Z2275,Z2275⟩⟩,⟨⟨Z159,Z3327,(R Z7187 u64 64),Z159⟩,⟨Z1107,Z4422,Z1107,Z1107⟩,⟨(R Z1658 u80 80),(R Z5182 u78 78),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z365,Z3614,(R Z7500 u64 64),Z365⟩,⟨(R u20 Z1208 20),Z4695,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u104 Z1863 104),Z5668,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3863,(R Z7626 u64 64),(R u16 Z571 16)⟩,⟨Z1359,Z4834,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6022,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z6812,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3182 u64 64),Z7016,(R u65 Z31 65)⟩,⟨(R u20 Z945 20),(R Z4155 u78 78),(R Z7786 u64 64),(R u20 Z945 20)⟩,⟨(R u29 Z1501 29),(R Z5102 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3384,Z7244,(R Z193 u84 84)⟩,⟨Z1133,Z4492,Z1133,Z1133⟩,⟨(R u106 Z1749 106),Z5441,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2528 49),Z6506,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3651,Z7520,(R u65 Z440 65)⟩,⟨Z1235,(R Z4733 u78 78),Z1235,Z1235⟩,⟨(R Z1948 u40 40),Z5756,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2775,Z6690,Z2775,Z2775⟩⟩,⟨⟨Z599,Z3885,Z7653,Z599⟩,⟨Z1391,Z4857,Z1391,Z1391⟩,⟨(R u106 Z2181 106),Z6066,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2916,Z6835,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3243,Z7082,(R u65 Z65 65)⟩,⟨(R u20 Z998 20),(R Z4188 u78 78),Z7838,(R u20 Z998 20)⟩,⟨Z1553,(R Z5123 u78 78),Z1553,Z1553⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6399 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z276,Z3500,Z7321,Z276⟩,⟨Z1155,Z4538,Z1155,Z1155⟩,⟨(R u103 Z1810 103),Z5511,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2576 49),Z6546,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3738,Z7559,(R u106 Z495 106)⟩,⟨(R u93 Z1286 93),(R Z4756 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5865,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2796,Z6728,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z686 16),Z4015,(R Z7684 u64 64),(R u16 Z686 16)⟩,⟨Z1416,Z4893,Z1416,Z1416⟩,⟨Z2211,Z6136,Z2211,Z2211⟩,⟨(R u106 Z2991 106),Z6869,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3305,Z7128,(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4354,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1594 93),(R Z5146 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z6434,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z329,Z3564,Z7356,Z329⟩,⟨Z1186,Z4588,Z1186,Z1186⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z547,Z3818,Z7584,Z547⟩,⟨Z1333,Z4808,Z1333,Z1333⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5986,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2840,Z6773,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z788 16),(R Z4051 u78 78),Z7718,(R u16 Z788 16)⟩,⟨Z1442,(R Z4919 u78 78),Z1442,Z1442⟩,⟨Z2239,Z6198,Z2239,Z2239⟩,⟨Z3045,Z6896,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3078 60) u64 64),Z6979,(R u65 Z19 65)⟩,⟨Z926,(R Z4136 u78 78),Z7755,Z926⟩,⟨(R u93 Z1489 93),Z5050,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2283 106),Z6274,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z172,Z3337,Z7209,Z172⟩,⟨Z1114,Z4434,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5188 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6478,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3620,Z7505,(R u104 Z383 104)⟩,⟨(R u20 Z1213 20),Z4704,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z1905 109),Z5694,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2738,Z6662,Z2738,Z2738⟩⟩,⟨⟨(R u16 Z576 16),Z3873,(R Z7632 u64 64),(R u16 Z576 16)⟩,⟨Z1369,Z4839,Z1369,Z1369⟩,⟨(R u106 Z2165 106),Z6030,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2877,(R Z6817 u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3199,Z7023,(R u1 Z36 1)⟩,⟨(R Z984 u84 84),(R Z4169 u78 78),Z7818,(R Z984 u84 84)⟩,⟨(R u29 Z1505 29),(R Z5106 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6376,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3422,Z7273,(R u65 Z227 65)⟩,⟨Z1137,Z4498,Z1137,Z1137⟩,⟨(R u106 Z1756 106),Z5460,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2532 49),Z6514,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z459,Z3674,Z7525,Z459⟩,⟨Z1242,Z4739,Z1242,Z1242⟩,⟨(R u104 Z1961 104),Z5781,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2779,Z6704,Z2779,Z2779⟩⟩,⟨⟨Z606,(R Z3979 u78 78),Z7667,Z606⟩,⟨Z1396,Z4863,Z1396,Z1396⟩,⟨(R u106 Z2185 106),Z6082,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3258,Z7092,(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),Z4320,(R Z7842 u64 64),(R u20 Z1002 20)⟩,⟨(R u29 Z1557 29),(R Z5128 u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z6404,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z292,Z3510,Z7332,Z292⟩,⟨Z1169,Z4550,Z1169,Z1169⟩,⟨Z1821,Z5527,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z6554,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3759,(R Z7565 u64 64),(R u106 Z505 106)⟩,⟨Z1304,(R Z4762 u78 78),Z1304,Z1304⟩,⟨(R u103 Z2022 103),Z5958,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2819 103),Z6739,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4030,Z7688,(R u16 (R u15 Z733 15) 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z4899,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2219,Z6154,Z2219,Z2219⟩,⟨(R u60 Z3002 60),(R Z6873 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3312 u124 124),Z7139,(R u65 Z116 65)⟩,⟨(R u29 Z1057 29),Z4366,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1637,(R Z5152 u78 78),Z1637,Z1637⟩,⟨(R u104 Z2466 104),Z6444,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u103 Z336 103),Z3574,Z7383,(R u103 Z336 103)⟩,⟨Z1196,Z4604,Z1196,Z1196⟩,⟨(R u104 Z1851 104),Z5606,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u20 Z2647 20),(R Z6598 u64 64),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z559 u79 79),Z3827,Z7588,(R Z559 u79 79)⟩,⟨Z1342,Z4814,Z1342,Z1342⟩,⟨(R u104 Z2070 104),Z5994,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2853,Z6794,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z793 16),Z4070,(R Z7722 u64 64),(R u16 Z793 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z4967,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2247,Z6212,Z2247,Z2247⟩,⟨(R Z3049 u124 124),Z6927,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3141 93) 109),Z6990,(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R Z4143 u78 78),(R Z7762 u64 64),(R Z931 u84 84)⟩,⟨(R u93 Z1493 93),(R Z5091 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6350,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z180,Z3353,Z7221,Z180⟩,⟨Z1119,Z4452,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6487,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z391,Z3637,Z7509,Z391⟩,⟨Z1217,Z4714,Z1217,Z1217⟩,⟨(R u109 Z1917 109),Z5701,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,(R Z6670 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z580,Z3877,Z7639,Z580⟩,⟨Z1380,Z4845,Z1380,Z1380⟩,⟨(R u106 Z2172 106),Z6048,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2881,Z6822,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3209,Z7028,(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R Z4174 u78 78),Z7824,(R u20 Z990 20)⟩,⟨(R u29 Z1509 29),(R Z5113 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6384,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z261,Z3460,Z7285,Z261⟩,⟨Z1142,Z4511,Z1142,Z1142⟩,⟨(R Z1787 u39 39),Z5476,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),Z6522,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z476,Z3719,Z7534,Z476⟩,⟨(R Z1250 u84 84),Z4745,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1969,Z5802,Z1969,Z1969⟩,⟨Z2783,(R Z6712 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z613 u80 80),Z3994,Z7673,(R Z613 u80 80)⟩,⟨Z1404,Z4870,Z1404,Z1404⟩,⟨Z2189,(R Z6100 u64 64),Z2189,Z2189⟩,⟨(R u60 Z2950 60),Z6850,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z88,Z3263,Z7101,Z88⟩,⟨(R u20 Z1006 20),Z4330,(R Z7848 u64 64),(R u20 Z1006 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5134 u78 78),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6412,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3528,Z7341,(R Z297 u78 78)⟩,⟨Z1173,Z4566,Z1173,Z1173⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3763,Z7572,(R u15 Z519 15)⟩,⟨Z1316,(R Z4767 u78 78),Z1316,Z1316⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5966,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u103 Z2827 103),Z6746,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4035,Z7699,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u20 Z1427 20),(R Z4908 u78 78),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2225,(R Z6166 u64 64),Z2225,Z2225⟩,⟨(R u60 Z3009 60),Z6881,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3316 u124 124),Z7158,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z4378,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1645,(R Z5159 u78 78),Z1645,Z1645⟩,⟨(R u104 Z2478 104),Z6451,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z353,Z3579,(R Z7391 u64 64),Z353⟩,⟨Z1200,Z4615,Z1200,Z1200⟩,⟨(R u104 Z1855 104),Z5615,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2677 u84 84),Z6634,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z563 u79 79),Z3832,Z7599,(R Z563 u79 79)⟩,⟨Z1349,Z4820,Z1349,Z1349⟩,⟨(R u104 Z2074 104),Z6006,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6801,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4080,(R Z7729 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z4986,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z6238,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3056 60),Z6948,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,Z6995,(R u65 Z27 65)⟩,⟨Z936,(R Z4148 u78 78),(R Z7781 u64 64),Z936⟩,⟨(R u93 Z1497 93),(R Z5097 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6356,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z189,Z3375,Z7235,Z189⟩,⟨Z1124,Z4466,Z1124,Z1124⟩,⟨(R Z1734 u42 42),Z5427,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3644,Z7516,(R Z400 u80 80)⟩,⟨Z1221,Z4720,Z1221,Z1221⟩,⟨Z1942,Z5738,Z1942,Z1942⟩,⟨Z2769,Z6680,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z584 16),Z3881,Z7643,(R u16 Z584 16)⟩,⟨Z1384,Z4850,Z1384,Z1384⟩,⟨(R u106 Z2177 106),Z6056,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u104 Z2885 104),(R Z6828 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3234 u64 64),Z7055,(R u1 Z45 1)⟩,⟨(R u20 Z994 20),(R Z4183 u78 78),Z7830,(R u20 Z994 20)⟩,⟨(R u93 Z1530 93),(R Z5117 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),Z6392,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z268,Z3488,Z7314,Z268⟩,⟨Z1146,Z4530,Z1146,Z1146⟩,⟨(R u103 Z1796 103),Z5494,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3729,Z7554,(R Z483 u42 42)⟩,⟨(R u29 Z1255 29),Z4750,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5853,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2787,Z6722,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4006,Z7679,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1409,Z4875,Z1409,Z1409⟩,⟨Z2199,Z6122,Z2199,Z2199⟩,⟨Z2979,Z6863,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3298,Z7116,(R u1 Z92 1)⟩,⟨(R u20 Z1011 20),Z4336,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u93 Z1581 93),(R Z5139 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u15 Z308 15),Z3536,Z7347,(R u15 Z308 15)⟩,⟨Z1179,Z4572,Z1179,Z1179⟩,⟨Z1838,Z5572,Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6576,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z536,Z3774,(R Z7577 u64 64),Z536⟩,⟨Z1327,Z4802,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5978,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2831,Z6759,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4044,Z7712,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z4912 u78 78),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2235,Z6186,Z2235,Z2235⟩,⟨Z3038,Z6890,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3320,Z7177,(R u65 Z130 65)⟩,⟨Z1091,Z4404,Z1091,Z1091⟩,⟨Z1654,(R Z5164 u78 78),Z1654,Z1654⟩,⟨(R u113 Z2506 113),Z6458,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3594,Z7495,(R u16 Z358 16)⟩,⟨Z1204,Z4676,Z1204,Z1204⟩,⟨Z1859,Z5646,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z6644,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z567,Z3858,Z7620,Z567⟩,⟨Z1355,Z4828,Z1355,Z1355⟩,⟨Z2083,Z6014,Z2083,Z2083⟩,⟨(R u104 Z2869 104),(R Z6805 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4104,Z7734,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1474 29),Z5015,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2269 106),Z6248,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3066 60),Z6959,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u60 Z3074 60) u64 64),Z6975,(R u1 Z8 1)⟩,⟨(R u20 Z894 20),(R Z4130 u78 78),Z7749,(R u20 Z894 20)⟩,⟨(R u93 Z1486 93),Z5042,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2277,Z6260,Z2277,Z2277⟩⟩,⟨⟨(R u20 Z160 20),Z3331,Z7202,(R u20 Z160 20)⟩,⟨Z1108,Z4424,Z1108,Z1108⟩,⟨Z1659,(R Z5183 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3615,Z7501,(R u16 Z367 16)⟩,⟨Z1210,Z4696,Z1210,Z1210⟩,⟨Z1864,Z5670,Z1864,Z1864⟩,⟨(R u113 Z2726 113),Z6656,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3864,(R Z7629 u64 64),(R u16 Z572 16)⟩,⟨Z1360,Z4836,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u104 Z2874 104),Z6813,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3183,Z7017,(R u65 Z32 65)⟩,⟨Z962,(R Z4156 u78 78),Z7789,Z962⟩,⟨(R u29 Z1502 29),(R Z5103 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3385,(R Z7247 u64 64),(R u1 Z195 1)⟩,⟨Z1134,Z4494,Z1134,Z1134⟩,⟨Z1751,Z5449,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6508,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3652,(R Z7521 u64 64),(R u65 Z441 65)⟩,⟨Z1236,Z4736,Z1236,Z1236⟩,⟨Z1949,Z5774,Z1949,Z1949⟩,⟨Z2776,Z6692,Z2776,Z2776⟩⟩,⟨⟨Z600,Z3886,Z7654,Z600⟩,⟨Z1392,Z4858,Z1392,Z1392⟩,⟨(R u106 Z2182 106),Z6068,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2921 113),(R Z6838 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3244,Z7083,(R u65 Z66 65)⟩,⟨(R u20 Z999 20),Z4314,(R Z7839 u64 64),(R u20 Z999 20)⟩,⟨(R u29 Z1554 29),(R Z5125 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),(R Z6400 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z277,Z3501,Z7326,Z277⟩,⟨Z1158,Z4539,Z1158,Z1158⟩,⟨Z1815,Z5516,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z499,Z3739,(R Z7560 u64 64),Z499⟩,⟨(R u93 Z1287 93),(R Z4757 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5868,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2810 u39 39),Z6734,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z687 16),Z4016,Z7685,(R u16 Z687 16)⟩,⟨(R u60 Z1417 60),Z4894,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨(R u106 Z2992 106),Z6870,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3306,Z7130,(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),Z4356,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1606,(R Z5147 u78 78),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6436,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3566,Z7364,(R u103 Z330 103)⟩,⟨Z1187,Z4599,Z1187,Z1187⟩,⟨Z1848,Z5592,Z1848,Z1848⟩,⟨Z2628,Z6588,Z2628,Z2628⟩⟩,⟨⟨Z548,Z3820,Z7585,Z548⟩,⟨Z1335,Z4809,Z1335,Z1335⟩,⟨(R u104 Z2067 104),Z5988,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2841,Z6774,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z790 16),(R Z4052 u78 78),Z7719,(R u16 Z790 16)⟩,⟨Z1445,(R Z4920 u78 78),Z1445,Z1445⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨(R Z3046 u124 124),Z6903,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3115 29) 45),(R Z6981 u64 64),(R u65 Z20 65)⟩,⟨Z927,(R Z4138 u78 78),Z7757,Z927⟩,⟨(R u93 Z1490 93),(R Z5088 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2293 u124 124),Z6278,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z174,Z3339,Z7210,Z174⟩,⟨Z1116,Z4448,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5189 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6482,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z385,Z3632,Z7506,Z385⟩,⟨(R u20 Z1214 20),Z4706,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z1906 109),Z5697,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2747,Z6664,Z2747,Z2747⟩⟩,⟨⟨(R u16 Z577 16),Z3874,Z7636,(R u16 Z577 16)⟩,⟨Z1370,Z4840,Z1370,Z1370⟩,⟨(R u106 Z2166 106),Z6036,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u104 Z2878 104),Z6818,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3206,Z7025,(R u1 Z37 1)⟩,⟨(R Z985 u84 84),(R Z4170 u78 78),Z7820,(R Z985 u84 84)⟩,⟨(R u29 Z1506 29),(R Z5109 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3427,Z7280,(R u65 Z232 65)⟩,⟨Z1138,Z4500,Z1138,Z1138⟩,⟨(R u106 Z1758 106),Z5464,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2549 113),Z6516,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z462,Z3675,Z7526,Z462⟩,⟨Z1243,Z4740,Z1243,Z1243⟩,⟨(R u104 Z1962 104),Z5782,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2780,(R Z6706 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z607,(R Z3980 u78 78),Z7668,Z607⟩,⟨Z1400,Z4864,Z1400,Z1400⟩,⟨(R u106 Z2186 106),Z6084,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2939 113),Z6843,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3259,Z7093,(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),Z4322,Z7844,(R u20 Z1003 20)⟩,⟨(R u29 Z1564 29),(R Z5129 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6406,Z2382,Z2382⟩⟩,⟨⟨(R Z294 u78 78),Z3512,Z7334,(R Z294 u78 78)⟩,⟨Z1170,Z4551,Z1170,Z1170⟩,⟨Z1822,Z5528,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6556,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3760,(R Z7566 u64 64),(R Z506 u78 78)⟩,⟨Z1307,(R Z4763 u78 78),Z1307,Z1307⟩,⟨(R u103 Z2023 103),Z5960,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2821 103),Z6741,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4031,Z7691,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u60 Z1423 60),Z4900,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2222,Z6156,Z2222,Z2222⟩,⟨(R u60 Z3005 60),Z6875,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3313 u124 124),Z7143,(R u65 Z117 65)⟩,⟨Z1065,Z4368,Z1065,Z1065⟩,⟨Z1639,(R Z5153 u78 78),Z1639,Z1639⟩,⟨(R u104 Z2469 104),(R Z6446 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u103 Z342 103),Z3575,Z7386,(R u103 Z342 103)⟩,⟨Z1197,Z4606,Z1197,Z1197⟩,⟨Z1852,Z5608,Z1852,Z1852⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6600 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z560 u79 79),Z3828,Z7590,(R Z560 u79 79)⟩,⟨Z1344,Z4815,Z1344,Z1344⟩,⟨(R u104 Z2071 104),Z5996,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6795,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4074,Z7724,(R u16 Z794 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z4969,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2248 60),Z6214,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3050 u124 124),Z6930,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 (R u93 Z3147 93) 109),(R Z6991 u64 64),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z4144 u78 78),Z7776,(R Z932 u84 84)⟩,⟨(R u93 Z1494 93),(R Z5092 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6352,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z182,Z3359,Z7224,Z182⟩,⟨Z1120,Z4454,Z1120,Z1120⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5422,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6488,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3639,Z7510,(R u104 Z392 104)⟩,⟨(R u20 Z1218 20),Z4716,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2754,(R Z6672 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z581,Z3878,Z7640,Z581⟩,⟨Z1381,Z4847,Z1381,Z1381⟩,⟨(R u106 Z2174 106),Z6050,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u104 Z2882 104),Z6823,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,Z7029,(R u1 Z41 1)⟩,⟨(R u20 Z991 20),(R Z4175 u78 78),Z7825,(R u20 Z991 20)⟩,⟨(R u29 Z1510 29),(R Z5114 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6386,Z2329,Z2329⟩⟩,⟨⟨Z262,Z3462,(R Z7286 u64 64),Z262⟩,⟨Z1143,Z4514,Z1143,Z1143⟩,⟨(R Z1788 u39 39),Z5477,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z480,Z3722,Z7546,Z480⟩,⟨(R Z1252 u84 84),Z4746,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,⟨Z2784,Z6713,Z2784,Z2784⟩⟩,⟨⟨(R Z614 u80 80),Z3996,Z7675,(R Z614 u80 80)⟩,⟨Z1406,Z4871,Z1406,Z1406⟩,⟨Z2195,Z6114,Z2195,Z2195⟩,⟨(R u60 Z2959 60),Z6851,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3292,(R Z7106 u64 64),(R u1 Z89 1)⟩,⟨(R u20 Z1007 20),Z4332,(R Z7851 u64 64),(R u20 Z1007 20)⟩,⟨(R u29 Z1568 29),(R Z5136 u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z6414,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3530,(R Z7342 u64 64),(R Z298 u78 78)⟩,⟨Z1175,Z4568,Z1175,Z1175⟩,⟨Z1832,Z5549,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R Z6566 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3765,Z7573,(R u15 Z525 15)⟩,⟨Z1321,Z4799,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5968,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2828,Z6748,Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4036,Z7700,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z4909 u78 78),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨Z3018,(R Z6883 u64 64),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3317,(R Z7162 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z4388,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1647,(R Z5160 u78 78),Z1647,Z1647⟩,⟨(R Z2484 u80 80),Z6452,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z354,Z3589,Z7489,Z354⟩,⟨Z1201,Z4616,Z1201,Z1201⟩,⟨(R u104 Z1856 104),Z5620,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6636,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z564 u79 79),Z3833,Z7612,(R Z564 u79 79)⟩,⟨Z1350,Z4821,Z1350,Z1350⟩,⟨(R u104 Z2075 104),Z6008,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6802,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4084,Z7730,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),Z4996,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2261 60),Z6242,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3060 60),Z6952,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3179 u64 64),Z7002,(R u65 Z28 65)⟩,⟨(R u20 Z941 20),(R Z4151 u78 78),Z7782,(R u20 Z941 20)⟩,⟨(R u93 Z1498 93),(R Z5098 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3376,Z7241,(R Z190 u84 84)⟩,⟨Z1125,Z4468,Z1125,Z1125⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3645,Z7517,Z406⟩,⟨Z1229,Z4730,Z1229,Z1229⟩,⟨Z1943,Z5743,Z1943,Z1943⟩,⟨Z2770,Z6682,Z2770,Z2770⟩⟩,⟨⟨Z585,Z3882,Z7645,Z585⟩,⟨Z1385,Z4853,Z1385,Z1385⟩,⟨(R u106 Z2178 106),Z6058,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u104 Z2886 104),Z6832,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3235 u64 64),Z7059,(R u65 Z62 65)⟩,⟨(R u20 Z995 20),(R Z4184 u78 78),(R Z7832 u64 64),(R u20 Z995 20)⟩,⟨(R u93 Z1531 93),(R Z5118 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6394,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z269,Z3489,Z7315,Z269⟩,⟨Z1147,Z4534,Z1147,Z1147⟩,⟨Z1800,Z5499,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3733,Z7555,(R Z485 u42 42)⟩,⟨(R u29 Z1261 29),(R Z4753 u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5855,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2789,Z6724,Z2789,Z2789⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4007,Z7680,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,Z4889,Z1412,Z1412⟩,⟨Z2204,Z6124,Z2204,Z2204⟩,⟨(R u106 Z2982 106),Z6864,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3299,(R Z7117 u64 64),(R u1 Z99 1)⟩,⟨(R u20 Z1014 20),Z4350,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u93 Z1583 93),(R Z5142 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6428,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u15 Z314 15),Z3538,Z7348,(R u15 Z314 15)⟩,⟨Z1180,Z4576,Z1180,Z1180⟩,⟨(R Z1839 u40 40),Z5577,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2614 113),Z6578,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z541,Z3810,Z7578,Z541⟩,⟨Z1328,Z4803,Z1328,Z1328⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5980,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u103 Z2832 103),(R Z6763 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4046,Z7715,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u60 Z1432 60),(R Z4915 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2236,Z6190,Z2236,Z2236⟩,⟨Z3042,Z6892,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z139,Z3321,Z7181,Z139⟩,⟨Z1095,Z4414,Z1095,Z1095⟩,⟨(R Z1655 u80 80),(R Z5178 u78 78),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),Z6460,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z359,Z3595,Z7496,Z359⟩,⟨Z1205,Z4691,Z1205,Z1205⟩,⟨Z1860,Z5658,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6648,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z568,Z3859,Z7621,Z568⟩,⟨Z1356,Z4829,Z1356,Z1356⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6016,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2870,Z6806,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4114,Z7735,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1477 29),Z5016,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2270 106),Z6250,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3067 60),Z6960,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R u60 Z3075 60) u64 64),Z6976,(R u1 Z12 1)⟩,⟨(R u20 Z898 20),(R Z4132 u78 78),(R Z7753 u64 64),(R u20 Z898 20)⟩,⟨(R u93 Z1487 93),Z5047,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u106 Z2279 106),Z6270,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R u20 Z161 20),Z3333,Z7203,(R u20 Z161 20)⟩,⟨Z1111,Z4426,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6474,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3617,Z7502,(R u16 Z370 16)⟩,⟨Z1211,Z4702,Z1211,Z1211⟩,⟨Z1868,Z5675,Z1868,Z1868⟩,⟨Z2731,Z6658,Z2731,Z2731⟩⟩,⟨⟨Z573,Z3866,Z7630,Z573⟩,⟨Z1363,Z4837,Z1363,Z1363⟩,⟨(R u109 Z2128 109),(R Z6026 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2875,Z6815,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3195,Z7020,(R u65 Z34 65)⟩,⟨Z979,(R Z4167 u78 78),(R Z7790 u64 64),Z979⟩,⟨(R u29 Z1503 29),(R Z5104 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3413,Z7251,(R u65 Z221 65)⟩,⟨Z1135,Z4495,Z1135,Z1135⟩,⟨(R u106 Z1753 106),Z5455,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2530 49),Z6510,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3654,Z7522,(R u65 Z447 65)⟩,⟨Z1237,Z4737,Z1237,Z1237⟩,⟨(R u104 Z1951 104),Z5777,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2777,Z6694,Z2777,Z2777⟩⟩,⟨⟨Z601,Z3974,Z7658,Z601⟩,⟨Z1394,Z4859,Z1394,Z1394⟩,⟨(R u106 Z2183 106),Z6078,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3245,Z7084,(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),Z4316,Z7840,(R u20 Z1000 20)⟩,⟨(R u29 Z1555 29),(R Z5126 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6402,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z285,Z3506,Z7330,Z285⟩,⟨Z1164,Z4546,Z1164,Z1164⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6550,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z500 106),Z3756,(R Z7563 u64 64),(R u106 Z500 106)⟩,⟨(R u93 Z1292 93),(R Z4758 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z5954,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2816 103),Z6735,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z696 u13 13),Z4027,(R Z7686 u64 64),(R Z696 u13 13)⟩,⟨(R u60 Z1420 60),Z4896,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2215,Z6148,Z2215,Z2215⟩,⟨(R Z2994 u124 124),Z6871,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3310,Z7131,(R u1 Z104 1)⟩,⟨(R u29 Z1051 29),Z4362,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u16 Z1623 16),(R Z5148 u78 78),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2435,Z6438,Z2435,Z2435⟩⟩,⟨⟨Z332,Z3568,Z7377,Z332⟩,⟨Z1193,Z4602,Z1193,Z1193⟩,⟨(R u104 Z1849 104),Z5593,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u60 Z2645 60),Z6592,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z554,Z3823,Z7586,Z554⟩,⟨Z1336,Z4811,Z1336,Z1336⟩,⟨(R u104 Z2068 104),Z5990,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2844,(R Z6778 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z791 16),Z4062,Z7720,(R u16 Z791 16)⟩,⟨Z1451,Z4957,Z1451,Z1451⟩,⟨Z2241,Z6208,Z2241,Z2241⟩,⟨(R Z3047 u124 124),Z6923,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 (R u29 Z3121 29) 45),Z6986,(R u65 Z21 65)⟩,⟨Z929,(R Z4139 u78 78),(R Z7758 u64 64),Z929⟩,⟨(R u93 Z1491 93),(R Z5089 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),(R Z6291 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z176,Z3351,Z7212,Z176⟩,⟨Z1117,Z4450,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6484,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3633,Z7507,(R u104 Z386 104)⟩,⟨Z1215,Z4707,Z1215,Z1215⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5698,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2748,Z6666,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z578 16),Z3875,Z7637,(R u16 Z578 16)⟩,⟨Z1375,Z4843,Z1375,Z1375⟩,⟨(R u106 Z2170 106),Z6046,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2879,Z6819,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3207,(R Z7026 u64 64),(R u1 Z38 1)⟩,⟨(R Z986 u84 84),(R Z4171 u78 78),Z7821,(R Z986 u84 84)⟩,⟨(R u29 Z1507 29),(R Z5110 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6380,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z244,Z3452,(R Z7282 u64 64),Z244⟩,⟨Z1139,Z4506,Z1139,Z1139⟩,⟨Z1761,Z5468,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6518,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z465,Z3677,Z7532,Z465⟩,⟨Z1247,Z4741,Z1247,Z1247⟩,⟨(R u104 Z1963 104),Z5784,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2781,(R Z6708 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z611,Z3990,Z7671,Z611⟩,⟨Z1401,Z4866,Z1401,Z1401⟩,⟨(R u106 Z2187 106),Z6086,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2942,(R Z6847 u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3260,Z7095,(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),Z4324,Z7846,(R u20 Z1004 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5132 u78 78),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2383 45),Z6408,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3521,Z7336,(R Z295 u78 78)⟩,⟨Z1171,Z4555,Z1171,Z1171⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6560,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3761,Z7567,Z512⟩,⟨Z1309,(R Z4764 u78 78),Z1309,Z1309⟩,⟨(R u103 Z2029 103),Z5962,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2822,Z6742,Z2822,Z2822⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4032,(R Z7696 u64 64),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u20 Z1424 20),(R Z4906 u78 78),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2223,Z6158,Z2223,Z2223⟩,⟨(R u60 Z3006 60),Z6876,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3314,Z7152,(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z4370,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1641,(R Z5155 u78 78),Z1641,Z1641⟩,⟨(R u104 Z2472 104),(R Z6448 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u103 Z345 103),Z3577,(R Z7387 u64 64),(R u103 Z345 103)⟩,⟨Z1198,Z4608,Z1198,Z1198⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,⟨(R Z2675 u124 124),Z6630,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z561 u79 79),Z3829,Z7591,(R Z561 u79 79)⟩,⟨Z1347,Z4816,Z1347,Z1347⟩,⟨(R u104 Z2072 104),Z6002,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z2862 u64 64),Z6799,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z795 16),Z4078,Z7725,(R u16 Z795 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z4974,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2250 60),Z6218,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3054 60),Z6946,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3150 93) 109),Z6992,(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z4146 u78 78),Z7777,(R Z933 u84 84)⟩,⟨(R u93 Z1495 93),(R Z5093 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6354,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z185,Z3372,Z7232,Z185⟩,⟨Z1121,Z4456,Z1121,Z1121⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6490 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3641,(R Z7511 u64 64),(R u104 Z395 104)⟩,⟨(R u20 Z1219 20),Z4718,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1930,Z5720,Z1930,Z1930⟩,⟨Z2757,Z6674,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z582 16),Z3879,Z7641,(R u16 Z582 16)⟩,⟨Z1382,Z4848,Z1382,Z1382⟩,⟨(R u106 Z2175 106),Z6052,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2883 104),Z6824,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3232 u64 64),(R Z7030 u64 64),(R u1 Z42 1)⟩,⟨(R u20 Z992 20),(R Z4176 u78 78),(R Z7826 u64 64),(R u20 Z992 20)⟩,⟨(R u93 Z1527 93),(R Z5115 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6388,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3463,Z7308,Z263⟩,⟨Z1144,Z4518,Z1144,Z1144⟩,⟨Z1789,Z5479,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6528,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3724,Z7547,(R Z481 u42 42)⟩,⟨(R Z1253 u84 84),Z4747,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5809,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2785,Z6717,Z2785,Z2785⟩⟩,⟨⟨(R Z616 u80 80),Z3998,Z7676,(R Z616 u80 80)⟩,⟨Z1407,Z4872,Z1407,Z1407⟩,⟨Z2197,Z6118,Z2197,Z2197⟩,⟨(R u60 Z2961 60),Z6854,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3293,Z7112,(R u1 Z90 1)⟩,⟨(R u20 Z1008 20),Z4333,(R Z7852 u64 64),(R u20 Z1008 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5137 u78 78),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6416,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3531,Z7344,(R Z299 u78 78)⟩,⟨Z1177,Z4569,Z1177,Z1177⟩,⟨Z1833,Z5550,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6568 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3767,Z7575,(R u15 Z530 15)⟩,⟨Z1322,Z4800,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5974,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u103 Z2829 103),Z6753,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4042,Z7703,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u60 Z1429 60),(R Z4910 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,Z6178,Z2230,Z2230⟩,⟨Z3025,Z6885,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3318,Z7165,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4402,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1650,(R Z5161 u78 78),Z1650,Z1650⟩,⟨(R u49 Z2498 49),Z6454,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3591,Z7490,(R u16 Z355 16)⟩,⟨(R u20 Z1202 20),Z4620,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u104 Z1857 104),Z5643,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6638,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z565,Z3854,Z7613,Z565⟩,⟨Z1353,Z4822,Z1353,Z1353⟩,⟨(R u104 Z2076 104),Z6010,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2867,Z6803,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4099,(R Z7731 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1470 29),Z4997,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2262 60),Z6244,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3061 60),Z6953,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3180 u64 64),Z7003,(R u65 Z29 65)⟩,⟨(R u20 Z943 20),(R Z4152 u78 78),Z7783,(R u20 Z943 20)⟩,⟨(R u93 Z1499 93),(R Z5100 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6360,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3378,Z7242,(R Z191 u84 84)⟩,⟨Z1128,Z4470,Z1128,Z1128⟩,⟨(R Z1736 u42 42),Z5434,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2525 49),Z6498,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,Z7518,(R u1 Z408 1)⟩,⟨Z1230,Z4731,Z1230,Z1230⟩,⟨(R Z1945 u40 40),Z5745,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2773,Z6684,Z2773,Z2773⟩⟩,⟨⟨Z593,Z3883,Z7646,Z593⟩,⟨Z1388,Z4854,Z1388,Z1388⟩,⟨(R u106 Z2179 106),Z6060,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2893,Z6833,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3237,Z7061,(R u65 Z63 65)⟩,⟨(R u20 Z996 20),(R Z4186 u78 78),Z7835,(R u20 Z996 20)⟩,⟨(R u93 Z1533 93),(R Z5121 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6396,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z270,Z3491,Z7318,Z270⟩,⟨Z1148,Z4535,Z1148,Z1148⟩,⟨(R u103 Z1808 103),Z5501,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2558 113),Z6542,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3735,(R Z7556 u64 64),Z488⟩,⟨(R u29 Z1267 29),(R Z4754 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5856,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2791,Z6725,Z2791,Z2791⟩⟩,⟨⟨(R u16 Z682 16),Z4008,(R Z7681 u64 64),(R u16 Z682 16)⟩,⟨Z1413,Z4890,Z1413,Z1413⟩,⟨Z2209,Z6126,Z2209,Z2209⟩,⟨(R u106 Z2989 106),Z6867,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3300,Z7122,(R u1 Z100 1)⟩,⟨(R u20 Z1015 20),Z4351,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u93 Z1590 93),(R Z5143 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2411 109),Z6430,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u15 Z317 15),Z3540,Z7351,(R u15 Z317 15)⟩,⟨Z1181,Z4584,Z1181,Z1181⟩,⟨(R Z1841 u40 40),Z5579,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2615 113),Z6580,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z542,Z3813,Z7582,Z542⟩,⟨Z1329,Z4804,Z1329,Z1329⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5982,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u103 Z2833 103),Z6768,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4047,Z7716,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z4916 u78 78),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2237,Z6192,Z2237,Z2237⟩,⟨Z3043,Z6894,Z3043,Z3043⟩⟩⟩,⟨⟨⟨Z141,Z3323,Z7183,Z141⟩,⟨Z1096,Z4416,Z1096,Z1096⟩,⟨(R Z1656 u80 80),(R Z5179 u78 78),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2508 113),Z6466,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3596,Z7498,(R u16 Z361 16)⟩,⟨(R u20 Z1206 20),Z4693,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u104 Z1861 104),Z5666,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2713 113),(R Z6651 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z569,Z3860,(R Z7622 u64 64),Z569⟩,⟨Z1357,Z4832,Z1357,Z1357⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6018,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2871,Z6807,Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4115,Z7736,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5023,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u106 Z2272 106),Z6252,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3068 60),Z6965,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 Z3077 60) u64 64),Z6977,(R u1 Z18 1)⟩,⟨Z908,(R Z4134 u78 78),Z7754,Z908⟩,⟨(R u93 Z1488 93),Z5049,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2281 106),Z6272,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z163,Z3335,Z7204,Z163⟩,⟨Z1113,Z4430,Z1113,Z1113⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5186 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6476,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z380,Z3619,Z7503,Z380⟩,⟨(R u20 Z1212 20),Z4703,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5693,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,Z6660,Z2734,Z2734⟩⟩,⟨⟨Z574,Z3868,(R Z7631 u64 64),Z574⟩,⟨Z1368,Z4838,Z1368,Z1368⟩,⟨(R u106 Z2164 106),(R Z6028 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u104 Z2876 104),Z6816,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩⟩,⟨⟨⟨Z35,Z3198,Z7022,Z35⟩,⟨(R Z983 u84 84),(R Z4168 u78 78),(R Z7796 u64 64),(R Z983 u84 84)⟩,⟨(R u29 Z1504 29),(R Z5105 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6374,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3417,Z7272,(R u65 Z226 65)⟩,⟨Z1136,Z4496,Z1136,Z1136⟩,⟨(R u106 Z1755 106),Z5459,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2531 49),Z6512,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z455,Z3672,Z7524,Z455⟩,⟨Z1241,Z4738,Z1241,Z1241⟩,⟨(R u104 Z1954 104),Z5779,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨Z605,(R Z3978 u78 78),(R Z7659 u64 64),Z605⟩,⟨Z1395,Z4862,Z1395,Z1395⟩,⟨(R u106 Z2184 106),Z6080,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2933 113),Z6841,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3246,Z7089,(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),Z4318,(R Z7841 u64 64),(R u20 Z1001 20)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5127 u78 78),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6403,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z289,Z3508,(R Z7331 u64 64),Z289⟩,⟨Z1167,Z4547,Z1167,Z1167⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨(R u49 Z2587 49),Z6552,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z501 106),Z3758,Z7564,(R u106 Z501 106)⟩,⟨(R u93 Z1293 93),(R Z4759 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),Z5956,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,Z6736,Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4029,(R Z7687 u64 64),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u20 Z1421 20),Z4897,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨Z2999,Z6872,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3311 u124 124),Z7138,(R u65 Z115 65)⟩,⟨(R u29 Z1056 29),Z4364,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1628 u64 64),(R Z5151 u78 78),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6440,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z3572,Z7381,(R u103 Z333 103)⟩,⟨Z1195,Z4603,Z1195,Z1195⟩,⟨(R u104 Z1850 104),Z5603,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6596,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z558,Z3826,(R Z7587 u64 64),Z558⟩,⟨Z1341,Z4812,Z1341,Z1341⟩,⟨(R u104 Z2069 104),Z5992,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2847,Z6793,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z792 16),Z4066,Z7721,(R u16 Z792 16)⟩,⟨(R Z1460 u84 84),Z4961,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨(R Z3048 u124 124),Z6925,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 (R u29 Z3124 29) 45),Z6987,(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R Z4142 u78 78),Z7761,(R Z930 u84 84)⟩,⟨(R u93 Z1492 93),(R Z5090 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2298 45),(R Z6292 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z178,Z3352,Z7216,Z178⟩,⟨Z1118,Z4451,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6486,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3635,Z7508,(R u104 Z389 104)⟩,⟨Z1216,Z4708,Z1216,Z1216⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5700,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2749,Z6668,Z2749,Z2749⟩⟩,⟨⟨Z579,Z3876,Z7638,Z579⟩,⟨Z1376,Z4844,Z1376,Z1376⟩,⟨(R u106 Z2171 106),Z6047,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u104 Z2880 104),Z6820,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3208,Z7027,(R u1 Z39 1)⟩,⟨Z988,(R Z4172 u78 78),(R Z7822 u64 64),Z988⟩,⟨(R u29 Z1508 29),(R Z5111 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z247,Z3456,Z7284,Z247⟩,⟨Z1140,Z4510,Z1140,Z1140⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6520,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z471,Z3718,Z7533,Z471⟩,⟨(R Z1249 u84 84),Z4742,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u104 Z1966 104),Z5788,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2782,(R Z6710 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z612 u80 80),Z3992,(R Z7672 u64 64),(R Z612 u80 80)⟩,⟨Z1403,Z4867,Z1403,Z1403⟩,⟨(R u106 Z2188 106),(R Z6098 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z87,Z3261,Z7096,Z87⟩,⟨(R u20 Z1005 20),Z4326,(R Z7847 u64 64),(R u20 Z1005 20)⟩,⟨(R u29 Z1566 29),(R Z5133 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z6410,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z296,Z3527,Z7337,Z296⟩,⟨Z1172,Z4556,Z1172,Z1172⟩,⟨Z1827,Z5538,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6562,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3762,Z7571,(R u15 Z518 15)⟩,⟨Z1315,(R Z4766 u78 78),Z1315,Z1315⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5964,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2823 103),Z6743,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4034,Z7698,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u60 Z1426 60),(R Z4907 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2224,Z6164,Z2224,Z2224⟩,⟨(R u60 Z3007 60),(R Z6877 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3315 u124 124),Z7156,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4374,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1643,(R Z5156 u78 78),Z1643,Z1643⟩,⟨(R u104 Z2475 104),Z6450,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z347 u79 79),Z3578,Z7390,(R Z347 u79 79)⟩,⟨Z1199,Z4614,Z1199,Z1199⟩,⟨Z1854,Z5613,Z1854,Z1854⟩,⟨(R (R Z2676 u84 84) u124 124),Z6632,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z562,Z3830,Z7598,Z562⟩,⟨Z1348,Z4817,Z1348,Z1348⟩,⟨(R u104 Z2073 104),Z6004,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6800,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z797 16),Z4079,(R Z7726 u64 64),(R u16 Z797 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z4978,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),(R Z6232 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3055 60),Z6947,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3151 93) 109),Z6994,(R u65 Z26 65)⟩,⟨Z934,(R Z4147 u78 78),Z7780,Z934⟩,⟨(R u93 Z1496 93),(R Z5096 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6355,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3373,Z7233,(R Z188 u84 84)⟩,⟨Z1122,Z4462,Z1122,Z1122⟩,⟨(R Z1733 u42 42),Z5426,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2522,(R Z6492 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u104 Z398 104),Z3642,Z7515,(R u104 Z398 104)⟩,⟨(R u20 Z1220 20),Z4719,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1941,Z5723,Z1941,Z1941⟩,⟨Z2764,Z6678,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z583 16),Z3880,(R Z7642 u64 64),(R u16 Z583 16)⟩,⟨Z1383,Z4849,Z1383,Z1383⟩,⟨(R u106 Z2176 106),Z6054,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2884,Z6826,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3233 u64 64),(R Z7036 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z993 20),(R Z4182 u78 78),Z7828,(R u20 Z993 20)⟩,⟨(R u93 Z1528 93),(R Z5116 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6390,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z267,Z3465,Z7309,Z267⟩,⟨Z1145,Z4519,Z1145,Z1145⟩,⟨(R Z1791 u39 39),Z5480,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6532 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3725,Z7552,(R Z482 u42 42)⟩,⟨Z1254,Z4749,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5810,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2786,Z6718,Z2786,Z2786⟩⟩,⟨⟨(R Z617 u80 80),Z4002,(R Z7677 u64 64),(R Z617 u80 80)⟩,⟨Z1408,Z4874,Z1408,Z1408⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,⟨(R u106 Z2978 106),(R Z6855 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3294,Z7113,(R u1 Z91 1)⟩,⟨(R u20 Z1009 20),Z4334,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u93 Z1580 93),(R Z5138 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6424,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩⟩,⟨⟨Z300,Z3533,Z7346,Z300⟩,⟨Z1178,Z4571,Z1178,Z1178⟩,⟨Z1834,Z5554,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6574,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3773,Z7576,(R u15 Z531 15)⟩,⟨Z1323,Z4801,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5976,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u103 Z2830 103),Z6757,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4043,(R Z7704 u64 64),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u20 Z1430 20),(R Z4911 u78 78),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2232,Z6184,Z2232,Z2232⟩,⟨Z3037,Z6887,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3319,(R Z7169 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),Z4403,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1653 u80 80),(R Z5163 u78 78),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2505 49),Z6456,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z356,Z3593,Z7494,Z356⟩,⟨Z1203,Z4675,Z1203,Z1203⟩,⟨Z1858,Z5645,Z1858,Z1858⟩,⟨(R (R Z2680 u84 84) u124 124),Z6640,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z3856,Z7618,(R u16 Z566 16)⟩,⟨Z1354,Z4827,Z1354,Z1354⟩,⟨(R u104 Z2082 104),Z6012,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2868,Z6804,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4103,(R Z7732 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1473 29),Z5007,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u42 42),Z6246,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u60 Z3062 60),Z6956,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3181 u64 64),Z7007,(R u65 Z30 65)⟩,⟨(R u20 Z944 20),(R Z4154 u78 78),Z7785,(R u20 Z944 20)⟩,⟨Z1500,(R Z5101 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3382,Z7243,(R Z192 u84 84)⟩,⟨Z1132,Z4490,Z1132,Z1132⟩,⟨(R Z1737 u42 42),Z5438,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2527 49),Z6500,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3649,Z7519,(R u65 Z434 65)⟩,⟨Z1231,Z4732,Z1231,Z1231⟩,⟨(R Z1946 u40 40),Z5746,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2774,(R Z6688 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z594,Z3884,(R Z7651 u64 64),Z594⟩,⟨Z1389,Z4855,Z1389,Z1389⟩,⟨(R u106 Z2180 106),Z6062,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2895 49),Z6834,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3242,Z7066,(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R Z4187 u78 78),(R Z7836 u64 64),(R u20 Z997 20)⟩,⟨(R u93 Z1535 93),(R Z5122 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),(R Z6398 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z273,Z3495,Z7320,Z273⟩,⟨Z1154,Z4536,Z1154,Z1154⟩,⟨(R u103 Z1809 103),Z5502,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z6544,Z2575,Z2575⟩⟩,⟨⟨(R u106 Z489 106),Z3737,Z7558,(R u106 Z489 106)⟩,⟨(R u93 Z1281 93),(R Z4755 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5864,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2794,Z6726,Z2794,Z2794⟩⟩,⟨⟨(R u16 Z685 16),Z4012,Z7683,(R u16 Z685 16)⟩,⟨(R u20 Z1415 20),Z4892,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2210,Z6132,Z2210,Z2210⟩,⟨Z2990,(R Z6868 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3304,Z7125,(R u1 Z101 1)⟩,⟨Z1042,Z4352,Z1042,Z1042⟩,⟨(R u93 Z1592 93),(R Z5144 u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6432,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3563,Z7353,(R Z323 u39 39)⟩,⟨Z1182,Z4587,Z1182,Z1182⟩,⟨(R u104 Z1845 104),Z5580,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2616 113),Z6582,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z546,Z3816,Z7583,Z546⟩,⟨Z1330,Z4807,Z1330,Z1330⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5984,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2835,Z6772,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z4050 u78 78),(R Z7717 u64 64),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1440,(R Z4917 u78 78),Z1440,Z1440⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨Z3044,Z6895,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3325,Z7186,(R u20 Z158 20)⟩,⟨Z1102,Z4418,Z1102,Z1102⟩,⟨(R Z1657 u80 80),(R Z5181 u78 78),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2509 113),Z6468,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3613,Z7499,(R u16 Z364 16)⟩,⟨(R u20 Z1207 20),Z4694,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u104 Z1862 104),Z5667,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2714 113),(R Z6652 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3861,Z7625,(R u16 Z570 16)⟩,⟨Z1358,Z4833,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6020,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u104 Z2872 104),Z6811,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4118,(R Z7740 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1484 93),Z5024,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z6254,Z2273,Z2273⟩,⟨(R u60 Z3072 60),Z6966,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41883 ok41883)
