import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s28272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918817891968114712) (lf 57349) (lf 57349)) (node (lf 1297054836638056472) (lf 1130517864806744072) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1679437) (lf 8560181037701221892104) (lf 1679437) (lf 1679437)) (node (lf 909359) (lf 8560172045895129923620) (lf 909359) (lf 909359))) (node (node (lf 40133852209159) (lf 13422362691) (lf 40133852209159) (lf 40133852209159)) (node (lf 12148170899) (lf 108862053597216) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262711205908) (lf 738668406630514702) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7047159865) (lf 9076680890955053170744) (lf 7047159865) (lf 7047159865))) (node (node (lf 1220629) (lf 85764994334748) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 1130538759554515012) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 8560027921910960783380) (lf 1827027) (lf 1827027)) (node (lf 3473695) (lf 1153052359779008582) (lf 3473695) (lf 3473695))) (node (node (lf 31337759301641) (lf 1008918473160097832) (lf 31337759301641) (lf 31337759301641)) (node (lf 1026932878649893058) (lf 6051198663690790535176) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8929278100447367282850) (lf 891813885987192864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597))) (node (node (node (lf 1335435) (lf 1135014318951071772) (lf 1335435) (lf 1335435)) (node (lf 98967120789636) (lf 1130511268005314572) (lf 98967120789636) (lf 98967120789636)) (node (lf 130305886822541) (lf 1153049057083326472) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248886993) (lf 1153035864822644772) (lf 17248886993) (lf 17248886993))) (node (node (lf 9597722763) (lf 918844288233209928) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 17181925408) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881991) (lf 8781388847497343172622) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 9003056044246666379320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 1130531063778312272) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 8560262109091584475156) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 1153052360450097232) (lf 3391789) (lf 3391789))) (node (node (lf 101715094462601) (lf 14362001454) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933166964805) (lf 8707538817509052563464) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 972886377069330464) (lf 15906676933) (lf 15906676933)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 4496670764) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 1130517865209397262) (lf 31338833174565) (lf 31338833174565)) (node (lf 1504246260973486094) (lf 1071933684510359564) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 958517) (lf 1153055656032239652) (lf 958517) (lf 958517))) (node (node (lf 13758603405) (lf 85772107743256) (lf 13758603405) (lf 13758603405)) (node (lf 31339772796967) (lf 1130511269750145062) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 7969930266636251168782) (lf 6510288983) (lf 6510288983)) (node (lf 3293443) (lf 9076734940747651481668) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 112160789856286) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074909) (lf 1130533264412213352) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401323032608) (lf 8560027923010472411158) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3424567) (lf 8781713156148537688168) (lf 3424567) (lf 3424567))) (node (node (lf 1302683) (lf 138550679928886) (lf 1302683) (lf 1302683)) (node (lf 48933703852041) (lf 7674584199774221926408) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 140751984590880) (lf 16040927463) (lf 16040927463)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 112155286855726) (lf 2617368583) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 1130537656821645332) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1712329) (lf 7969876222341210996748) (lf 1712329) (lf 1712329)) (node (lf 7986667575) (lf 8707836071577133973542) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026907785) (lf 7379517368183718068248) (lf 14026907785) (lf 14026907785)) (node (lf 100617327796375) (lf 1130534360702631992) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 7674521155976508391444) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162383) (lf 7969930297422576746566) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 1135006070465789992) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819284126) (lf 5460866824533992112136) (lf 12819284126) (lf 12819284126)) (node (lf 843811) (lf 828752495148040224) (lf 843811) (lf 843811)) (lf 3293511)) (node (node (lf 8117414155484147122316) (lf 138005084799003) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455598217) (lf 7674674271766769500168) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535279146) (lf 7969741127546529169444) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 1008889885857701912) (lf 286739) (lf 286739)) (node (lf 303139) (lf 1130533257969762312) (lf 303139) (lf 303139)) (node (lf 44535388872717) (lf 7969930263337716285448) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 8560181053094384680996) (lf 1958125) (lf 1958125))) (node (node (lf 9740205152082650513412) (lf 13690830915) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 118753161642011) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1062927584633028622) (lf 1761367) (lf 1761367)) (node (lf 13872483031964266987576) (lf 7969930289725995352120) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 29139004497941) (lf 10469359644) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416630964) (lf 936857584546742342) (lf 12416630964) (lf 12416630964)) (node (lf 2056395) (lf 7969822183543728963604) (lf 2056395) (lf 2056395)) (node (lf 3244321) (lf 8707836094666878156880) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233365) (lf 12214255660) (lf 48930482233365) (lf 48930482233365)) (node (lf 1026932878448541828) (lf 7305577260705321746440) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 1062950674377408544) (lf 7047258181) (lf 7047258181)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 1130522263121756172) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854109071898132620) (lf 1153052355618258952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153052362330144976) (lf 9002983975657512042532) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1155085) (lf 1135017070347386952) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 891802896575283236) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 7674593210272011567118) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 9076897063737167347768) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810733705035423890) (lf 7896125283639350624284) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 2056381) (lf 1130537660848177232) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1153051256911921172) (lf 16980353229) (lf 16980353229)) (node (lf 3522861) (lf 8781695132953935151192) (lf 3522861) (lf 3522861))) (node (node (lf 119307280490633) (lf 1135024762163740718) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729796874311) (lf 747672307484590088) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 140750776483872) (lf 15369543845) (lf 15369543845)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 1597484) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 1130537656418992142) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436448841) (lf 7305649320498383061004) (lf 5436448841) (lf 5436448841)) (node (lf 138554908754148) (lf 8707691956389057855526) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 2080497675) (lf 7379409281792660979736) (lf 2080497675) (lf 2080497675)) (node (lf 65424767508503) (lf 1130531060959739942) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 1153035863346249742) (lf 6510288969) (lf 6510288969)) (node (lf 3547567) (lf 8781623064364780814404) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834835) (lf 9298077834343338311710) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107741) (lf 140754334580840) (lf 8389107741) (lf 8389107741)) (node (lf 141302345490641) (lf 8781478923887937257494) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 1153055660595642472) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 112163608428616) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912455614661) (lf 9002749773083725561864) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1108013059601661984) (lf 16577847527) (lf 16577847527)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 137998775877654) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 8560226075896518934540) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 9003056034351061729318) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 891820483057057819) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 1153003977911222292) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211543) (lf 9076734941847163109446) (lf 3211543) (lf 3211543))) (node (node (lf 7896026205551489900690) (lf 963870381587218472) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 680003) (lf 7305541231908302716936) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 1062939679260966944) (lf 1990885) (lf 1990885)) (lf 3391821)) (node (node (lf 10551816850933027127318) (lf 1130485978969063432) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 119311039013001) (lf 8781478916191355863048) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 1153012775078117412) (lf 1941613) (lf 1941613)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 878288799225069596) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 1130538755527983112) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 9076734907762302648328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248936145) (lf 9076689887159191650340) (lf 17248936145) (lf 17248936145))) (node (node (lf 10268778631) (lf 14362894422) (lf 10268778631) (lf 10268778631)) (node (lf 64325255864341) (lf 138004547862560) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 6125057700878335901710) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 9076734934150581715000) (lf 2056435) (lf 2056435))) (node (node (lf 3557007381) (lf 7379508363183486566428) (lf 3557007381) (lf 3557007381)) (node (lf 516157) (lf 1130531063107223622) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 7674728321559367811092) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 1153040265822011472) (lf 3227941) (lf 3227941))) (node (node (lf 31338296188937) (lf 15033172012) (lf 31338296188937) (lf 31338296188937)) (node (lf 118210990497927) (lf 8707529810309797806088) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 936856480001851424) (lf 7852564549) (lf 7852564549)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 1134993975838007326) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1130537656284774412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436432399) (lf 1152999579327774732) (lf 5436432399) (lf 5436432399)) (node (lf 16443662547) (lf 8781695104366632828964) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474035109892) (lf 1008918479804039244) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702322458773) (lf 1130531060825522212) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1153012773601722382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 7969885260326791331908) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1237015) (lf 10603560990) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 1130533263338471512) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1044917583901622294) (lf 15101321375) (lf 15101321375)) (node (lf 3522863) (lf 9003074076237361938520) (lf 3522863) (lf 3522863))) (node (node (lf 972861642219094152) (lf 117659824472116) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259986953) (lf 936823494652723208) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1071971067906097184) (lf 7047274567) (lf 7047274567)) (lf 3342691))) (node (node (node (lf 13221666949) (lf 123151745310764) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 1130494775867523092) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513262256791060552) (lf 7231871351402665394188) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 138554908639412) (lf 9076689888258703278118) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10671480967) (lf 918817891967893528) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 1130538757541249062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729113) (lf 8707908115977032499214) (lf 729113) (lf 729113)) (node (lf 3227913) (lf 8707908145663846449220) (lf 3227913) (lf 3227913))) (node (node (lf 118208171548823) (lf 376872) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 1130538762238869612) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 8707800033984021921814) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178821) (lf 9076897092324469669996) (lf 3178821) (lf 3178821))) (node (node (lf 51129237020685) (lf 117661435084876) (lf 51129237020685) (lf 51129237020685)) (node (lf 119311039013063) (lf 7674593206973476683784) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 1108016358136594464) (lf 16577781927) (lf 16577781927)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 140754333909014) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5570600981) (lf 8707836057283482812428) (lf 5570600981) (lf 5570600981)) (node (lf 7986913369) (lf 1153051258119880742) (lf 7986913369) (lf 7986913369))) (node (node (lf 3422740499) (lf 7896107267041817853976) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 1130517868833275972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 1044916484389994516) (lf 761883) (lf 761883)) (node (lf 3375389) (lf 9002983994349209714758) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 14362001448) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 6051171642093026263048) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 828753594659684384) (lf 1990887) (lf 1990887)) (lf 3539277)) (node (node (lf 999886538786652302) (lf 1130504670667014152) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560226109437932765320) (lf 7674728314962298044424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484331) (lf 8560118002699601379364) (lf 16980484331) (lf 16980484331)) (lf 878287699444989976)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 1130484879725854732) (lf 29140078338053) (lf 29140078338053)) (node (lf 130305886871693) (lf 1153040260990173192) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941737) (lf 8707800041680603316260) (lf 1941737) (lf 1941737))) (node (node (lf 900803497552822404) (lf 16912769148) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025196665124454420) (lf 135247849324571) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12617969311018801217558) (lf 7674584203072756809742) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1711436585663037500) (lf 8781623057767711047736) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 99516071190675) (lf 7896026204447548293148) (lf 99516071190675) (lf 99516071190675)) (node (lf 516139) (lf 1130538759688732742) (lf 516139) (lf 516139)) (node (lf 1024093) (lf 8560181044298291658772) (lf 1024093) (lf 1024093)) (node (lf 3260711) (lf 1153049061915164752) (lf 3260711) (lf 3260711))) (node (node (lf 84628054252200188107194376) (lf 12214255662) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8486466154191170060422) (lf 7305586267904576503816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 1098986069003108384) (lf 16443580645) (lf 16443580645)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 109955995164712) (lf 4630618117) (lf 4630618117)) (node (lf 126456052375714) (lf 1130494775464869902) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449698375) (lf 7674521151578461880332) (lf 7449698375) (lf 7449698375)) (node (lf 8389566579) (lf 9076861023945032040484) (lf 8389566579) (lf 8389566579))) (node (node (lf 13758472331) (lf 1135024762163740739) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 1107975676205760539) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 7969885230639977381902) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 100066161770526) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056347) (lf 1130538760896692312) (lf 2056347) (lf 2056347)) (node (lf 53332287299617) (lf 6789140491931134230550) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 1153052360986968152) (lf 3506485) (lf 3506485))) (node (node (lf 237595) (lf 109963377180726) (lf 237595) (lf 237595)) (node (lf 57730333745221) (lf 1107960283042938888) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1044953867785797664) (lf 7449927719) (lf 7449927719)) (lf 3342697))) (node (node (node (lf 1543577607) (lf 548910) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 1130522263658627092) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 7674674273965792755724) (lf 15101206733) (lf 15101206733)) (node (lf 7986896951) (lf 8781587019075087368230) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171593) (lf 900803493190025240) (lf 1171593) (lf 1171593)) (node (lf 105015777091751) (lf 1130517868027969592) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 1153051256509267982) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178765) (lf 9076861041537218084932) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 12080021544) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 140754334629998) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 9076861016248450646038) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342661) (lf 1153056760912593012) (lf 3342661) (lf 3342661))) (node (node (lf 846763051944411276) (lf 138552827412566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 119310502125705) (lf 9002758780282980319240) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282128667113555558440) (lf 140753998102560) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 1008906378532118582) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 107756703186971) (lf 3691421747) (lf 3691421747)) (node (lf 6241689621) (lf 1153052355886694412) (lf 6241689621) (lf 6241689621)) (node (lf 7986683961) (lf 7674728341350577111096) (lf 7986683961) (lf 7986683961))) (node (node (lf 12013707411) (lf 7379409283991684235292) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1130533261996294212) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 6789140490831622602772) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 9076843028238220197958) (lf 3522845) (lf 3522845))) (node (node (lf 48929945346069) (lf 963880277192015912) (lf 48929945346069) (lf 48929945346069)) (node (lf 5167947781) (lf 8781289765007005958152) (lf 5167947781) (lf 5167947781)) (node (lf 1925315) (lf 1071947978161569824) (lf 1925315) (lf 1925315)) (lf 3539279)) (node (node (lf 18144022470681) (lf 891787497707888648) (lf 18144022470681) (lf 18144022470681)) (node (lf 630859) (lf 9002893888271801679880) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 1153022670682914852) (lf 1957999) (lf 1957999)) (lf 10939990040))))) (node (node (node (node (node (lf 155653) (lf 918841536568459288) (lf 155653) (lf 155653)) (node (lf 10625756950164884652056) (lf 972852292208517128) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535388921925) (lf 8707754990291166740488) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040935654) (lf 9076680879959936892964) (lf 16040935654) (lf 16040935654))) (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388627) (lf 138001997414432) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063285182484) (lf 747675606019473422) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1693418338862825560) (lf 1153029269094957112) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15944596496403) (lf 10469343260) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825639449) (lf 140750642249755) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 6789149498030877360148) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 1153055658313941062) (lf 3490079) (lf 3490079))) (node (node (lf 48929945346057) (lf 1135019264605519912) (lf 48929945346057) (lf 48929945346057)) (node (lf 918844288368394372) (lf 6124985639985762959368) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 936849882931986464) (lf 1876069) (lf 1876069)) (lf 3473749))) (node (node (node (lf 1597579) (lf 86865915248670) (lf 1597579) (lf 1597579)) (node (lf 125356406513826) (lf 1130512367516958732) (lf 125356406513826) (lf 125356406513826)) (node (lf 8707854109071898132676) (lf 8781713103371979554824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105577) (lf 8560262117887677497380) (lf 2105577) (lf 2105577))) (node (node (lf 11476770955) (lf 963880282359513160) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 1130494776941264932) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 9002749776382260445198) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513900345131228) (lf 9076843020541638803512) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339626117) (lf 138548935098396) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 1130533262801600592) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 8781623037976501747732) (lf 15101305037) (lf 15101305037)) (node (lf 3440941) (lf 1153055658985029712) (lf 3440941) (lf 3440941))) (node (node (lf 119307280507017) (lf 15033172014) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729259987013) (lf 8781325793804024987656) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 1044943972181000224) (lf 15906676901) (lf 15906676901)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 98960543219756) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1130531059349127182) (lf 22542605918217) (lf 22542605918217)) (node (lf 1504262754050588686) (lf 1107962482066194444) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8389566517) (lf 7674674288259443916838) (lf 8389566517) (lf 8389566517))) (node (node (lf 112710479093893) (lf 7379400274593406222360) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638441930791) (lf 1130512369261789222) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348761) (lf 8560226076996030562318) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 1153035866970128452) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 117658348077086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389107765) (lf 1130534363923857512) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401054597152) (lf 7305658333195195957270) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506487) (lf 9076861061328427384936) (lf 3506487) (lf 3506487))) (node (node (lf 1269907) (lf 7527172402059630149686) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 7969732104954111623176) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1062977062656868384) (lf 16577798375) (lf 16577798375)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 138546787147822) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 140747891441684) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1843409) (lf 1153029266142167052) (lf 1843409) (lf 1843409)) (node (lf 135805928259798) (lf 8781623047872106397734) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1712269) (lf 8264961083723387158552) (lf 1712269) (lf 1712269)) (node (lf 105015642742935) (lf 1130537659237564472) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 7969669061156398088212) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490067) (lf 8560226107782356140102) (lf 3490067) (lf 3490067))) (node (node (lf 118209782145159) (lf 12214255656) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 5534653800828964536328) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 891802890870751264) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663)) (node (node (lf 1302559) (lf 1130480481410842632) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 7969822176946659196936) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913529116033048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1130534357481406472) (lf 319523) (lf 319523)) (node (lf 59928820162573) (lf 8560226073697495678984) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936169) (lf 8707755005684329529380) (lf 17248936169) (lf 17248936169))) (node (node (lf 79791760605869319544422404) (lf 13691805772) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 29140480991253) (lf 118757658394656) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 1071934784021987342) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338057388088) (lf 8560226100085774745656) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1946361877) (lf 918820090991198236) (lf 1946361877) (lf 1946361877)) (node (lf 101717040857240) (lf 1130517868967493702) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224371956932425629850) (lf 8560117993903508357140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277089) (lf 8781623070961850581072) (lf 3277089) (lf 3277089))) (node (node (lf 31337759285257) (lf 13422362668) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 7674512142180183867400) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1107986671322202144) (lf 7047258149) (lf 7047258149)) (lf 3408215))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1130531059214909452) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 9076897037348888281096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 9076770951952484466724) (lf 1990771) (lf 1990771))) (node (node (lf 24740957888523) (lf 963882476215304259) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025317) (lf 1130512369127571492) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 8560036925811680657422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 25636552814) (lf 1153055657374416952) (lf 25636552814) (lf 25636552814))) (node (node (lf 810731505810817156) (lf 10603528222) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564851) (lf 1130538760359821392) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 828744798566613014) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 9003056061838852423768) (lf 3359023) (lf 3359023))) (node (node (lf 119309428007061) (lf 100067638165556) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535120453641) (lf 828737101985218568) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 972891874627551264) (lf 1892455) (lf 1892455)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 109964249595948) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 140754333843470) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223437) (lf 7674584201973245181964) (lf 6510223437) (lf 6510223437)) (node (lf 1135041812513980596) (lf 1153022670817132582) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3154370575) (lf 810731499300388888) (lf 3154370575) (lf 3154370575)) (node (lf 34638307581975) (lf 1130533259983028262) (lf 34638307581975) (lf 34638307581975)) (node (lf 794713) (lf 8560262105793049591822) (lf 794713) (lf 794713)) (node (lf 3383707) (lf 9002983993249698086980) (lf 3383707) (lf 3383707))) (node (node (lf 118207768879251) (lf 98959536521256) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 1130534364192292972) (lf 12685058205) (lf 12685058205)) (node (lf 123709890961617) (lf 9002839852772854530070) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522875) (lf 1153056760107286632) (lf 3522875) (lf 3522875))) (node (node (lf 33537319477261) (lf 117661166649416) (lf 33537319477261) (lf 33537319477261)) (node (lf 119310502125765) (lf 1153011673687425032) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 140753058463776) (lf 16040911047) (lf 16040911047)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 900818886352986164) (lf 9597689991) (lf 9597689991)) (node (lf 34637770711055) (lf 1130522263792844822) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973368901) (lf 8781587004781436207116) (lf 5973368901) (lf 5973368901)) (node (lf 135805122822326) (lf 1153049059096592422) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1543675923) (lf 123155503644696) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 891820488761327684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866572952) (lf 828743699054985236) (lf 123159866572952) (lf 123159866572952)) (node (lf 3277079) (lf 1153035867104346182) (lf 3277079) (lf 3277079))) (node (node (lf 7896026202252887867526) (lf 1008906378532012072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1614019) (lf 7674476113383164837896) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1071946878649925664) (lf 1876163) (lf 1876163)) (lf 3440973)) (node (node (lf 10551816850933027127310) (lf 137997836353544) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 128107668906121) (lf 9076626821371245559816) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 7305739405685070168100) (lf 68726792233005) (lf 68726792233005)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 10469269532) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 140747891343368) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947084) (lf 1153035862943596552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2105583) (lf 1153030367264423972) (lf 2105583) (lf 2105583))) (node (node (lf 10268778629) (lf 15033720928) (lf 10268778629) (lf 10268778629)) (node (lf 64324987297813) (lf 138004682096672) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 6789140487533087719438) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056427) (lf 1153035866164822072) (lf 2056427) (lf 2056427))) (node (node (lf 3556941829) (lf 7527082315773431414812) (lf 3556941829) (lf 3556941829)) (node (lf 499763) (lf 1130533262130511942) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 8560172037099036901396) (lf 8389402717) (lf 8389402717)) (node (lf 3309861) (lf 8707908152260916215888) (lf 3309861) (lf 3309861))) (node (node (lf 48930482233353) (lf 16912449580) (lf 48930482233353) (lf 48930482233353)) (node (lf 1035945575462789314) (lf 1153002877594271752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 972885277557686304) (lf 7852564517) (lf 7852564517)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 1135014319085289502) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 140754333827084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747527) (lf 5534689831825006821388) (lf 7449747527) (lf 7449747527)) (node (lf 16443662515) (lf 9003056033251550101540) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797121270128132100) (lf 1135019264605519939) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 1130533259848810532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 7674728318260832927758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050849) (lf 8560181070686570725444) (lf 17249050849) (lf 17249050849))) (node (node (lf 17044108140563) (lf 10603577374) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466539) (lf 1130534362850115672) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1062931982679539734) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 9076861052532334362712) (lf 3375413) (lf 3375413))) (node (node (lf 972878684850667668) (lf 123157382692916) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 48933703852101) (lf 972852292208558088) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 1098992666072973344) (lf 7047274535) (lf 7047274535)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 123158389325868) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 1130504671472320532) (lf 57728185999369) (lf 57728185999369)) (node (lf 123709085556937) (lf 7674593209172499939340) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 1153030367398641702) (lf 2023543) (lf 2023543))) (node (node (lf 86871016292486) (lf 963853888912687128) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104703966975552176150) (lf 140754334040102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 9003056021156922195982) (lf 6510288969) (lf 6510288969)) (node (lf 3260681) (lf 9003056050843736145988) (lf 3260681) (lf 3260681))) (node (node (lf 100615582834823) (lf 109955994992680) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309039) (lf 140754334613612) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191888) (lf 9002947939163911618582) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195205) (lf 1153056760375722092) (lf 3195205) (lf 3195205))) (node (node (lf 85837127663781805736280084) (lf 123158993305676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128107132035271) (lf 7969741112153366380552) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 140753461166112) (lf 15503777959) (lf 15503777959)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 137999715434528) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7852466245) (lf 8781623033578455236620) (lf 7852466245) (lf 7852466245)) (node (lf 7986913337) (lf 9076870032243798425638) (lf 7986913337) (lf 7986913337))) (node (node (lf 5570224147) (lf 9298077831044803428376) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 972885277557686299) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 1062930883167911956) (lf 680011) (lf 680011)) (node (lf 3391773) (lf 1153040265150922822) (lf 3391773) (lf 3391773))) (node (node (lf 18143619768341) (lf 15033172008) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 6124958618387998687240) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 936839987327189024) (lf 1892547) (lf 1892547)) (lf 3408207)) (node (node (lf 999903581552459926) (lf 882780298318929928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8560262142083443769480) (lf 7969876220142187741192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980484325) (lf 8707691955289546227748) (lf 16980484325) (lf 16980484325)) (lf 83567380365336)))) (node (node (node (node (lf 1335431) (lf 900827138327379996) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 137998104789004) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301381) (lf 8707908112678497615880) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248919761) (lf 8781587017975575740452) (lf 17248919761) (lf 17248919761))) (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593222676) (lf 135250333057056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713788950) (lf 7969732108252646506510) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436585662906428) (lf 9002983986652628320312) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 99516339626131) (lf 109961632350236) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 140750777180230) (lf 516123) (lf 516123)) (node (lf 761885) (lf 7969930269934786052116) (lf 761885) (lf 761885)) (node (lf 3309863) (lf 8781713142954398154832) (lf 3309863) (lf 3309863))) (node (node (lf 84122774184073) (lf 963870381587218478) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035945575395639430) (lf 7674521149379438624776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1107993268392067104) (lf 15638241477) (lf 15638241477)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 109964249595944) (lf 2483200005) (lf 2483200005)) (node (lf 126455045701766) (lf 1130504671069667342) (lf 126455045701766) (lf 126455045701766)) (node (lf 5033746447) (lf 882782497342226444) (lf 5033746447) (lf 5033746447)) (node (lf 958579) (lf 1153051257985663012) (lf 958579) (lf 958579))) (node (node (lf 112710479093899) (lf 1135024766928781398) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 1130538757407031332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 8560181040999756775438) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 8560226106682844512324) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 7527091324072197799966) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150015983770) (lf 140751985139800) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401323098192) (lf 7231862349700968775702) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522869) (lf 9076897081329353392216) (lf 3522869) (lf 3522869))) (node (node (lf 253979) (lf 112162400469046) (lf 253979) (lf 253979)) (node (lf 48933166948361) (lf 140746615422984) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 1062968266563715104) (lf 7986798663) (lf 7986798663)) (lf 3457387))) (node (node (node (lf 2617319431) (lf 1597486) (lf 2617319431) (lf 2617319431)) (node (lf 128654337392778) (lf 1130531059751780372) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712333) (lf 8560117989505461846028) (lf 1712333) (lf 1712333)) (node (lf 974935) (lf 9002947947960004640806) (lf 974935) (lf 974935))) (node (node (lf 14026924169) (lf 98966247473176) (lf 14026924169) (lf 14026924169)) (node (lf 101717107859607) (lf 1130522266074546232) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1153052356020912142) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 9003083072441500418116) (lf 3195149) (lf 3195149))) (node (node (lf 118208171532435) (lf 900818886352863272) (lf 118208171532435) (lf 118208171532435)) (node (lf 516143) (lf 1130538762775740532) (lf 516143) (lf 516143)) (node (lf 1153045214564909264) (lf 9003083047152732979222) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162439)) (node (node (lf 990878240020267148) (lf 138553498501216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128106595147913) (lf 1153012773199069192) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 6789149506826970382372) (lf 15638257865) (lf 15638257865)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 1135007169977540662) (lf 13355901063) (lf 13355901063)) (node (lf 7717953587) (lf 107762541953056) (lf 7717953587) (lf 7717953587)) (node (lf 7852302357) (lf 6051198666989325418510) (lf 7852302357) (lf 7852302357)) (node (lf 7852597337) (lf 8560172056890246201400) (lf 7852597337) (lf 7852597337))) (node (node (lf 14161191059) (lf 810733698323644444) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 1130534361507938372) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 7305649324896429572116) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 1153049061244076102) (lf 3359007) (lf 3359007))) (node (node (lf 18143619768329) (lf 1008916274136809512) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926681079912863791333380) (lf 1152999579059339272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1107976775717404704) (lf 1925283) (lf 1925283)) (lf 3244369)) (node (node (lf 53328528793629) (lf 891797947497889800) (lf 53328528793629) (lf 53328528793629)) (node (lf 614411) (lf 1153029265873731592) (lf 614411) (lf 614411)) (node (lf 909419) (lf 7305793448880598712356) (lf 909419) (lf 909419)) (lf 10201096216))))) (node (node (node (node (node (lf 548871) (lf 963853888912908312) (lf 548871) (lf 548871)) (node (lf 1297089471455674396) (lf 1130522262853320712) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 59928551710789) (lf 9002902895471056437256) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960233) (lf 7674737337554715590692) (lf 16040960233) (lf 16040960233))) (node (node (lf 9740061028098481635332) (lf 13690830883) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8929043885775664726162) (lf 114359611818016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262308438036) (lf 891790796242812942) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1693418338862825528) (lf 7674737348549831868472) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1946329107) (lf 918820090991181852) (lf 1946329107) (lf 1946329107)) (node (lf 3825541145) (lf 140750642962500) (lf 3825541145) (lf 3825541145)) (node (lf 2056415) (lf 7969741118750436147220) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 1153056757825585222) (lf 3522847) (lf 3522847))) (node (node (lf 18143619751945) (lf 376876) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412634141899923931268) (lf 6789068426640514777096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 972878680487821344) (lf 7315726437) (lf 7315726437)) (lf 3490133))) (node (node (node (lf 1335443) (lf 810734798842003486) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 1130517865075179532) (lf 125355399856260) (lf 125355399856260)) (node (lf 8117504253868195217548) (lf 9076861008551869251592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908945) (lf 8707836070477622345764) (lf 1908945) (lf 1908945))) (node (node (lf 13624254603) (lf 963880284506996808) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 1130504672546062372) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 9076536752677232869390) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345000124) (lf 1153049060304551992) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6641530511650192507012) (lf 7527172387765978988572) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 1130534362313244752) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 9076770943156391444500) (lf 16980386013) (lf 16980386013)) (node (lf 3457325) (lf 1153056758496673872) (lf 3457325) (lf 3457325))) (node (node (lf 119309428007063) (lf 16912449582) (lf 119309428007063) (lf 119309428007063)) (node (lf 40136939708425) (lf 1153003977105915912) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1071965570347876384) (lf 16443547845) (lf 16443547845)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 1335340) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1130533258372415502) (lf 57727112241189) (lf 57727112241189)) (node (lf 1504262753647902734) (lf 140746883858444) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104664576181) (lf 7969822193439333613606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918820095354028164) (lf 8264843990133075312664) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772698647) (lf 1130517866820010022) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 8707800029585975410702) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 8560262135479863541828) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546404981246148614) (lf 123155906297886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 1130537662458789992) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 8560036930209727168534) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359035) (lf 9076870068527682142312) (lf 3359035) (lf 3359035))) (node (node (lf 1269899) (lf 7896107283534492270646) (lf 1269899) (lf 1269899)) (node (lf 57730333745161) (lf 8560027915313891016712) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1071984262045827104) (lf 15638257863) (lf 15638257863)) (lf 3375481))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 140754333892628) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 712787) (lf 7674737324360576057356) (lf 712787) (lf 712787)) (node (lf 135805928259766) (lf 1153040263003439142) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1712265) (lf 109961363914776) (lf 1712265) (lf 1712265)) (node (lf 135801968320663) (lf 1130538758749208632) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687640) (lf 8559964871516177481748) (lf 123159866687640) (lf 123159866687640)) (node (lf 3277077) (lf 8707800060372300988486) (lf 3277077) (lf 3277077))) (node (node (lf 6715326495144419672198) (lf 900819985864507432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 581699) (lf 630578716770140168) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 936838887815544864) (lf 1892581) (lf 1892581)) (lf 3424585)) (node (node (lf 18144022421519) (lf 1130481580922486792) (lf 18144022421519) (lf 18144022421519)) (node (lf 119310502109321) (lf 8560117987306438590472) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 8707610890496253411364) (lf 15906726059) (lf 15906726059)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 1134990677303123992) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 1130537656016338952) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 8707800026287440527368) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927441) (lf 8781541981979301953572) (lf 16040927441) (lf 16040927441))) (node (node (lf 9740205152083657170950) (lf 14362632278) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 31339638464533) (lf 138003205521440) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 1107963581577822222) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 8707800052675719594040) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3556974613) (lf 963856087935991836) (lf 3556974613) (lf 3556974613)) (node (lf 12416630936) (lf 972886377069330459) (lf 12416630936) (lf 12416630936)) (node (lf 1810525) (lf 9002839851673342902292) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 9002983999846767853648) (lf 3178789) (lf 3178789))) (node (node (lf 48929945329673) (lf 13690830892) (lf 48929945329673) (lf 48929945329673)) (node (lf 5839069255) (lf 7969660047360073564168) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 140749836845088) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 872488965) (lf 918821190502998046) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 1130533258238197772) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898083468) (lf 6051171644292049518604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 1153040262869221412) (lf 7986913395) (lf 7986913395))) (node (node (lf 42333143932939) (lf 1008918477656555596) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025301) (lf 936838892849070116) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 8707610878401625505806) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25636552766) (lf 1153056756886061112) (lf 25636552766) (lf 25636552766))) (node (node (lf 810733704834072708) (lf 900806791724859422) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 140754334384208) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 891795194289324054) (lf 16980353181) (lf 16980353181)) (node (lf 3408175) (lf 9076843038133824847960) (lf 3408175) (lf 3408175))) (node (node (lf 119309428007049) (lf 109963242962996) (lf 119309428007049) (lf 119309428007049)) (node (lf 57730333745223) (lf 882780298318970888) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1044949469739221024) (lf 7449944167) (lf 7449944167)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 112161125400620) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 137998641659924) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223433) (lf 8560027917512914272268) (lf 6510223433) (lf 6510223433)) (node (lf 138554908754100) (lf 7674728331454972461094) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 9961448981879698046982) (lf 10200875032) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 1130534359494672422) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288921) (lf 8781623034677966864398) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 9076770969544670511172) (lf 3178761) (lf 3178761))) (node (node (lf 87421443301511) (lf 360488) (lf 87421443301511) (lf 87421443301511)) (node (lf 16980091061) (lf 1130537662727225452) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 7674728322658879438870) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 9076870070726705397868) (lf 3350935) (lf 3350935))) (node (node (lf 51129505521677) (lf 123158724870216) (lf 51129505521677) (lf 51129505521677)) (node (lf 128106595147973) (lf 6789149491433807593480) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1071986461069115424) (lf 16040911015) (lf 16040911015)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 918833285130903604) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 1130531059885998102) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852466259) (lf 9076734909961325903884) (lf 7852466259) (lf 7852466259)) (node (lf 1112522164304265398) (lf 8781713119864653971494) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3422724115) (lf 138548666662936) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 1130512371275055172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 936830091722489876) (lf 761939) (lf 761939)) (node (lf 3408153) (lf 8560262136579375169606) (lf 3408153) (lf 3408153))) (node (node (lf 7896026205551489900678) (lf 13422362664) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1630403) (lf 8559919828922833928200) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1107975676205760544) (lf 1876131) (lf 1876131)) (lf 3457357)) (node (node (lf 10551816850382935736334) (lf 1130493675550572552) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8560262142083443769540) (lf 1153022668803866632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845590604) (lf 7674674287159932289060) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 10940022812) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 140754333794312) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939107644646129676) (lf 8560262102494514708488) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958097) (lf 7969930278730879074340) (lf 1958097) (lf 1958097))) (node (node (lf 13490004101) (lf 15033172035) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337380) (lf 134150821412896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 7231862345302922264590) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 8560262128882793775160) (lf 2072701) (lf 2072701))) (node (node (lf 83417800140907063963435012) (lf 100066027552796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 499739) (lf 1130534361642156102) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 1153029266679037972) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 9003056057440805912656) (lf 3162407) (lf 3162407))) (node (node (lf 48932092911641) (lf 918844280247222316) (lf 48932092911641) (lf 48932092911641)) (node (lf 963880284776317062) (lf 675614713043927048) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 1044942872669356064) (lf 6778560549) (lf 6778560549)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 1335336) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 137998239006734) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436399631) (lf 666609712812425228) (lf 5436399631) (lf 5436399631)) (node (lf 16577880275) (lf 1153049058962374692) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797121271134789636) (lf 1135019269370642508) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9002857885867424759972) (lf 1130534359360454692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 9002893891570336563214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 9002902928456405270596) (lf 17249042656) (lf 17249042656))) (node (node (lf 17044108140551) (lf 98966650126366) (lf 17044108140551) (lf 17044108140551)) (node (lf 2056371) (lf 1130537661385048152) (lf 2056371) (lf 2056371)) (node (lf 123160269340830) (lf 1107967979624333334) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391797) (lf 9003083083436616695896) (lf 3391797) (lf 3391797))) (node (node (lf 972878684850667656) (lf 138550545711156) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729796874309) (lf 1044909887320227848) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 1107999865461932064) (lf 7986864231) (lf 7986864231)) (lf 3211625))) (node (node (node (lf 1105927) (lf 376867) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378440712) (lf 1130512368053829652) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14027432137) (lf 1153012773467504652) (lf 14027432137) (lf 14027432137)) (node (lf 974963) (lf 8560226090190170095654) (lf 974963) (lf 974963))) (node (node (lf 9597722761) (lf 10200907800) (lf 9597722761) (lf 9597722761)) (node (lf 93696104730989123407757334) (lf 1130511270958104632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 1153049057485979662) (lf 6510288921) (lf 6510288921)) (node (lf 3293449) (lf 9076843027138708570180) (lf 3293449) (lf 3293449))) (node (node (lf 118207768879239) (lf 123151745138728) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309023) (lf 1130537662861443182) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 9002983967960930648086) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227973) (lf 1153055660998295662) (lf 3227973) (lf 3227973))) (node (node (lf 85837127663781805736280076) (lf 138552156323916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912455614601) (lf 8560036922513145774088) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1108019656671526944) (lf 1908841) (lf 1908841)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 900819991971561526) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 137999849668640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5973254165) (lf 9076842996352382992396) (lf 5973254165) (lf 5973254165)) (node (lf 7986815065) (lf 1153052357631524902) (lf 7986815065) (lf 7986815065))) (node (node (lf 82814444134824463330082835) (lf 8265105198911463276568) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813353) (lf 1130522266879852612) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558296054108602394) (lf 1107966880112705556) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3440925) (lf 8781695123058330501190) (lf 3440925) (lf 3440925))) (node (node (lf 13745439023113) (lf 16912449576) (lf 13745439023113) (lf 13745439023113)) (node (lf 5167980613) (lf 8559928836122088685576) (lf 5167980613) (lf 5167980613)) (node (lf 1892515) (lf 1044926379994693664) (lf 1892515) (lf 1892515)) (lf 3440975)) (node (node (lf 999903581552459918) (lf 882790748243132424) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262142083443753096) (lf 8560172030501967134728) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16980484301) (lf 9002839860469435924516) (lf 16980484301) (lf 16980484301)) (lf 107212584615960)))) (node (node (node (node (lf 1597575) (lf 963856087936163868) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1130494775330652172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323589) (lf 9003056017858387312648) (lf 130306155323589) (lf 130306155323589)) (node (lf 2105581) (lf 9002947946860493013028) (lf 2105581) (lf 2105581))) (node (node (lf 1006739467) (lf 16913031292) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 138005219033120) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104419557713690646) (lf 8560027918612425900046) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436585126035516) (lf 9076770962947600744504) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 86321931657349) (lf 112160655638556) (lf 86321931657349) (lf 86321931657349)) (node (lf 417835) (lf 140754334302278) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 8560226080294565445652) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 9076861048134287851600) (lf 3326247) (lf 3326247))) (node (node (lf 101715094462613) (lf 13422362670) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646665) (lf 7969669054559328321544) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 140750642249760) (lf 15638241445) (lf 15638241445)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 112163272884264) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1130511268139532302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449665551) (lf 936825693675978764) (lf 7449665551) (lf 7449665551)) (node (lf 1024117) (lf 9076870031144286797860) (lf 1024117) (lf 1024117))) (node (node (lf 10537246853) (lf 1135030259721961539) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424645268) (lf 140754334023716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729175) (lf 9002902898769591320590) (lf 729175) (lf 729175)) (node (lf 3219847) (lf 8707800059272789360708) (lf 3219847) (lf 3219847))) (node (node (lf 47830836371463) (lf 9297978755151535980574) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548349) (lf 140754334449752) (lf 1548349) (lf 1548349)) (node (lf 12986944727638820388896) (lf 7305649325995941199894) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359031) (lf 1153055659521900632) (lf 3359031) (lf 3359031))) (node (node (lf 221203) (lf 117659958689846) (lf 221203) (lf 221203)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1098997064119549984) (lf 7986798631) (lf 7986798631)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 109962102112302) (lf 4764803079) (lf 4764803079)) (node (lf 24741897609229) (lf 1130533258775068692) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 8707691942095406694412) (lf 15101206729) (lf 15101206729)) (node (lf 974903) (lf 1153035864956862502) (lf 974903) (lf 974903))) (node (node (lf 1712271) (lf 7379508360984463310872) (lf 1712271) (lf 1712271)) (node (lf 135802102669479) (lf 1130531062167699512) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441666201) (lf 9076897040647423164430) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244301) (lf 1153055658179723332) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488007) (lf 918833285130780712) (lf 100615985488007) (lf 100615985488007)) (node (lf 516127) (lf 140754334679156) (lf 516127) (lf 516127)) (node (lf 1153045214430691536) (lf 9076897045045469675542) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211591)) (node (node (lf 990895282651873428) (lf 8265060189303468556360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 119311039013061) (lf 7231952413996934955016) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108541542600) (lf 7305658340891777351716) (lf 128108541542600) (lf 128108541542600)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 13422362659) (lf 13356032135) (lf 13356032135)) (node (lf 7717969971) (lf 138001863180320) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262711205956) (lf 675618011578810382) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7852597305) (lf 8707746009480191049784) (lf 7852597305) (lf 7852597305))) (node (node (lf 14161207443) (lf 10469310492) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1130537660042870852) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 7674584206371291693076) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 9076861042636729712710) (lf 3408159) (lf 3408159))) (node (node (lf 31338296188951) (lf 1135017065582231592) (lf 31338296188951) (lf 31338296188951)) (node (lf 125907840344261) (lf 5534689829625983565832) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 140748628738080) (lf 1990851) (lf 1990851)) (lf 3375445)) (node (node (lf 53328528793625) (lf 1130512367248523272) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758980235) (lf 7674737322161552801800) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 7674728330355460833316) (lf 7449960495) (lf 7449960495)) (lf 13087473688))))) (node (node (node (node (node (lf 155659) (lf 963877532842246168) (lf 155659) (lf 155659)) (node (lf 1297089471455658008) (lf 1130531058946473992) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 59928820162629) (lf 1153030365385375752) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936173) (lf 7969885242734605287460) (lf 17248936173) (lf 17248936173))) (node (node (lf 9740205143286557491204) (lf 13691543628) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 138002668584992) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711091220) (lf 1044913185855111182) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1693418338862694456) (lf 9076689898154307928120) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3556941843) (lf 819740897712652316) (lf 3556941843) (lf 3556941843)) (node (lf 101717107974297) (lf 140754334285892) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 7674674278363839266836) (lf 2056403) (lf 2056403)) (node (lf 3211553) (lf 8560262142076933308496) (lf 3211553) (lf 3211553))) (node (node (lf 31338296188949) (lf 12080021548) (lf 31338296188949) (lf 31338296188949)) (node (lf 1026930679425286276) (lf 7231790284410349322248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 1044936275599491104) (lf 7852597349) (lf 7852597349)) (lf 3539285))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 972862741059141644) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707800064226900869260) (lf 1153051256106614792) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105553) (lf 8781623046772594769956) (lf 2105553) (lf 2105553))) (node (node (lf 7453250302387237781643) (lf 1008916280780783688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859493557) (lf 891802890870751259) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 1153011674090078222) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513899808129212) (lf 9076861034940148318264) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 702645114753925252) (lf 8265042150715703230492) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548443) (lf 1098992666072973339) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 9076861015148939018260) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 8707908156658962727000) (lf 3506477) (lf 3506477))) (node (node (lf 101715094446217) (lf 963882476215304238) (lf 101715094446217) (lf 101715094446217)) (node (lf 48933703852103) (lf 738665108095631368) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 1107994367903711264) (lf 16443547813) (lf 16443547813)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 548908) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 1130534357884059662) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 7231862344203410636812) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 8560118003799113007142) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 1130522264866586662) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 9002947934765865107470) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 8707836088069808390212) (lf 3514795) (lf 3514795))) (node (node (lf 87421443301523) (lf 138549069316126) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107757) (lf 1130538761970434152) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 7674674279463350894614) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 9076897090125446414440) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 8265105215404137693238) (lf 1286173) (lf 1286173)) (node (lf 99135164195684672269221896) (lf 8707601867903835865096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1099005860212703264) (lf 15638257831) (lf 15638257831)) (lf 3408249))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 85222217744406) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 7969930265536739541004) (lf 14430134419) (lf 14430134419)) (node (lf 135805928128694) (lf 8707908129171172032550) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 114358739894408) (lf 112160387203096) (lf 114358739894408) (lf 114358739894408)) (node (lf 7010591510958326464662) (lf 140754334187576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374549144) (lf 8707538824106122330132) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162391) (lf 9002947965552190685254) (lf 3162391) (lf 3162391))) (node (node (lf 7895918115861830975622) (lf 918834384642424872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 614467) (lf 6789032397843495747592) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1044925280483049504) (lf 1925349) (lf 1925349)) (lf 3375437)) (node (node (lf 34636831121431) (lf 1130484879457419272) (lf 34636831121431) (lf 34636831121431)) (node (lf 128106595131529) (lf 8707691939896383438856) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9002758795676143108132) (lf 16040943787) (lf 16040943787)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 1135014318682636312) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1107960283042897928) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 9002947931467330224136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958121) (lf 9002902910864219226148) (lf 1958121) (lf 1958121))) (node (node (lf 9740205152083657170948) (lf 14362001475) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 64325255864357) (lf 138004279394336) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 140747018076174) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 9002947957855609290808) (lf 2072827) (lf 2072827))) (node (node (lf 29139004465157) (lf 98966515908636) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416614552) (lf 1130522267014070342) (lf 12416614552) (lf 12416614552)) (node (lf 794717) (lf 7305793440084505690132) (lf 794717) (lf 794717)) (node (lf 3195173) (lf 9076770976141740277840) (lf 3195173) (lf 3195173))) (node (node (lf 48932092846101) (lf 14362001452) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217821732469624815622) (lf 8559955857719852957704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 891820483057057824) (lf 7315693605) (lf 7315693605)) (lf 3473751))) (node (node (node (lf 1409359877) (lf 1008893184392585246) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1130534357749841932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432455) (lf 7674485122781442850828) (lf 5436432455) (lf 5436432455)) (node (lf 16577896691) (lf 8707908128071660404772) (lf 16577896691) (lf 16577896691))) (node (node (lf 42334217805837) (lf 1008918473160097859) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 1130522264732368932) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 8781397854696597929998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25636487230) (lf 7674737355146901635140) (lf 25636487230) (lf 25636487230))) (node (node (lf 810733705035423876) (lf 1008893184392364062) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1564827) (lf 1130531064315183192) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 972859988789952534) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 8781713147352444665944) (lf 3457327) (lf 3457327))) (node (node (lf 828746454143238280) (lf 112162266251316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 48933166964745) (lf 891787497707929608) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1062963868517138464) (lf 7986815079) (lf 7986815079)) (lf 3309923))) (node (node (node (lf 11074183301) (lf 112155286855724) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 1130493676355878932) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395977) (lf 1153011673955860492) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615604) (lf 8781541983078813581350) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10671480971) (lf 900803493189976088) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 1130537658029604902) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729161) (lf 9002983963562884136974) (lf 729161) (lf 729161)) (node (lf 3211529) (lf 1153040265016705092) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 109955994976296) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 1108015261108060268) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 9002902903167637831702) (lf 141302345474257) (lf 141302345474257)) (node (lf 3547567) (lf 1153052362329145452) (lf 3547567) (lf 3547567))) (node (node (lf 33537050976269) (lf 138551887888456) (lf 33537050976269) (lf 33537050976269)) (node (lf 110514274869385) (lf 7305658325498614562824) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1108015258624950304) (lf 16577781959) (lf 16577781959)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1008905279020490804) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 1130534358420930582) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7852417093) (lf 1153035863212032012) (lf 7852417093) (lf 7852417093)) (node (lf 7986913385) (lf 9076861025044543668262) (lf 7986913385) (lf 7986913385))) (node (node (lf 5570207763) (lf 7527172385566955733016) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 936856485035114564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 972858889278324756) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 8781623065464292442182) (lf 3424537) (lf 3424537))) (node (node (lf 7896026205551422750854) (lf 13690830888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1663171) (lf 1152998479547695112) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 140748494503968) (lf 1925351) (lf 1925351)) (lf 3490125)) (node (node (lf 855771350710796430) (lf 1130494775062216712) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7969930299079227113608) (lf 7305793433487435923464) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429720636300764741676) (lf 7969822192339821985828) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 702645109250031640)))) (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (node (lf 55528357437477) (lf 1130481581190922252) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 8781623031379431981064) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919785) (lf 8560226089090658467876) (lf 17248919785) (lf 17248919785))) (node (node (lf 13490135177) (lf 15033983072) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337364) (lf 138005084799008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419557713788998) (lf 7305649321597894688782) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436585663037532) (lf 8707836081472738623544) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 86321931657363) (lf 7527091322972686172188) (lf 86321931657363) (lf 86321931657363)) (node (lf 516147) (lf 1130537660177088582) (lf 516147) (lf 516147)) (node (lf 761933) (lf 7674737328758622568468) (lf 761933) (lf 761933)) (node (lf 3211559) (lf 9076843033735778336848) (lf 3211559) (lf 3211559))) (node (node (lf 48932092846089) (lf 12080021550) (lf 48932092846089) (lf 48932092846089)) (node (lf 1035937878814244998) (lf 6124994647185017716744) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 1062957271447273504) (lf 15906709733) (lf 15906709733)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 109962102112296) (lf 2483134469) (lf 2483134469)) (node (lf 100066766635142) (lf 738668406630473742) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449747471) (lf 1153002877862707212) (lf 7449747471) (lf 7449747471)) (node (lf 2007157) (lf 8781713118765142343716) (lf 2007157) (lf 2007157))) (node (node (lf 10537246859) (lf 1008923977362178134) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759956) (lf 1130537657895387172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 7674737325460087685134) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1153030369411907652) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 9297969747952281223198) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056363) (lf 1108004263508508699) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 140747554947094) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 9076870059731589120088) (lf 3424565) (lf 3424565))) (node (node (lf 972878684850651272) (lf 7527172400960118521908) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 44535120437257) (lf 1062924286098145288) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 140751447654432) (lf 7449927751) (lf 7449927751)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 1335342) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 1130517865612050452) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 7231952416195958210572) (lf 15101206733) (lf 15101206733)) (node (lf 7986896983) (lf 8707800042780114944038) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171597) (lf 10200924184) (lf 1171597) (lf 1171597)) (node (lf 101717107957927) (lf 1130512370469748792) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 9076861011850404134926) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 1153049061109858372) (lf 3326217) (lf 3326217))) (node (node (lf 118209782161559) (lf 819754091852234792) (lf 118209782161559) (lf 118209782161559)) (node (lf 516151) (lf 1130538762373087342) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 9003056025554968707094) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260741) (lf 1153056760509939822) (lf 3260741) (lf 3260741))) (node (node (lf 85837127663780156267462668) (lf 123159664394326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128107668906183) (lf 8707610875103090622472) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047028777) (lf 140753863868448) (lf 7047028777) (lf 7047028777)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 918834384642531382) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 138001057775648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852466197) (lf 9076861010750892507148) (lf 7852466197) (lf 7852466197)) (node (lf 7986815033) (lf 9076897053841562697766) (lf 7986815033) (lf 7986815033))) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 1130531062973005892) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 140747420729364) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 9003056051943247773766) (lf 3490077) (lf 3490077))) (node (node (lf 31337759301653) (lf 918844280247222312) (lf 31337759301653) (lf 31337759301653)) (node (lf 6778626117) (lf 8707502788712033533960) (lf 6778626117) (lf 6778626117)) (node (lf 1990891) (lf 1062940778772611104) (lf 1990891) (lf 1990891)) (lf 3457359)) (node (node (lf 8191210140077751713934) (lf 1130511267736879112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 8707745983091911983112) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 9076626836764408348708) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 83567380381720)))) (node (node (node (node (lf 1204363) (lf 1008892084880957468) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1130504670935449612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724033677) (lf 9076842994153359736840) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941713) (lf 9076734923155465437220) (lf 1941713) (lf 1941713))) (node (node (lf 2885787659) (lf 918844280247222307) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 17181138976) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441748167) (lf 8707601871202370748430) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088509751603462204) (lf 8707908139066776682552) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 99516339658901) (lf 117658213859356) (lf 99516339658901) (lf 99516339658901)) (node (lf 11584834534455200006170) (lf 1130522267685158992) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241755165) (lf 1153035863748902932) (lf 6241755165) (lf 6241755165)) (node (lf 3375401) (lf 1153051260938453072) (lf 3375401) (lf 3375401))) (node (node (lf 119307280507029) (lf 13690830894) (lf 119307280507029) (lf 119307280507029)) (node (lf 44535120453701) (lf 8559964864919107715080) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 936857579513495584) (lf 16443613413) (lf 16443613413)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 10939121708) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1130512367651176462) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1504262754050588742) (lf 1062926485121400844) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 8389566517) (lf 1153052357497307172) (lf 8389566517) (lf 8389566517))) (node (node (lf 13758472325) (lf 1135030264486920288) (lf 13758472325) (lf 13758472325)) (node (lf 1499191) (lf 1130504672680280102) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1153030365788028942) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 9002947964452679057476) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 109961766567966) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 1062977062656868379) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098144) (lf 7674584207470803320854) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3408183) (lf 1153056759033544792) (lf 3408183) (lf 3408183))) (node (node (lf 1286299) (lf 123157516910646) (lf 1286299) (lf 1286299)) (node (lf 57730333810761) (lf 6789140484234552836104) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 1108004263508508704) (lf 6912794663) (lf 6912794663)) (lf 3285391))) (node (node (node (lf 1543626759) (lf 109964249595950) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 1130534358286712852) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 1153022669072302092) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 8560262118987189125158) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155209) (lf 100065759117336) (lf 1155209) (lf 1155209)) (node (lf 135802102669463) (lf 1130533261190987832) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622395033) (lf 675621310113693716) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260685) (lf 1153056757691367492) (lf 3260685) (lf 3260685))) (node (node (lf 118208171532423) (lf 1008905279020367912) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 140754334695542) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 747687700647411744) (lf 827427) (lf 827427)) (lf 3260743)) (node (node (lf 990895282651873420) (lf 9298077857433082495048) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107132035269) (lf 7305739390291907379208) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7674593222366639472676) (lf 7449976939) (lf 7449976939)) (lf 3539325))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 108856349032475) (lf 12282405043) (lf 12282405043)) (node (lf 12544200349672228290580) (lf 6051207674188580175886) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7852466233) (lf 9002893914660080746552) (lf 7852466233) (lf 7852466233))) (node (node (lf 7748434236364146507923) (lf 900805692213231644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 1107993268392067099) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 7969732111551181389844) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 9076870049835984470086) (lf 3440927) (lf 3440927))) (node (node (lf 48930482233367) (lf 963882476215304232) (lf 48930482233367) (lf 48930482233367)) (node (lf 112713432342661) (lf 666607513789169672) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 882806686598234144) (lf 1990819) (lf 1990819)) (lf 3391829)) (node (node (lf 53328528777241) (lf 936833943771676680) (lf 53328528777241) (lf 53328528777241)) (node (lf 1053954476615417994) (lf 7969885227341442498568) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927727) (lf 7969876235535350530084) (lf 7449927727) (lf 7449927727)) (lf 900827138058944536))))))
set_option maxRecDepth 524288 in
private def p28272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66c04c50bb99fa05cc6b250b999fa312c5568d650392230c0ed852709d542de1b58386a16b41ec1c7509381b2424a859c6a11c3142c62ee85690cc542be0f2892ca13b0f9c84e50ad8f9e1b9a855c2c50461428e1b5804d2145023e105808ea153177c2f750a781d60512852c5c506da0f5c82b507ba0f61d82851c42107094286045802f19f93f761b685c307ae3f723d6c7d10f5a158a84fc5c5079a42762cd85dca1370ab43275099855a425e67e908b830a3592817c1a506193f5e105805b011f16f4817408d811a0004047423d85ba08f20cec19d1fad407e1b5908a8d4318bc35086489c2f425c70b4753a03e1d4a84bc6231c414256107823aa12710f464c50919c3a423e3178662a1170144845508d841616fc1184fe18b8e3f82845c3e3070d42260c88d64a06340c41c75087801a00747b65085849616cc0c1808b21071b5c3a687b90bb142067d6875ca0ff003400c907d855a04aa83dc79f0e3541e62818422a0ef15dc301500d8aee1922259c36d079e4032258c4b10a0212ca83ac07d1f7941ce2d2900ea0e30dac7b6506f80b20514001808aa0db05ec6b2506b859a414a834c6810cf637b41568e1ca0cf0d941c78143209e1d7a832c5bb092a0e3a831c08b20c31e7c36a505f834601b404c42ef8b9e01c41cc42ed85da0cac177505d80be07940a1505b8b32177282cc05f013a002a7fec2091ff9414e1059052a0af12941cc4165802200340b250558416091c11790230115414e2d98065046141461b68392a09f1efc37542bd80ee0e5a15cc2bd06460ae2826c52f0aa93eae03e8faaa097128c1c95049936a0d1c4c34d8582da33ac0c68d8482db062c0cb8cee82d305b400c8168a08f411c8248d67049a361a824c25104a63582823cbb51756093c5d35045841a012c1104651860a236a092c0f70249193632885690c9902ee00f80bb1ee5410e292845d20831acc2ac503f8fb61c963e087248e531d3c39442298b5208a2193c5a50c9507d619383210a6207d211fc35f047d40f607b8166843b082401b825f043940ee07b812a8cd71a3c35a46678cce15c433540fd838203f4285455d86d6148c1c4455b8aba13dc2ad47ed8fda1d2e18f874f0e9540e63f387418f961d0281bc36b0b4a0e2281ac6650cc60b9425641df837e077a819c5310aa940c680d808ca05f0b1c118502d80361602815c36b070a003c1ff4f3b9e7619f433d8e9c9e773aa43408f3aa0530d94034838e8ce319cc3388e94a04f01440935025841605ec16680850462408e3d586cca0430224387c70f203f1f44367501d8f561eca80dc75b0f9e1b323f0c7e10fc61df280cc3c3075227f280bcae3051a298280ac63d14c1404e23e90118fb21e063e58780a01f0dac1f2900d808e0e1a31ac5810d2218d4285500b86ca082c38a875b0462197c1c7500980161c343e786b68f931f6434386c38d861f221bdc36306f5401e3e7875aa00b0b1c4b25003841208727ffc6911ffd40061b18589076a0dea7ffc6310a153ff6146858b0076087a7fdc0f7024d3fe61fc851108213dbe1af8f6e9fef06ec1aa813703d13fd60dd8359019607aa7f9c3470bd61a720f9c1c103e51a9e28784c90a7504be29486a6825304a4008812e800f001c001840901613fc610680450b4e0aac1134fef80a20e0a7f6c6cf1fd7002c35ec6bd0d753fa62a08fe78d5e3f9637b87a08ddf1f2c3774fe38b360e027f0c20f05b608f27efc58b04393f1e1b68fc69fbb128c1cc4fdb841e171c11d46698b9e18bc16f86689fb309fc1744f0f80a204aa744cf0f1d123a2c33a8e909e1f3c3c78386791e2d3c3e34086771e1d3f5e07b816a9f970db47e54fd5879a3f227e9c5a900a60e127e8c7d10e1d3f3e31786689f9b0a1c1854fcb894a0f441ca43d387a63f262e28fbe9f8f12941e883989f8b128c33441c58052029e0e280a69f8710344bb4fc186da0e527dfc36d072d3ef61b68fbc9f73007c0b746fb9f721bea7b5c6c50e011dde7b587769f7b174c1cb4fbb8ba208f2229c4530aa93ee63f187a09f6f173c1cdc36d07353ed61b685d307353ece291845308491b763e186dc8dcb1efc37247bd8f861ef239dc52308491b26364873a9f6314941a68faf8d1e1a9a7d6c7d10ea53eae2e9823c8f131f8c3c44fa98de61e8a362c6c50eed1c863eb87209f4f1f543d14fa58f121f8c3e947918f521e427d1c6c30f191d0e3c887a90e853e6e0df8f9a9f4314a42154f9f8e6e1f2c37a4f9d82a206d27cdc52d1f2d3e663a987d10f693e5e1a781de9f2b0d6c4ce4f938c7e0d0c34d4f918fc21f8c3994f8f8aca19927c6c6c70fb93e2e2e486649f131ab47c3c6f70fa53e163f287d51f030d047c04f838422084c19d473d8ce219bc6dc46cb8d961cf41684f818a4218fc34d46f38fae1bca07ec0fd03e51cd63eb87349eff0dbc1b8850a9efb09e414b4f7b897a11942404f7988ca126a7bbc1b90a42074a7bac34b023e07727b9c1df03b60d2c0954f718a421a6a7b7c1c1029e07ca7b6c5a5070d1eae3e787148e631b2439846b98d721eac2b14f6b8f821fa27b4c6af1ecf09d47b2c7e90e5f1f04397472b8fc61caa7b1c0f700513d860e081f48fab1f5c3ea4f5f8fc61bea7aec7eb0e071ea438146f78fc61f82363c6c70ded3d6e2bb8567069e14b40ee86a9023e193a0eec1bf03b9) (q (ReplayFast.packedGroup 6 0x385c70285b106ca0ec40a18489071e1d6c3e786cd010d1aee82e8d648287385c5e0819d0496377c10782531bda050c1c9c2db00f208da0a1ce17178238141d885b106ca06741258ddf1a7e0e4c03a8c99028638540c1848f071e1d6c6b287cf03ca1b348338003010d050e70b8d3f028633f45e0819d04a637b41c981ab20fe38741258ddf21c21a8610788d2872734fc70b8bc1033a092c6ef82531bda08f470f83930cea38521c9cbc120da2f0470b819d04a637b40a18cfd035638141b283b10496377c11e8e1f20ca1d7c3df86eb092a083c2ea8aad100e23c41f88051047608dc2b282bf071205140748029024e02ee29580ba828738141c981430d42387a0a1ce17178206741258ddf00ea32640ba83b1092a050a350ce17178206741258ddf041e094c4698dec87272f040ba80eb1c2e38141d88365033a092c6ef820f04a637b411e8e1f20ca12543af87bf0dd60e1e0a282bf046d08f6107823c833b2f0470b819d073a0ef41d883c51bfa381470a836b070e015402d80591bbe34fc2e99056870f2f0470b819d077a37f41b583c51c2a0ec4702839d0d4201441c385650b4a38741c984a321c11a865e08e17033a0ef46fe83c51c2a0ec4702839d0d4212941b590ea8d432f0467e802f1c2e06741e28e15076238141ce8d3f01d605d435084890946387c35d81450dd61efc38c905320ea377a350ce17178206741e28e15076238141de8dfd073a1a8470f86d300fa377c3a2906a8da7385c5e0819d076238141ce83bd1bfa0dac1ca46a186d6173c82542318fae1dfa0cecbc10da6377c02d86d31bbe1b547cb819d046238545e084891c2e19d433d8e1f1c3a38842548d3f0d4233f486e8dfd0b1200cc84246d38daa3e5c1188fab1c291a863178e1721e21b4c36b82bf0e9a3e2c3dc8e1b0b5a11d46fe86a11c3216142ec46a18b4a1a8236acf97033a12241188e151782385c70283650b6201741c7875b0f9e1b3433d8e1d21e233f470b86751c3e43746fe803309a2022a0cecf97046238545e08e170cea19ec70f8e1d1c4218bc8058ddf0b66016c36a8d3f05be3f3c7c585cf1c36381421e8c9900e6067467e90f10dae1d343dc85d90b0a187470c46d59c2e19d470f867b1c3a402c6ef805b03061b54878808b19fa00cc86e8dfc8dab385c8058ddf0b661b5c36a874d0f3e1d8c38d9053057e3f3c2e78e0520df0d94877500b8ba20b747e74f9784623db68768e148e2b01f47da46bb857e0b3485f8dde8463385c5e0823109121aec2518e1f094a34fc8488ddf20d60b3438a87190f9e1efc36686eb20da41ba118c6bb1782402c8738231214234fc8058bc11c2e2ab47b68e1f0cde388470e908b034a03dc15684e5025604a4326854d00923e5a7b6c2310d76428469f807b20162f0416f909721ed08c635d90a11a7e01ec80581a51c2e1b5c36a90990e9a1e7c6ef87b90e36082c2d98231057e05ac00890ab1c3e0db470b866f1c3a436c6fe83cb1ed9436e70b90d98b121762855c07b033a33f42e790d11f9e0f2c70e847b1bf942865e090a120da43da850ce170daa1e7c38d90991bbe41ac86f9052a1331aec848c20f00fa174c11d500ba01637b2844c20b0461402e80586baa063082c2d990aaa017385c33b8e1f0b9e424235dcbc11c0a01748448e170b620d9435d8489071e1d6c3e786cd20161d843cf871b2062129c87b8e1f0cde38748598ddf041608c415f9099061540c669f8bc11c0a1aec244906d1c2e16c41b28bc100ba40c2805c17103564282469c2dd0ba208e235dce052112234c69f81a50d76387c5e0805d1c2e16c42ea866f1c3a42cc6ef900b0f9e1b3487b8d65030a33f415680f709ce3c3c1f850b385b60c32469c6bb1c3e38148448bc100ba0d9483284950eb61f3c366906d0116234c01781ab19f91aee70290890d760b7c3335097833a425a35dce0521121aec6ef8d3f178241b469f90f71c2e1b543cf871b21b6414a844d0d91bbe37b45e0805d21121b54859879f1c3e1c6c04750899bda2f0484490f7811a2f02859ce170b621b5c3a687b9216543666f68e1721b2385c2d883651782017487b8489071e1d6c3e786cd1bda129c87c8d3ea1ef37b470b90d921ee37b287cc18101193eee03c820f05ca3eea87bc5d12123385c33e9090a1eb43cc70b50eda1da385a369c05921e21b4c86a50e5841e43927d5ce17041e3eac16e90f38cea387a878c02f031a022a877c48f071d43b63408deca1d701ec1ca50e98356139a873c05b21ce083c6ef478d8f1a1f2c3cb50e780b601646ef8d3f21cb0b6c7d550e380ee0e6a870c66f1c3d437e86d8e1ea1bb18bc2d2909aa1b70afc333423d8ba208f286cc6771c3d42ce70b85d90cfa160c2c28e1d2166388286bc5d10cc5422e67e802f2116022a86ac0eb02f2051285ac1a72169434e1ce8fbea14b01ec85250d186da01ec2548398a19f17141cbc36d00e20e5a866c0d919311b863e786e0a197007c06950c9835242d60218098a03f166c80f47458e2a1f3c36680848dcf1f8c3a2831e8da71bac3df86d2828700bc0758143010d1aee16e86668ac3123c85a41438d9a1f3c37386d70e9a1d8c36787d10d760d941c781430ac2032400550b586ca42d2863c34d056542d612385bf216a4316162908ca1830db486050c386da1714860c3db072d42fe1078faaa17b) (ReplayFast.packedGroup 6 0x42da031c0ef00062494038806f1fbe018c70e49258006249464e8fc7035a41cc649867d1945249607780031f82387403187cf124a0ea43e84925886a38223e0c3fd014d05065548aab0a15018e3e081ad1fc206a40b8892506ca0ea40318d41189a378c68082c501d6079404e803504160504827800a924b1f047048fe120e619f470748ff9a7207946b047d788120dea077c0ef000601b43dd87d6839f325c1cf8c9481df23fc023801100da000c7f78ffd2016059c0b5835f01de3eec16d81cf03a3325c3e78e0c839f10d47048e110cee37aa077c1e300860104023802b000603b46168c9518f610247b08c8109ee140c0e481db084a2492076c435086238245538c491bf633ec6ee809d06c63eac10580610ea21d5435b86e10dba03bc0768007019a07440e7826904d61e3280ec6b70ea1402e04988fe9fdf01b47f74ffd80da3f027fccf9921b13fbe7e08f8b9f1638241da8dfa9fc70efc1d98e0091ff01b47e088ff000602640d08c93086a37aa7f0cdf1075237aa7efcc9d0752325a7e9ce0f0cde38427e5cc9d076a32527e3cc9b077e32727cbd07b1bf923fe00188ff00da3f047cb4fab881240027cbcc81086a358a7c5c3a9073e3802705c4010812102c6fd8e0b0b420e1270ecd670752358a47fc06d1f82417c04c819b1ee6000c06f87d711fd386e311855a8f970bcc15c8cfb18921f2c707497b8c1e383247fcfc1000623fc3e78e0d1c3523fe0018e1d1bba38247038cfb1892092429c81c912f6386447f4f7380061f043ebc60f0fad3dc605b80289edb0d7c7adc5311ec13886293834b03bd387e85b85a51945387621a8c9b0d02327270dce070d02382270cc52703b51f5e3eb8e0d886a10cc65047e38006139c3e047d7992e1f4621b8e0c8f831f0470383a91c451f3e2e690948f97072414889108f871f0c703839f1bfd1f0e1d983a71bf51f061df83a71c111efe2e983988f7717141cc47b18ba240d23d7c05920491ea602d90548f4f06fc7b9456180d215823cfc6931eb508f61b5823c8f3b06ac83e479b80d24312338c66f0ce11e661048fde82db06440b6474f88963fe20e9c1b903a507ae0dd81ea843f082410f41d5837207520ebc1b903ad07b60dd81ec83d306ec0f44233841608ca1c7c365071d08be105822e8e0b1d3c38246f98e9e1be23a3c7a90e8d03d63d480f48f0b1ea43d3476f8f521e123a6c7a90edd1b5e3a686d68d831e7c36047618f3e1d822f0c7c10bc11db63e0876c8ecb1f2c3b247378f961cda371c7d70dc51afe3eb86be8ed31f5c3b447498fc61d22385c7bf0e151dee3e1877a8e131f0c38446db8fa21b6a35bc7cf0d6d17863dd85e08ac71ec42b147978f5e158a27ac79d09e91e563cb84f48f271e6427a47498f2613d23a3c79b09e91b8e3ca84f4863f1d2418f46bf8e8e0c7a07ac6e301e9002e35f800a8d6f1adc00546c18d82002a70bc5cb20a1385629390329bfb01a484642ef86da0bba15ec36d057908fe107823e84530834114421d8b1e0872097c68f025d37b61278ffc9bbf0dac7f74d6580f63f2a12dc36b1fc5070e03d8fc681ff070c07f42118422096a11cc20f04710ffe1b783fe83b306fc0ec41db837e076a0f0c1bf03c1089e1068226844708341114225841a089211bc20f046d0e0e1b5838287130dac1c446a58d1e1a92351c68f0d450e661b68398850b084c142446986e211a2110c20d044107c60e081f083ef07040fb41ef838207ba354c68f0d5134fe1a48f70870b0dac1c2438186d60e0267ec5cf21a12f0603c8fe08eff01d47ed466986d63f4a1cac06300d2324211ec41f070908ee01485730475000e001877e828f051c0144003800608f4036836d0cd238541ec84a50729234e06780288cd308f470b86810cea19ec6f68e1f1c3a12a4334439381ee41f211ec23d00060e4c037877f1c32174c869423d800608f470a839300de1dfc2e983d91f7d08f60018393047a43d235ec3cf1f7d0e4e69f8ddf07262f0467e8d650d7a234c70a4bc18efe000c5e083cf1bfa1af423a8e149acb000c04b8bc08f1b13d418f878d0f35312e2e78fbe97831dfc35e8e15000601c47df8e170b9e43ca35ec0030efe01c41ec86bd000642d485d46bd8006433400180650efe2ab470f82cd0416000c0d6877f07b201c485a809901be33f401580471aca312c0758dfd03ca0d8c0a090590d7a1ba21c9ce171bda2f041c94e199eda34fc001877f00e20f645e081ad2192037c67e8d6502e642e2702c0711933172c7df4bc19c2e000c3bf8aad1c3e19dc6f64aad87b20db425182ee91e30b7c18648d39c2e1a04834830f1bd91ee62d090a28f1b1ea43a4423d80de08f23bfce051c42000c84986131c351c763a6871c8eb7092481842d785ae0cea3a2c1c901611c662e490771f151bae2e486628dab40742ec46d3808e0f9482f46bb841e0b6c11b43938d0238521c3c4f50f1a126a0cec5d12129000e70b8bc1033a094c6f6800300ba439c70241438ba64252001cbc11c2e06741258ddf2122385c5e0819d0496377c10782531bda000c1c98d3e80072f048368e171c0a16c41b28bc10762050c244838f0ebe1efc375875b0f9e1b340ce824b1bbe0e1c03a8c99010e000c35d43879c2e38142d8836517820ec40a18489071e1d7c3df86eb033a092c6ef820f0da6000c1c346d39782))) (q (q (ReplayFast.packedGroup 6 0x39404c81d19e3a036466b83cf07b63d0c0e8839485170a2c216c0e51e390a2e1458f4301b2335c21a8efd084f01c4861428b81b2335c25b83bf051610d477e428b888e036466b828b072b39bc68084371e990a2e038828b079e0742145c22b026242d475382ed0f9509ae08f834b04d314ac0ee41d19e66074476c8f1d01be31dc079840912dd074612282491c723a9c7f8867b1ea107361ce83cb21b23b620e5c5b3049608ba0b4c6cf0d9a3f443d5821f200608bc844833f051609641a986bf0e7e0b4208ac05b049643c2079c42709f610b2078c0f711a640f205acff9039d0106033906e800f02d40208c97000e000c6808e0c8147179405140ef8a7e1b8c3d140ed81ee3c3a074c27f0565028e0518210816b001c03780030f9e1f44020c00700de3ed2003c0070082000c05a8c9b07b21b6205ac007190232440208003016a325c1ca80e9192603b40778c7f091e05fc47440ef822a03a4649867511e23292076c5bf073a06840d38c7f18f6123c1c7875f209e435415f82cd08ee32946518fcf0b923832074c681193a188c65340b580820f6c0388c9d0cea3edc65240078082001c1ed87e2800f000c21a800680c7101c800400780c603c4020800301e602d407483d91c122a9c6b18d3d0862001c06f8c48800f0794030800681d3381c03887c280c703c4020800301be10d403180b59bba0f646f0406381e60d8c1b980ef00da072c1ec8e0918921d5c04e803900c602d40b480e9049203b40b58deb00860b7c3ce8fd283971f0c70340f381e60f643a540f39c0e0f3c6ff40ef873a068c0d08e231bc231346f7867d0b66018433b8e291c5603bc713843d04da381c11783cf0f561bac6ff40f18082000c25b855f01e20dcc1f68071086e07441cd86750b9e172c71e40f1896e010407883ed1c0201c433a8fb71c0503c60208003079e382433a867b1c22383c07787d0819b00f404e84090e89001e04e81cf00c61d443aa80f301e21b8436e80cd000e09ac13481cb039a1e32031c36300c2082c03148d98a4a1a8a0b4c0610416078c065816702d203a415f86c10e3608ca464c32503bd1d6e032875a8f8710dc1cd85cb1c4d1d2e1f28dfa8dd71ecc86c44798a46108a05ac20b086a02d41b18dfa816b02740308757086a37ec01c80b483a310dc1cd85cb1c6102d60e787510f561adc84480e9057e05aa031c09d00721f0a020c041000602d403787bf03a1010605a806f1fb602d403787bf00c6000c04c802b008e010402184351c1237ec62481cf081202743aa86dd13ba02c20e7c0391f5503be31786ea816b11e44db8479193a03bc63f81cf00c6000c05a86d9992e38343098ca6816b01c41778ca50cee324c06f90b5013230b463d8047190232540b981c90812230c05a88ee88f3018c55481cf01de000c21a8d3d1bba358c0f284790db205fc2738e068db3232446c81ef045a0d7c47044798db211e44678979027224b236cc8cf12f204ec4b241cf8e961b64001897b124a325c0e7909d0b8238324bdcfdf193a3f2c1779073194a19bc651492786420bc247cc0470b360e123a5c74b15521f8e70f80028ef7140c2ac47578b6616fc704474b9552018c3f146e58b86177236ccaa91ee5018e06f80628abf10d4001447986be07ba144c28101fd080e2e190b083cf170c847409f850603fa031c17101de000c031877b035206b41018aa90abe28dc6168c9518fe31ec6408c93192e027c08ac97b193902d629581da813f019c0e480eb081200e47f18fab09261d543ab86dd0e121b9405880b5022a10bc04f833f08f20a2427a874b03ce08022afc0031552157c21a8c488abf000c07780630ef606a40b88203155223e41b1892700be027401c8409086a33ec4ee80eb01621b6436e86b70eaa157c1bd48f9886a37ea3e1d01d1f55080e1018fcb124a073a101caa90f8610d46fd8c491ac6277401c8409013a079405886df0e16113410147c39a7a0e7c69d477b80c603bc00187c30ef630b464a8c7f193623e464b8067091e38747f1c0390b623eac840838e91f301c43dd88f919391dee001877b124a387e30787d09c17140c2aa4d0180de1f3a3bdcaa90006018c3e18e1f008610d46fd8e091892340470580391f561d543bd84509c3f000c0318aa91c3e10d47034e1f886a37ec23a8cfa924f10d469e49118ef61d523e5c2c5049225923e1c7c300e21eec7f18dff076a388a031c04700c61f2c6168927035206b48398c7b1902324c65182b903920a4448881db0a560e0a493c7cb1936249c70ecc9d136f249464b897b0005249e023867b1c3d23e6177867519491f2e0318047000623e449287cb11f2249400189b7034e249c2ad860b0fa126de47c8003008e249483884351c0e37ac33f8e0e91f3018c0238003155223e43e5c1a9035a41cc21a87ca838b07c428081c48f970ae46248d631bd633ec7078e0b0f960a440ed852b136d23e6554806301de000c70e81a7124e38647f084351a7a358c4ee81e511f13f8629881f093bb31246b181c919f5249e0018063008e10d46248d01124e382c0ed852b13b93f1e04e8fea924f31246b18d0119f607244934e1d80062aa421a8e091c0e1a046f54d019c0e14e46b14c4d9bde388c1248de0955301c47e0492580e21eea0e2c1ef03e20cac196850301fe07123e8c4350fa1018e03180470b36) (ReplayFast.packedGroup 6 0x1d1c3f54e6f8f0211f271ec6010d6138e61c686610976119424b4e318cc21ab2715c65d02760b4270fc3571c3b19743564e11867e145c0578e0f8222075a706c3570cba3e247c94e098b8e08e23bcc7310ef1381e36187d89c071e443f54e018b9e0e5a6ffc5a7044537ee3ec8deb8d861a326eec3ff0a151bb637986ec9a87013c1104bcf8b3a088a5ccc52703bd2e5e03d8fc080cb350c032806900ce2e5a032cd43179e01945cc4d4380b2016c02e8d429b9f016c1d785bf0116406c1c74d638b3a2496022822487b70f6c4924d5983161d5c69ec70f011934ee07b819f009204aa693c0731ec533ee2df822e8e5b01cc865816e8397162c01886cf0d9a3f443d58799043e072c19f82590b66016c0e5908904f20d4c35f872d04e9335e03b8c98994b05c4187479388861b143c94c979f36193263bc04b04492a9e2d48053044918ce0278aa6850b18cc1424c258f16125a5a7c04d070523861e590b68db316a402983888bcf16c41d880310abf162c5a8420784220cea0e8c5e704210736019808a819b157c06641438aee159c32740cd8db23d0c7a68143169e073471c858b0b5a17641038d59169e074463b8f4d0db23d0c2d68143019a30943db90610fa2335c03988e1019a30940a181d118ee2d3c64b4ca3805a02223e8c02d0943015c04441cd994a3ccc3e890610f6e2d3c7a686d91e8616b40a190d90bb2128476c85831e3a014c21981cd1df91f461038d59169e074463b8f4d0db23d0c2d68143019a30943e8805511c3016c02e8e6f011a3bf46518f1d016a3b6447084a507961efa651c5d3019a30940e188e08fa32d3c0668c2503a231dc01681430111081e5a780cd184a074463b802d028601643e88ca31c7203346128059169e074463b8f4d0db23d0c2d681430d9e41847d687b7040e3c742198c95039e3bf42c18ed900a633ec75386811e6607360e690b699f7328c71c86d91e861b3c7d681d118ee081c78e81cf1db2014c0668c251e9a050c5a78059192a161c7a8858318f5081e6518e39040e3ccc652ccfb194a3b6267dc47508e6349c7a882b1809e0ac43754ca58db23d0c2d480530d0219ec7538f5118f70aac11344a1969e3d3436c8f430b5a050c2ec90d90b063b641ee8c7a840f1b343d580cd184a01645a781d118ee050c7a680dd19ae10f41038efd1cde12841e88fbc994703346128059169e074463b8f4d0db23d0c0a1858b19291f463e8808a992f00b43db90610111325601685ad16a3420c0444b4f8db23d0c5a88d59192a38e42c58b4e992b0334612839d0db23d0c1de8ed918ff16a463dc053216d2d4636c8f43019a30941e18f1d07623bf41e28d651e652d3e0e88c77019a3094016814300b22d3c3e88084882f105c20d849e969f033461286d91e860ef476c83c51e660ec477e83c31e3a0e740e88c77005a050c5a88b4f0d9e1b347e887ab043e128463d8c7f093e105c7df85650ade40aa63fc41b0702377c2d28d2705263d42250c6d91e863d340668c2500fa01dc2504c7b819a309436c8f4307623bf41ce8fc0894339bc6268cd6893f128424f850a989b09b40e54c498b360f7c11e4c2d80a241c211ec04d04792a9e2ce8a378552089a4eec07d1fa923be14788ee936f01ec7e4497b8b2a0dea478c601045d081e2dc802d040d23be2c9821e8faf16543eb41d181c60742470cf330326373a0e8c1d11e39230e2cd83e30bb907467a680d703a120ee16289648fc716e402d820784da0224811822e82873d3446181431e8600340668c25040e39bc1218e3900a6013c76c8d2710763bf43f184331e391f8e41d87e31df90f5e2e283d70bb920ee7e483d708ea3cca103c77f19ae10f41038efc828700340a1883b1df9230e4618f4c91a701e47ed48cfa12a159411248c3819a309441d8efd1186335c4678f430496424473748cf819a30941ca8e39048639bc03e8207886e081a461c0cd184a230c7a1877f1cde090c1238e391d4e167411382ab1ea217142ee909f07ae3b642398f32918701dc0a1c0cd184a092c0a18e6e907710cc78e87e3887a037466b47d182f6373a3e5c2a304411f0e03780988f3b0dec7cc85d88eaf00f4146821e8e97019416290888e8b1204385c7810f291bae2d382268dc313dc25746df8aca3efa216c14b01fd0f4e03681a101310e562ce8224851714042aa420787a63c720e8c43719ad033607280d919ae3c741ca80d919ae039478e8dcf01be31dc2168f330516349c0c481c90a7210d477e81d1019a1b7c3858206819b0a2c69380df18ee00d406c8cd7013a373c0e480e51e3a03340588ed90802179602383828abf184c7a9442d81b2335c21683d907d2157c77e442d885a0a2c69380e501be3c746e78c770bca3a9c0d686d91e861b840b98d5920be1b4c0228ed901e638e4204824512ed1b866938dcf18ee072446788c3048a076471c834b0dbb011411045e59b9e0a2c693818701be10b406c8cd70db23d0c124883b119e20dc0488093034607148578d58885b10b41ce85e51e660efc1d38f43219e3bf22f2c5e51e861b663118f528bcb0e741d483b51dfa3b64038804720e602647a881ad0cfa3a9a145c04305163ccc0d485e51dfa01c41ec80988bcb03642f28cd688633f4417c821e8517036466b8043051635640cd84311dfa1796072855f886a3c72218c06d096e)) (q (ReplayFast.packedGroup 6 0x11b43a886b90bf6178247fc8ff127e099c7f78295139a149c6498c97139e239431e84d11e7a139c29790b8992724fc133898b052a273435989cf0a3a324c7f94c97869e1a9247fc93f04ce3fbc14a89cd11fe0d2c5cc80c11392149c64b89cf217624fc13382950d66273264bc63713160d1c86e8c938fa61bdc880860113392f1e23284bf090123fe133830f04ce3fbc49f8295139a23945e3898b135a324c06f80d711fe25b2649c267192e3fba5e3c6eb017a013c70c48ff842a0bfc6498bbf11fe06140c98cf91a7637ba14ac1fd11c9099e49f829504cd1dc629690da8edf14b488a47398a5a0d3c352861d0d5111ae5e38e2f04963792133cfe3131627342358267139214ac06081db1f36040408e811f139e26b4289908108b625b41108215000614e439c8f9308da1f641b98781090d1ce6289869f0fb21cdc87f446d8bd2116c07942679fc6262c23589cd04ce17a42f589cf0a5a0d3c88a910d0d5204044d68637099611b439c8729a1fe25b2236c5110ede434214cc2791c3a3e4414c446b868e0cfc4e789ad082714b48864267939a14444c58fe3037611ac4e7852d1f36445488680a9020226b422583f908261d9c3b587710ed21cdc39487a30e9211b4133821512d9099e133831d053111b6236853aa11b13cc201847e88d727344c583f9089606ec84685110fa61f6c3a4876d081e11ac835508d8a223fca840c11f0c8626b283dc34b21f541ae28890231fe50a5649f829520f6262c835850d0a46272429289cf0bd602bc1a290810fa61f6c3ee876d0d8e075c0dd847187f21d242388414a0d7262c835908d08c6415c88589cf213e272a846c4db1396119428f81bb06ba4232835c9c921fa273c4c5834520ae11641ae910b139606ec25b851b08ca196c35687e50fce1bcc11886e31f460fdc83589b9224a11f41b991298bea108a892c51b0c6e19044d6834d04fe0adc15a86a9020204842d181d7216e02a421250fd88b243f284fd08121321f4a840c521068a3d4a83dc93f0376246c293911d131626b419f909f139e146432191251396119483d9129139242041fb87470fba3e4a894c9cf135a190c19f90dd22521f7283dc459139243741fc907aa25306ec23283f90e8d427e88e89ad0a4e06ec7cd9115018204044e480e32216272c23285170c82427a893c4650e913ffe7ff8468a103149c0608e19023a4202892c4632215448e32d90caa23f118c2aa5119a23e1e2a14ac295223a4464183891b139e26e4890ce1f0fca447e3ea8f50a23b149c7ba5119852a24fc292910d12360c1c4dc84632231446e3f386aca233149488589cb069a06ec359855b1f5e41ac2fa8fa31392146c23283f90f29443608f9114852b24fc8868294a18b149435985f50ab24314351511781823e6a88ac34f03b94436292910d069e07740d59056a21b26b44c5891b0a4a1acc231855b221612dc4e5835d0a360444320846509021df44ce872b04b209d6065860104e90a56179893f139e0a5448d846321fa148c88650fda2163e244e54295931626b44e7896d068e149c7b182150c7e0d1c3ec87db0e6e1c9487f829502020c7487e81daa2271f547b151118182076a887c5211c1944364c589ad139e246c87c89c8a21714bc26d85549ecf18047b386b0a2131cac1374723a1fe1c8c13051078ba208e2882c5131f2507b61ae866103d9440e12c822d04e142c685887d8a2030d7435750ff867e0854180829aa1fb02a413050fb823e07623bcc5a30449110e13a8779088543e61a28e110c861be43ef90dc8fdb197413c87ed0d5943de3e48d3ea1eb1a1c77e86ac83db04fc3588f5d03d943ce03c8236a1e3168c11150ef845a09ba876d0dd1f1a075a875c31d05291c9e39386c703ad439e28784cb0a7543862d385a30d51437e12c8264a1bb17ac28e869ea1b70d3c7d750d38a3a3fca391c7370e4543463c28487080e14ea866c10108fd432e23284bd0935431628184290846013483850c38a5e156285dc4630ab2156c29784e6a173118c2ac47cd8d921f32858c781090142be3ef8f50a157380c24d50a38cba1a1a850c0d9014d427e25e90938902424c3be509d88ca12f432d84810fc21ab284cc6f7212f0d74829509387f21d227c4c35d0cb63e247a8508f88b2148c2aa508d8cb61ab43f283f90dc5422e2818428a10b100c23e5081885241fe212907d8b4242da83dc7470fb941de3648786a0df14643438e070d3540e633082d120721ab2836c3f9081d41ae25b84db139604fc32f8f78a06b0d0c81a5069825a06c2833c5710c9141962e68238a0bb1e1c364829aa0b31be43c350578d664156231855aa0a7196c3564fe39fc6246a825c0cb03d940d614b87370fb21a6a167c22d059d40c613c865d045a0b3c3a087e71c3d40ae32d865d138940967058428a0471f7480ec7850a75402e32e8f1d1c3d3ff617e865d1c3e18f42688f1c9ff314647c94f6b9ed6110a7f7c91b11ca07e449f4feb8a623dba7f1c1fb13993f7e81f82629fa70d743568f5d03d53f3e2e790509f970fe43bb4fbd8bd2104a7dbc6010d5d3d3632d8f88887f3d3421f4fb58212074a7d5c7d51f251dde357877708853dce05481d69ec714647a9c63d0d353d4631e8d3e9e9b1ddc3584f439c061ac2799cf870d353c763438efd8d861f9a76ccf871c3d1d363a687ea9d4f) (ReplayFast.packedGroup 6 0x24844758137021234ac0928cea82cb26cc17c89be824b059409250358c86146408690349f3f04447cf431982760c628f5c5b32111479629091e48f530ebc2df87a8a36704443208296a2df17142c0503988ca11fa5e6c35f23650c661ab903884ef3b5c0a78bcd22dd09ce13b831904e53d367a68f80a3d317a407951e5a3ca3e028f3c3410a3604440e94f9f9f3e0a5a8f2c7dd0d8e1f5a8f1c04b0dd535c66b88d86a3c3140c21251df8096012415949c78cba271a09bc94511d604dc4df51dd937e134480551db8b16087a8eccffb239d475e1ae81e8a3ab0d740f551d3a39e011415951d184922f6a81fc59d0b320ae234cd03f0d31473e15991c304492ea633086b082bb05740ac8028974f2ed45d48245174d46be8d788f8a39b18e435c462f8c5e3e3c32451cb9c06125a8e4ce31097e119409d90aaa38f470c63b82b2a38b1f4c7b151c38566169c15b51c1868e099481f869ea37f0d1c7b151bd8a5217d435451bb8fd61c0c8bb51b98dee3ede1ad8fb6a36f096413051b5821642ba8d9c53302c207da8d8c5cf0cc9126e32f8465097a04fc24d519d8ba219927f6c6c70fd52f567f6808a979b46741754bbd979a2ef41278bd4a34b46940ce82eaa35f0ab43b746ed8dda06628d5c51b235546b6296876f055a1aa2471c8e312e546ae08581d29ae309146b851a982162f1a471c2fb060a238a7bbc3491eed271e32d89c6a34f0e8c5fe51a584fe0b9a7c6c3490a423e328d1c1f300e63d828d0c7d30dee38c28c5d18b17b5467e5738b49049e2af28cec5d100ea42528cdc5c30cc942be1a48f770df242ba8ccc35b20a5465e38187eb1c7946567258bdb049a37a28c9c24f1abd31f603a807918f94646036816aa31f17a42144f79897e3de28c6c13705a1441e88390bf046e01e4258518b97960914610415f82be07c28c4c28101ee0aca8c3c66b154106ce18381b2825f17d40975185842635ca8c1c40d1cf13e3634e8f8d21b9422e27b908a828f05340a351818a420d248c081d2a0df18f4268906ea3033e3469f517f80f242528bec11b024600a28b5c1190051459e15a82b7229f013c1124d73850200a2643c7d50d3d320e6d68003048a35ca640cc8319020914643513980960e52897c04d071144b60378236863b0c7413847058e0a13d287dc34b03b932561e18c9485ab0e8c16a508d8b66453a277c4ef21193ed602d912e989b0ebc89640b5876a02d205dc00f0175164e2c9913884370d0c10d47d786823ed208ac3c50229179e12885e6837b016c6264037806e1f5a07ac1bd01e9436e1a290da9c630d5c71850dd869245aa4bdc03f12f533ee0348cfa9e77169c87d4e9b868e4372470c05111c10a8679d866f0cee19d474d428585420a1264bc5a522cd23e62968c9687cf0f9c47c47bf80fa1efa114c053045143ae8758260a1b7147c86d50d18a2a0d0426a81ff0a7e3ea4868517b86ba1ab28bcc51902160d240e94a298a2a14fa513ca29144e142a8bbc13903d145d629f91739fca1ab28b8c4b91ef113d61fc851709e945be0a7835f05cd45b67b08218a2d714840ea51698a56077a18bc0450ef10b5601985b109a2022c3669007097a44da169c2d5062e0b4a11fc23f03e51e3e232878f09310a1607c8284a2cf01441c450cf87ce433a89cc293043d44d62d09138a0c70a1c32646d58daa08ba545ca7b15160e845405003807e1654801502d896a15642744b09803a40b21efc3df22691d5e3ab818b20c61c4a577c1fb11812bae57583a5076e2c22575caeb07562bba6acc5951ab11d5e2ca87569f9b05c47e651658b120dea8b1c3c9226945860258778a2bf034c073515d8bae08620d9c1570365456e40c81fb112d37b63ac86d7011931ee2d38c7a8f5f16f43d7470f8e1e37b289fc5a5227d40868109002a2b3090c04451578b720ed412280b4a2ab137c26d9050a2a70034069491192220dea8a8c1fb1281453e2c2824b0bb1453603a80d2a29714841a4869ca2931fe40fc8826a28f0f0c2c582511929451670f8f5d1fed15861d78560a287060c2478dcea263168402383e12261086e086821aa283062c14688dca27f0f741c0513d932244ee48181fb126144e61ee841d0701179e02e85e6a26f01741c751358b4244c2899c2dd0cc944c620e8384a25b0174126912ca25f091c896c197011544ae2b785f6a24b0b1c4ab51158e1e021269ecd3d043932661e88c9893f70e7c4fd510d85b60592853c489057e01640ba90a6a1fb128c17550fb8556088a86dc0af03a9434628a8fb4a1773e6c024876ea173056c0af8028a13f06e428a86e28c8f0dac1b784228c8b19143238580a103387c7f2853e9fe70d7c299816103e53fbe2b885650c9d17ce7cd852d069e07740248389206e17cc3544fe387ea0fbc2e2839a9daf0d7c0a781ee9c3b14cc0a881f08f1f1104362878e9a7714cc0a881f299270d6c3008f6897bf0d7c0ae81ee91ff07ac2f0c6fb0a7d11b675d8c0b074a3b8a14dc39f076e2f7a14ac3b7076a3082133cec317f60f0c76b421984ce3fbc49f8295139a262c47f821884f710a4212805120f9086e28c86430d3e40445e34219939203045cc834b135a3e6c4e78e1902020cf4472887d110218fc181851909a23d8c81a87d90fb60c7413d87370f021b0c14d848709021a1c346821904360dcc1bd84f30b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x282c2ef826d04664a9c5084233841618b416685630e3a08ca2ded16f073a16f450380710dbe45bc2de8925140d45be106859d22dd16f61dd83b706c60e745908b2f2572340c9538b45168e16443168d6514da016495d90bf15920b342de861501ba290c564820b168609b41198717257b17ec3d652bba54e0cc419a907505e14ae61ce8d6515ba1a44198868f066a43f41738fc5168e19cc95bd26116893f1634885cf1f8943f685f90fd0f7d4ad63088b1ca56701640c081cca5632a5c33e8a76a55f478c54752ad87ea3efa955c03300c52efe349869106da2efa954c679165d435e25390d6a127145c2329092a1af1a4486b52a5a54a2b1c6818acf254e19bc56852a78d224a72952c36d0d26142419c850509fa083433a8ad10c6a169c33d8acea54712947e051b18d2246c2950cd0314194a7e50083bf14094a762e784a30cc54a6e57e867b15e94a6633d8b0ea52f19bc0665295877a2bc2949c66f16ad4976349925c9a071a443478d02a5231a443478b190cde2c5c681c2ab1a053e5e34886630cca122415f8f96a4ef0e7493b528f8cb62d7a946c65b1f2f3e5c814516f8d261a441b6916e82d703dc0cf816aa5171a4c28483390a0a13f45808aed06da18d2944d16d14f94a1e2198b54a50b1a443478648a5071a3c33791fd15c54a06206837aa4ff189c5a4527d873a31fa0e6c3bd039949d61b686930d22083492b85810b4e49f493a866d09461a4428285070cca12ba93ec691168e2bdc5a2866d094649ee2398b2ea4f30ec41de8aeca4ef31fc4885273960e0e9450a519b8d22466a927d27315ea0ed458f4ae5a49e2b9493ac67d16b5493e33b924ea4e70ee41df8af0951b2a341df8a86a4e32cac937c67715b149b633b8ad4a4d72bbc4759269928a07e4490526795ce19dc5af5251894a2e5a926d2512499499693283a9076a2bb2932cb0b07462bc2926d24d15b5498e3408b0ea4c3169c324525f8aaa19aa92ec5cb0c05496e2b28662a4b3172430152578d261a44106836b0b52160292ac67716ad494e33e8b4ca4a31a0433a8ae4a49f19bc571524d8cee2ce2488cb1115ee0e945034451880e163448884508bdf177c12f85eea4970aa482246d58b661b526afcba704a2092c6af519786b6465c7fa524989964916287853ea3c707cc10c51958556478a85ec06d008642f2767cecf2492301a41fc25f04da20fa5e5d195048e09045e54ef3a48a3bac75b83b31de5492675b83bb1de53b3e9248c19074a3b3a924c3a1075e2fea922d2451d9e0e7c788524587160e9c9225247818203ca8acc03122b140a62df9028a48b3b0c1d08eeaa3d3148429d8fa71a7d452e3d186f30faa43748a580a923d10c6613c8318862b132c31e851d08ca439c3d087a304621f5423e869b0d2e0c542028748a487085400152418b8a4142858cff90c8642c224ec65b093945d61ad917485ab017416a4c4d8062313205dc1bf0175164e01d8592a47f00c40014169807605a20e5c24b039543ae19f90ea85330d5c14c47ed86ae1fb2078c07301e148f61ab8998a4770d6c4a84fe79fce14fa91cc4a5244d48de0fe882aa46b2fcc1da8c14a4670d1c34d5231868a0752917c5372451486e1a2921aa45b38c449c522b802e0034062423b841e08ea140c119050148a68ad882a904318f4410522780f60e625dfc5d30b0110862108bbea44b09441218e54a4272fcc9098c14a44715941cc5173a2e61502910c32b1ec1487e1958321056930f62068c3ca43b14b4354521b8692264a90cc3bd1d71485e1b8857d0ae61994255517da2fa077290ac3710afa15cc33284b4a423484476283a51dd9484e1d18bfea4230ec41de8eb0a41f168c2fb428188ce0a02906c6690702377c2d282b8a01b167c80685f6a0cf419c8b3520b8b32167415a5209826212b2903d151070546b61a691aca3f7014415c5183899a12e447449198cba24628b5c34d0c8a1aa28a8c34b024601340ec512f8a52108a11fc5d11f7608fa895c38500261602216c0bf00510a06140842c9cbf15948954e47a3f607ec260891e9aef0ccc19291d29ae335c46b04d699aee370c1228d689c47209c0fd88149be3460c7464bd397a624aa6f1c04922d537867708f07076230226edd151123936266b0825f1b112f4e0fd88fc95df2bbc46381ff11ed2bbe0fe8aee978b16841c04bbf8b4244ba2f0c5e103d12ef65e28bd3177e09141288bbc97a72f14129824917792efe5df824b1bb52f165e28bd3048209345de4bd39c8e090c5f24bc59be2378c1238bc49787388c5e1824504a22f4a5e1cbc304963782711ce23182a090c72f52058b4a1922901c281023203fa900c15109ba12b28ffc5130a2227526b9c34b037e3e0c6b9833aa3fb15c42b28648a2d303048b446fb8a821bec0f545778aee08428fdc4c1128547e64c28347134947de2be856b0c9d47d655390f1208a03ca8f6c00701cd383e7c3869c9a1709e48f64d038b4e192a3abc0330ead33e66818d0b048a33e218ec3410a36383a167c22d05f60c7416751f3818e3b5a061c52b023a030a139cf6504e540c617a835b206147c61228c0a97530d5c5d451ef81523e6a061c0c303b518d62e78634a31b04345e34ff79fee1bfc3a0918ca3db096419f86bea31b197413c82f7231946ee1ae91bb20a534ae2d2864e826f197c25e8686824b) (ReplayFast.packedGroup 6 0x278441e8b4a93c310cc15b8001066e163420389e1141600cc1bd8751200e297c3118b5894bf282c5a185b104a6092c89b8ae1159a196c8998b5693c310cc21a80d9148d20f6349868f241d176e3018afa8003000415bc00915e22c1c309843315f500060049279066e1a4c348820d056e27842ce8001080e25dc41e85da800327842ce800100124a1454b49e1856e000401e8009066e27842d38a5f11a22a5e23d8b2891a3018c7cc88d094bf11ec5a249e1856e1634000803d00120cdc348868f14be16c42ec87b508f63eb403189e094bf0adc004927907160cdc590840712ee24941f842b780020024348868f056e2c8c2d1847b13c3192459442b780024b1c15b89e08bb7176c2c049e188f62d34943860516890ade2d880b500024b1c23d82b691a316c486c42b7969a45845184001856e0ac4004927907160cdc34780011652234452f8a2513c20fc453049e185622ca434782d513c22c8a52fc00922c2297c5914a618c7a25f252fc00924f20e2c19b868f18ee16741f8897d12ee253e2f5894e91a3000400488d101be2892468c001001249e415b88d116460ac4594868f13c3103431e898292ff00e494048d185622ca42d18a3715b20b5433e8b2085ab185c5964001856e0004203840905aa013c2ce8c770ef228b216ac409080e0ac496682d50562458456f925316810b5650f8a310cfa28aa000c2b7259a002493c868f130618f415b82d5001249e434789830a320cdc4bb82b1071627844bf83f1168a06a42d888d100022d348b080b5146100062c485b10bb21ed43d98fad200e018c000842f071e2866232870b178d25fe571883d0d261a441988335041a16742c085c70b860ba45678b5b058e259a16ac00924f21a3c4c18519107a0cdc4bb838b0d261a442828331066a141c10683ed0b3a18cc2c085c70b860ba425589670c7a25fc1ab909c856f002493c8a5705aa0adc34789831a06405216ac407081229748b08a18856f002493c8a5705aa1a4434786490012295c1c583370d261a44194868f066a083453082b72596089c00a80450b020fc421985c114bd0b56194868f066a168c2d391c314ba298420389830c862572004d2c724c2002425b929b0012498454b82d508e64b3a1c3c67b070d4986004862524c22bda54bc625152e2bdc0049261a58e11cc5a24a9781ca002425b838b0d221414283867b0cea4b1c5068b5b04961ec456743878d022b8a004c009070e49dc2c8c6270b2110e621c87488b2319f45734009a4fa18945a38b2f15ee0e1c93b83370d2214141988a970aca168c33186651682122425382bf14da002450383e9255d002600486151685002656e818100ce16441b283370b6e177c1c7875f0ec2413c0a280090c761e5a54bc625070e453c57b847b14b50e1e31286910d1e4adc1c385890b0a2be430d8b06870f49dc93e83370a0a0cc493087b50f661edc7d6900720c24b249638ae313c22bf49688387141a0fa496291e3152d0e1e2d88033256644dc1bd846507f2145c1c352d380ba00bc0c5808a8cd3142428284fd0a0e187c33452618b6249dc348868f24c24b4a96ad1e315414b4e19b8ae30bb24b4612992cf81ca2832899c6910ba244ca93bc6271a0649dc966c2a91a854b0e96185d8a59725f4321895a8cd32cc463b8668a5932cd4963c5a7250949f693e862524fd49f6312862724f94b1602283e920bd4b0e50a824b15a549f63298fd71a06499a93bcb5d160e11ec5324a37809e28da7ebcb490cde2d7251ac2471fad19a62068a268b7b2a4c21e8a34866f0e7419b927724fa19a42de92c10c4249ca960d2c107560e9457852c194020e7c4fb45bd866e0e7493e86690b7a49dc4fe8aed076e2c2c941c621163949f6553927724f2142427e861f227210aa93cc50909fa10948b08422a4ef49e419b85bd24ed49e619b85bd073a31fc850d27913fa0e8c4fb5019a03228041d88b0a866f0cdc03585bd01ca49f455390a10c1e4a0c1cf92b9948210f45925283947a10f457d50a1a4ca428293ec0e50b7a24942ce85a924ca2c4219bc0450b7a0e7404c833706d615ac2b9822701ca0e74194833524fa499495c905b238f2c44850caf7073e2c8219bc39d008a026419b850906520cd494192c521424b049618228a143142419b839d008a4a0c96280990b7a0ca419a927d219206b485091c704414286284833721424a0a962c0e101b6029a941c045073a0cd4283820d00524b1494152c18b7a2a9c93e52838b7a0e7428484fd062e039406f84290cd249f693e9283161e0e7c58f528387660e84585527d95da2bc41d38af48b7b0e7419b850909fa0cd4283820d06da16f4941927d008a01c4960831701ca037c06c8429014e19a4014924f258b417c86480fea58741cc95c52c1a2de4b02941c5bd22de4a0c960caa715ed4a0e2de83c3078a495e94e9257258219dc33792831a062ca43138b5ca58314141b6820d09fa1a4c28483390b5218d459592bf8c4e2d7a94ec69115ea4aec94e8b00a57719dc3378ad51a062bf293ec5bd24fa27da36fc67713e116f62de83bd0dbe0ed44928a010c4e285295cd0c9035a0ada36fc5bd076a0ee41de8373073a169c1198a01249e2ca40228071013206b42b1c67d15b108ce2d385a30aca16241b182bd0dbe015403d807d00e227a44f78a05141228344f285b30c2a)) (q (ReplayFast.packedGroup 6 0x2b2c2d9805b21120afc32e8fc501990b76000820d177e169c30542ab800200e40e1844724f2094c41e8adf1a06182a0e7c00122de00e40e1844724f20cdc4bb883d1682092c83a8aca8003070c22392790002073c41e8b12839f000457681cf162216240e18447007201fc1f8836324f20cdc349868f080e4aac4ef889f12ee1d44129824b15ae2b0c68185cd162e2c542ef85ad2399073e0008aed0386073c5898407007200cc19b858d06f61d443d5859d06c61a4c348820d179e0e5400a85810b86171c2c88b1915862c5c51a82ab15ad073e000916f0c2e2c7201cc039000245bc6b189fc8073070c223927900020cdc0e78aed13fa0ce458980df144600e420383290a0a0cc427e8a8303be114406c8f611bb50b5621b8a3e839f070c2239279039e0b7416a883d14110ce60e1844714bd0b56000820d05aa16ac0e1844724f24b1c19c867b107a2d3219cc36d0d26142419c850509fa08345988b350b4619bc31a8b388b5701140e1844724f20cdc2828331066a0f6455685ab0c22417c8f190bf081229a44e18a75059a2a72308c045066e141419883d920be478c548916114350b760e781c3088e49e415bc83d1681073e1b683370d261a4410681cf056e0b7457b8b430b9616042d38b4524f6141419883d919ae158e8b68a8e85bb0cdc282833105ba2bec2b183d919ae4a222b1c20d0d221a4c1b685cb0b02169c94d42dd80e201141988335041a0b7485f8bbf0b4e16ac3e7856316a916ae03883d9155a026482f81ad05d50b760e18407008a111c93c833705ba2b342d58b3301be28bc54980390a7211422d5c07107b225dc04c8249035a2b8216ec1c3080e0b743098ad285bb0834348869306da172c2c085a70386111c93c83370a0a13f434782dd049225dc4c183d90c26154c4c0863d09962cd216ec20d0d221a4c1b685cb0b02169c0388045066e141419882dd07b2335c04c916d035a29da16ec2dd0c262cf216ec67b0c262d7215bc1cf06da1a4c348820d140e282c2e585810b4e08ce506866f0cf628449538a04839f070c2ef8233140e27dc2c285ad080e0adc4f180b5039e1d443aa87bd0bda0b7484889ee85bb27dc1b1820b04921ae44f8863925410ade0e180d7086e2792119c9250aca0e5c0e184470bf217a428284fd0d1e0f6431485550d69070e0e182b7000208cc16e8b108b2316ac2e085c30b8e2c5458c8ac30bbe18b410586b885bb00049414233838645bc93f82b6838708cc15b81c30002164430889fd15ae0b7493145918b22184631d8a0b0c22285231dc3370a0a0cc41ea8e0501b645b454945919a0600044fe8b1725320b7619b850506624b141f491e31505070e11982b70386000495a8b14838708cc15b83370386340c30a82dd16a9158e33d8b3285bb1a3c16e8acd049619ec59983d114c10b7685f82dd2525070e11982b70b2218541e885d5066e0cc419a8ae104a6158c0e190fd05ce29bc4b282c924e9164611982b70c2a2ccc3408ae08ac7173c92a4233856e08cc50b80e50b5a158c19b868f0c7627847d685910cae12dc1e88a2504a625f492b8033129e459232bc5630b0a000419b820d14a2094c2ec87b30f6e1eac830865715fa169c5df928b146a2b0232bc585066e00cc4bf91650cae2cd42d386688caf0cdc0198253032e11d47da81cd00ae195c51880d71491195e10685a70562195a528cad515b62b8c23a82b114a5164615b82330b2128962b18585066e14141988ad512fe287c06b916d14ed27862d68585066e08343da85d9211a094c55f8bbf0b4e2b8c33d907507a22b6a31dc9f10cfa4b1c5064233942e03942b18585066e08cc3da87b31f5a1eac68189e10c7627dc506897f08f6278c92589e68c77340c7d685630b0a0cdc31d81bd15822b3c4bf847b143a492c528463b8ac63eb42d685df0b0a0cdc512820b0496016c84482bf0c7528965608a3912fe035c50e463b8ac616145128d0323622c045ad83630c761eb2119cd0306da158c19b86930a120ce428284fd041a289452b867b257e18d49539133158e4234119929c94af28345ad908d22662b3a512cd030baa189c7eb4a1781ca158c2c28001066e2bb44fe8a17144a3eb43da908d158644cc9484a25866e25fc5119195208a2c5c154847b14a9285e2d68585066e2b5c12990d90f6a1edc7d6906112fe288c06b8a3f00ae2a0c0c881cc93c3141428385d3217e01f487282dd1f7e0e6c1e884ae846728141e882328caf2efc528460b969a19bc95380cc8ac7187c3138b5285ab2be42d192bb25150ade0008b0b22de2c840048001161645bc590836d0d26142419c850509fa08342d386351a0649c2004cb290cde19ec59592a7163d00060048001056e278416a8b210c162ca432b8d430552158a32bcb2908f6295a305c5a7044a3cec0228ad904a6280216ac00913c20b542ce89e1056e002419b86930d220834591860b164a16dc2ef8a170b02170c2e38b2b158a195c89c8a248caf082c2c6836512fe1d4480386b90cae40a250bc0150729182e4f080090c162cb24f0c9e10c1e27843098a9713c2000434985cd169210d450b80d7143a092c06c89e2942f28e450b824b01be279254bc9e10c262d2434989e10b9a0adc21a81cf1f5a1ed454b45cd8b9a180a54bc2b70b1216c419b8a4b01b24b0a52fd2791079278600492790866) (ReplayFast.packedGroup 6 0xdac58281bf004e005409388ca929f0dac5828473167523ee1b588b71efe2c141b68b1b037e070447d81a914262a7c1d2922909be086247dc36b160a232e23d8a62916f1a3c31e889c9153198c94748a59776090c6be485f9fca14ea3ffc36d06d611843ff44f58df213d240dc36f06d644a21f6c81b08ba386c1f6483d8ffa07e440c481b8c42206c231855b20661acc41e481b8c421494454863d0a4e206c1a4850d0d361f4c37b8fb710bd227e292868f06de0dc444f48a1914210f42198ca89143396421a8cae913f070444f43ed8c42220c1b6836b08ba0fb241ec8a904320e5232bc52f09590d561aa8ff68c4320f431088a50cae188c45046218cae0ecc1dc83a1114a18841b6862301ca3b8a452c83d1149229e29885270aad22961b6836b1de522861b6836b11423acc1df8eae91430eb41d38eba8aa714942978552913f14c4285484b86ea222a41ec0e50c41195e310836d06d6195c41e8eb11dda03941da8ee0907b039441e8eb907463c1a41ec3a9073e3b1232bc39d0ae615ac2ee463b90d2047c40c462186d60db432b863b107a1884767483da4220ebc1e283bb1d65195e31d883d0c42227c1b6836b10960e841d68bf48c7718ec32b489f86da0dac909484b97de0ee4600483d86da0dac767465786da0dac32b8bf317fe0e7c604465786da0dac32b83ab076e3ac232bc36d06d63ae41d28ee08c8f10cc6e84395872a1a542b5857d0c9218f46eb45499b6a10cc6d343958b561a542a484630c8e1d641b6836b0cae0e54441482186da0dac32bc62307d9191e231836d15422a0c543861308662a4a2a4c1bf0ad615f4410864915290e561b6836b0cae15241ca8a8b15020e7c2a2454986da2a0c1d1839f113e2a3a1cac6470cae0dbc1b88549072a151c2a6850a872b0db4425889f072915261b783710a92153c28546478cae0db46d48647074215146e046578cae0db41b58a7d1b3a363c53d83a70eb2364a2d5c8a106d60db46c785ab107a227c6ca83b1175a03946c848a18b5620f444f88a107460e945da80e51b5922862d5883d113e0db46cf8da3077a03945d7489f8c4618946db484b87660e7c6d0483d8b5620f43118646907b0db41b5883d1b1e0ea46ca483d873e0ed46d1464786da0dac6ce839f1b5118ee31d836d06d6191a334c3bd234d191e3238bef074e2fc2323c3b307422ff231dc3bb0c7516ae33486470d2a16ac857856b0afa11ec3248db28a8b15145428a870eb236da3ffc09707dd19a6323836b1b2216ae23085aa8caf19a432b836b0a92153c53e8a7b1efd19a61b58d908aa33afc2a88edc8c8f191c33447598a9a151c7bf46698d2a15ac2be86490cd11ae637a878108fd19a61b5863d1b31191e35c85ab0cd21e8c3e386470ffe12dc29091b50eb2137429f880a8eb318f43ff84b7088e14841b6836b0a7e1d6445b83f10baa196c34146478ffe111c26f8647236a200a3ffc44706da0dac1f78097236a1ff23acd1b5012e202a323c5230c8d1b5e2058d968d7310242038f8c8cd31bcc3ea8f7708f634fa2d5c63d0cd21a542b5857d06d634fc3ee86c71eee19242d58dbc8cd319a424486950ae615ac2be86490cc618f432d8dd48cd312dc33488a10a42229435c88a70a7e1e8c37990db10951ae626d91b50ffd15162a88a9f0a8919a635c84470cd21d642a286d7114d15162a885450a962a847bf4759888e1b5c4538551153d1b5e290853f23d21e8c379847b1eed19a633486b98a420dac3238523114e452c29f46698cd2229c2a886568cd3111c31e91e88c8f0dbc1b58647084a17a40548f8c8caf0dac6ce463b86da0dac1e083af1d5d0b661e1858900660dec3a9862c85af0b6416b463991f6042c465463580de42d2316c05707860222305c0590c15185e02e8031204118462c585d88c1700c40c0824d0115176e02390708b9b16344bf4395872a36e46d583a91b4116e62dc8d2d0922369a2dcc48f091a34d22d5c47708ea36622c8c0eb20110e561ca8dad075a367a1cac3bf074e368a1c3cbd312e50ce620e859f07010cde573868116910b7633e838716690aae598868115bd073e21a8433148d070e28284fd24bd0006553800080732d642198b1c800300048488038837b10dc5214039839e00048b7803900fe070c19b81bd15ee2b24019858d080e082c02d837b0ea21d6436b8089048e2b746818b4506722d0c16e85b905550ce63098b4885bb290c21b8b4285572bdc2c68363088e01dc92e8b430bbe1ae43168b470b9e4a9c95641bd839e00e40e183370d260aac560824b211a1ecc3d582dd0816288463b80d70aca28f40de85da85bb00048b7803900fe070c2239279066e25dc1fa84b725390aae0e181cf000200e419b92ab1f5a1ed484682ab04a64a9455f42ab866e00e40e781c325563eb43da908d21b216b456986131599073e000916f06da070c3498691041a073c19c8af916821024516804b05562d2c2e585810b4e2d34110847b0cfa29741548ade856f01f43e742ab867200048b78b41041a0aac5658bbf0b4e2d3433d8b3100fa174c1cd84a3252d0aae19c81c3039e2be42048a2d000245bc5a0803900660cdc12587e301ae29120e7c1c3088e49e40e7883d15f1073e000916f0386111c93c82b7007200cc03f800122de070c22381cf07ea40043a887ab06720aac000803905ba))) (q (q (ReplayFast.packedGroup 6 0xf9c2d5919f1692499c00a8b2d0d261a4431d8ad3041e037c68085d10b0228cc07e8b590b4216b405a8b068c7718ec3408b3c8c772ab458e843316b218e62e48f968b570f9c2d5462186620cd432982e9200916ae06f861901f90f9e5968ae700022af4284833109fa0cd42d58ad3048218841f38b0707660e7c59e8b1d214a2ab430c8a7105d62d7c5a984230592101c4b343e7965a188428484fd07ce186406f84288c432d241d483bf163a2cf455692668b572cb419883351a0216ac5a483a9077e0ed458e8b3d160e1b4c87e45ab96b22cb43bf8437149515e60008abd0af22b9c8cf824d04822854569806f1fb515e600a8001157a1a4c3488579142a09441218b4915a6083c5e085c70b02166c2bec625160e14141988b2d076e4b522bcd0b500e203940358b1d0ae72cb421a8a4a81fb2d4c5968001157a142427e84291466102c12f899481f703ec07e832103b915ae1a480af21d913867c58002885b005405c842c87db005405e8f7086e32334181895886df043431c436ba3060daa1b6c36d06de319c2038c6086df102c2068eb886db3c2463884091d8d0dae4eb84bf11d508ee7db8f5d1fe9005600a823b0ffe0db41b8801504760dac41e889106de225c2b9857d096e198c32d8395088e2604520881b0d690dae415823b002a0dac3d086f722f61ffc26e85aa86d708ec00a836b09ba1ffa1b5c23b06d60dbe1f6801486d7224444b882b0982225c28790e70a7e26041b7915a8477220c31080150476225c26d88910cb615cc2be8663145a0db442d8a170c023bfa11dc53711061884270823b1032145425b801506da0dac4bf882b0fe248a41ae88ff1fce206c425843d1b1d08ee11d856b112d08ee4418621002a136c11d456b802a0dbc44585171096071c4418621096e113c87387a30462286c44e876f020218ec32084868a8b43343b744398f021daa1f6c4df07d90fae25c865b072b1194287853b0f421bdc3c486ad0d56125c18d8438847722440df80150ae615f488e866310d247dc32d864116b61d647ac40278c7a146484e4023887a3c8200ec35b0c023f9a00ac023110620cc01183ed08c600744418015004e27d43ac402786da0dac51e401d803a118c01185730ad617744888882803b008c00ac01d002a0262011c7fd10060fb41f584d908be28b4013801d002a0dac01183950c5215e406f80d90ef21fd411d8c45000e15146e58dd31b3a455c6be439588be28b41f684d90d660e543ac80d913f5200e40188970ffa1ad440d889f100e208425b88b50a861e8c3798848916b1ff444f846101b228fa410c4611041201e40386b4913f200c44b86b50ffa29ec403c0df1f35200e44b87fd06da11844018a2114f60dbc4c0857907d63c444038ff3116915e61b78a2d0af215ac31480df1f3617da401c46115091ff644f8803112e2a045338a7b08c20dbc4c08c131d2606443fe4a8186da299c6d48a2d1ba611845404a6786da0dac230862307e120466d38dd1101f10cc6da480386da0dac22f83f107da13643118a8a8feb0fb43fa88028b57196c4484395804e00740e081bf02ce200c2d583951022203c533489f86da0dac23083f10c460dac1b6846107de0c3444f8a9309b2225c5108a8495271184545c5730afa2244331865b1481227e7f984e50feb28b42b5836d0afa14c444f86490ab2149c3fa8f551e0610cc7914a85945a0db46e98da9150310cc6db4a7b903207fc3fe4a77898214ea531cd7b1ba209b46464a6190be387a52fc345235529768c5824304a239aa452c8a51add295e7f290e694a331046b5825f1b99278632489e094933e4c2609022947f28b451f8433086a322a523c1ff2355291660982431cb916f62de8a8294870ea41e18bee948328b41b68f251eae10cc7824a3f945a0db46cf8c85086e36924fdc9fb039e4ae24ffc43d148127ee516836d162a0b5458549f586da0dac57589ff13f627d251ed2c1161627f41db8aec92230dac4884a358a32119408690b094630d7c0f94a2f98a60914634484b9096220a516c5790ae6180a512ce0f2201288e2048407187d27864f08a231e9619cc7524a238cde19f475649e19d563d6433b8f489093206442490db1115277e6c88c3d1b5d24464f08295852a099a45dd0a11221203e09c88ba8fe3277c44e45ab901e16ac3f84a21a46e1ff250bca171121286e8358848942f0e3444149e186da0dac4f0846d0746284e1d88bf093c30db41b58eaf0cd23b8a376d1ab02161bb2465c4e51b8120ce1ce88ca902320cc40849df903248bc2d549c38a763eac3d149838bea1dc2419c5ab10652606225888a900f1354260880692ff0db429981511fe648524a7c51b11f719047bd481b88b614a440d48cb89d6188245fc42b0c3e10921b7c36f06d614ac22d80c1084922de8dc87d2916b14cc90b41e1869e0782458c52b2221214e32d8f8522f520f629992009017112c83547f5916e1fd44654803907a20aa3fac80b1032009c00a8127004622d442987f50c7a203c29488fb1005214e0ff88530a5218f445f485390a6005401188b111f703140578c36916b0dac68a85790ad6152c29285231a3e17dc69484070c7a22d2405c47b1032072400a836b0046318c06285230a52202c0ff863d101d202e085880a91970dac6ce8027002a049c23d8cf6916f22dc7bf894f11f6) (ReplayFast.packedGroup 6 0x455e85050a0e0b242e19133233608d456982bf05be37f425687171fa21b944618597160e49cc5a9839f043a2cb40708a32859300e40f38b4902c62c742828507059212ac25a8327160e0e7c19b43278da628541d58336859303f40b18b1d03ce2d2401c82c916be0c9c1c78b3d06620cd432e896905e2171c4618b0724e60e7c0d68b2d08c613a21c7ca7116be0cc419a85ab15a60bc41668968864f00e40f38b4902c62c7407e8bc115a619746fe87171fa20c9c59e83af07ce2852193c0fd034a139a164c1e71692122494782358d22170c331403983ce2d2411a803916b217042448691115100e60f38b4902c617e401c8336846b079c5a48163163a03f44bc823516b216dc17287630e3a0b24569806911e10b26282850705910b96814838f15a6019c5e08a70846b00544bc81e71692058c58e80fd00022af434986910a0a1a3c28385c1106e25f482d858116ba160c2cd8b07046a1d748148ad305932f0489984b4846b00fc7e88643043d079e0b18b1d03ce2d6421e8a4b0866037459641e782c62c740f38b3d0d221414283823515a61ec40f382e5167908d61728001157a09141d6863883cf058c58e82c9142a079c1d4839683cf0b2450a80fd046a44cc56981e702c62c747cb85c916b210f406c8a4a859303f411a81e702c62c742d8850506620ec416491370912199c16f92d4859300041648abc846b079c0b18b1d0a0a141c5af81f7142a0ec411a8a71096a12544bc423583ee28545af81e7046a2b4c0b18b1d07624a341d88001157a16c432f913705931d843db8610846b058c58e80fd05b60ec432e896483ef058c58e80d901ca15ca0f3c163163a03f40008abd0a0a0cc4122825115a6285406c806f035a039404c8b2d15423d8488683a923c5058e0008abd03ce07dc5a4824502c507de0f3857914ca171482d8b5d03ee11ec58341f794ca2d7446184771679079e00a86930d220b240f38b490b8a166c2c08013216d079e1648235167a079c5af85d507b607dc59683c3142a41cc7eb41f7846a2cf41648001157a162c0fb8a65064e1c443de81e716be18545ac8599083e11cc51945998baa44fc7eb447380022af42c58401083a17bc5a941f780022af42c582c9046a2cf428484fd11c216846ef8b53080207dc519842904be087438887bd215218545ac41f7859208d459e8ddf11c215941ed841f165a0f0c0fb43db8a0a0cc41ed92d4864f000455e803b0d221a3c10f8593050e0c9c5ae43db846a2cf41ed84a509cd0f6e07e85050662069496a42c9846a2cf416483db08e6359453844738a0a0cc409892d487b72cb41648b0703ce2d7c349868f08e625dc2038b530bee18641ed44738592000455e8b070b2a00fc0f38b5f0a1213f420084230c322d242d7879c87b7167c7eb42c9960e0b245a483bd076a28541cbc0e516590b2658382c9142a0edc19bc62516590b262e28b07046a2cf403890c920b6299423d8b5c846b079c5af850506620cd428384b7046a2c1c1648a71095e12443df8ad305e20b344e283b907762d241ed8a148593079c5af8675136e2d2211ac1e7046a171416442e58cea2d7a164c2c916bd08d60f38b5f046a0b2633a8b48846b1a4c348859b16123efa0f3c505066233f496a81e716924a9c59e85cf18961a4c3488071161228542cd83bb160d079e2e781e703ef0e5c50a41e799fa29c407e92a7167a000455e803104a201640c183c501161b343d5913323622b4c15f91ea82c741d456940fd81fa2b9c0b1919b16be19cc31d8b5c82c72b9c3478b490cfa499c3178b5c81fb079c07e8b1d0f7e058c5a4833724ce128c59e416383ce083c07e8b1d177e174c0b18331066a16642cd8b5d160e11cc59e8fdd24720baa07ec01503ce083c349869101fa2d242e3874b0b0103f65738001157a03f450a824d00620ec42c581f714e2182c3678fd10ba2087a0fbc1e705ca499a0f3c2bf15ce000455e80fd142a09340188331066a2b4c17482e719fa2c746fe87170e363f4483088ef189a2d7459e85d1094e087c0f3858b1691058e5738001157a03f450a824d00620cc419a82c9057e19b40fb8ad305ce058c03d8b1d1bfa1c5c7e888ef16ba079c2e891db169107de1648ae700022af407e8a15049a1a4c3488505066201d403e8079046a07dc58e8b090e962d241d8916d0eb3254c11d892c8e972b9c0008abd01fa28541268329066a16642cd920b16ba49cc147895a8cdb0cc419a82e900f20baa164cae700022af407e8a15049a1414283866d00fa01e458e8a710e962d7c25a82c9092a25a23a5c691233919b63ac8b5f0cda46c458e466d8eb22d7c5698ae700022af407e8a15049a1a4c2df866d0e3633ec3a58a7100e6292c136925916b119b656985bf0eb22d7c5738001157a03f450a824d00621a448308c4d167a1fc45ae88ef0e1a1eac67d874b14e201cc2538a4b0cda09b42e48b588fe31a3c317475995a601545738001157a03f450a824d0062023c38b8fd111de2d743f8807b163a1d6431047f195ce000455e80fd142a09340188ad300aa023c38d906114e206040424759a10e49ca31dc6910d1e166432445d180022af43478287051e19345ae45ab802a083c3498691075a0e845a48b070b8e166c2c043e780022af41d383ad07422cb45a48b07189244c4519821d16a503f60728ae70002)) (q (ReplayFast.packedGroup 6 0xcc48b685bc838711940cec5192161058e0ce82eb046d01a60188059011501860308037000a01a434885050a0e1ec49264069a0ea018601b800500020ca419a823502c601840f381c3039e01a414789ed140a28341dc89f70b4a30b419c823d0566279c504828d13c50a3e00085090652141427e83350a0e0f141de8aaf166a2bd42d28c2d067208f41598a591662289c146c28d04be252a0e7cadb078a27c20e1c9ef078a2b1a034c001066a0ca431b82b5046a0cc403489ed140a0a3c1d681c313fa33f417389e9058a255a034c001066a0ca431b82b5046a0f141d88aaf161e00c40e788ef00d21c3467e87ab0eb629aa0a0cd3f1f0e45ea030c037000a00040b1823500720a4430e86270c260aac2c28141154a27c455f8ad915c2018402d8c951476035c50f41418556142427e82dd0d0230b458f8af508460502148c037000a000411a829080c316cc30887b30f56162c030823321122b8459282c7058a10d45ab8a6f19fa2c520b1c0390c4e187401b8163151a00e400280370c3a189c0b182350a0a0cc406c8f610eb1058e282833102c603648b6423580020b3411a8aa4859b000412782491545058e92780470a1213f40b1429186520cd4159895b05220382149ce0109590a46347864c846b093c1228abe839f2b6c1478b3480d30cd419882e915b62b1c0348b388387284400089ed13e20cc419a89ef05d201a61209124806f01a401b41bd832e1ea20a0c40712ed038600080e1154a2adc1488a4e81c3405c147829314a5023e03790c8806f0004558800515ba00e40a08a07049a00c401b8ac900b603840e181cf168e023c38b8fd111de2d140de83b705922bda0e7c69106620cd467e85cf05ce1992070c039000a050401b8ac900022b745588a07049a0cc419a8621168e038467e8a6d05ce20ea070c0390c4e184c0e740378a0a0cc401b92af140e00dc0e180e115ee0edc0dec627164103861078bbf15ba29b40c0805900022ac4018824d0b4a2d1488a88ee806f2b7401b8cfd0f7e12949548b46806f01e410780011562281c0188add049a1a3c588805d038600dc0b8808b0d9e3f444778b45037a2bdc2ca80e0837b000434883290d1e0cd461685a50566192a01bcadd0386281c0de80368387189c11a41bd80020ca419a81c3037a30b415a8f0e837b00045588add06520cd415981bc838700045588add0652462407b81bda282296a01bc015140e2c4402e800115620934282833115ee22ec3ab8a5b01ee00dc515804900522a3c050916c806f0004558824d037a00dc06e8b20806f00dc3a98ca2837b14141988562828300e4072861301b22d0c0de8b20800b00e431380048013016c8ac4005807200040e180050b16161419b4005859a00e40a086130012070c16f82d5000a016c15f800105ca0c9c3da87b30f6e3f448039061072e0e3c55d439780b600048d88667091240a4555838f8062087c7e6808a864f16cc2ec42e58282070c16682df0cba0b52002c2bf05be00045518acd0412162c17285ad0c22001402e87b5158646c4568865925790b7e000824b04a22a8a16ac2cd0386002401c81410c26000416f8ab5159a16cc02d82d485bf0b340e18009007200042d6832700b6422416f87ab0f66423419bc61d15650c9e0e185ad059a00240a0803900022a8c56280310c221ed43db8fd120c218b41938a1d043a187456543278282035c51c42e580022a8c01885ad0abd0b7e2d682d5a1121eac3d98610859b0b340e1800900720504309800113de282c4f685b30b16091430887b51fa208cc4f280d7000227b44f1821d0c3a2822166c1c3001205040008505066203648b68a7514e63d841228758846709b403086d4838701a459080390c262d0c00481c30a0a0cc4547916d23c601cc21992a31621002601c806902820004194833500122ac45908ac904660b545478235140e4a9c1db824300622d1c57b87af059229b40d284a521d20aec18742339642142427e8b2f07660f0457b8a07008e0b32004c14100d200e40e182d500120b2411983c3076a27da119d2951401002680c82330786002216ac1ad0a1213f406f830d0c3a10a416a85e503ed0b561988335254e2aa425282f0859b18740b1c0df02c50b26348868f2409079e94f83c3078a2c7a0a0c0390c2601a483a8141039f2c845a184331621050601c806920ea079c000814100062c2c59282c904a2280406c89fe828300e4034907503ce073c0a0800108662ad42f38a0a82830004284850509fa141c4fe8141162a0944164c60112a5073e06c81cf05aa2c520f3c1e720ea07de93291c683cf187483a81e7046a037c02381f6846b40645908a0707562c420fbc50909fa10a4073838500de159484a41e78a12141419884fd01ae01d42149095046e159416d838503e6003c069416388520e0a07ec5b10c210386831821e80d3188c01cc0690072079c5a480fd00022af40fb8a1504862b4c5e0857c80d300e40f38b4902c603f40008abd0a0a13f4283859b0dca01a446185c715a6090c50a86d3035a18948164069802a058c58e81e7169200e407e859b0dca2d7c2dd857914ca000455e86930d2214142838b3d0956123407082e511461d7c2c0904f0b8e2b4c1218069142a011c1e98a71059a4352070cb3d03ce2d240b18b1d074e0cda01cc03903ce2d240b18b1d01fa) (ReplayFast.packedGroup 6 0x19c24790d5057e025c18645db9b7e18bc6e4867b0bb637521e9c62f1b9216c402380411a6a0f4c1f080d91b6a19ce21a8c8c8cdf41d46bd45cb81ca36d400280d90b96323421b8dd08cdb18bc6e483bf0cd303946da46598c5e37246df85d11fe2192e33d8dd487930f2415e40fd876203f2324d0751b4d18ee64690cf0c91183631d860d087a3742324c6250c8b369c31dc4351b6918e603f91390c4a039a317c6231bb1181606e8db487c703645dc82430756035c004843318861b3c6e88fd10c0a0874066407381b22ee412180310b36003403980771a6a369c8a18dbf07c642da310c60f1ba1182e2c98dd480c3018406b8c4280c3031c54c80d91772016c1e1914700c117be83982af8cfa375214fc5ef0c7a375479d8dff055e0a7c6c591d30bf3094c5dc45ef8562350c6ea82a90cfa362a2f3cd8b049e35b4022867d1baa0ac437582af053e474a2f1c6811b7d0f566df86810cf6362c6ea8ff11ada09146bd8d011ba2036464685e307aa10dc6da45e381b232346808dd1087a369a2e8c6811b1517260068fc08b8b144c31f87c91f2517061a7921c85ab07c40f784f705a916f6466892b03f223f22ddc5f50b6f116c92345af89721272193c1ff064d15ae28f856a8b0b04444a744198b0a42a2194c3b50cd10bd617a883486330bdc18c42c98a660ca20c5c18b0591093620c824c8397016c0e542cf86a60b3a11ec34b047916ae17e8e2a8b4f0d6c7b345a1a1321e822cfc815113222dc7c04599a2922052257c4af0ff1165e30c86230ee10bd617a88648b1b084c10690c68b0311a46ee457d841e08345bc8caf048632822bccc83190210dc107820d1af235ac1228dc48ae7116424a45638a6207ca2afc45d2065142626c855a8a0f09e481a45058faa4412266c4cd2489078629681e083db180406581ec89d30cfc3f644b59c46224a257c89303fe20520b6c16d0312064c0ca8b8482db05b45f18187171905b60b681851a1105fe0bf84af02f6061467144af82fe2e340b98b9c82ff06240c9817f16f912562919024891b357c5d38d750486359a23dc47b091a345c1db8d0e891b0e941d58d1088f72e245c3839f17150bd617a8870831706fc347834f1f05009600980250a561e9a0c0c14f0cc60bc20bbc1771736351c0c58ce082ef05dc5c581811a0d05de0bb817517c10e5e00b800d072d11ce28c86e288631044279847e884714c414843e78272130c2f043db8c8242721cbc531028e03440f8438f9ff23e9c873437b898614fa19cc8b71ff10cde8dc87a0866b112c29d432988ce056c2574327898628a2175c42f08661b8c3f286aa85d318047f442e588be156a16fc58d076e37b41bd42dd8142012400a42d99ec20b5619081de859b2a9c18b80f285931494298834f03ba2e6485d8f5b03e6028400a42c782ea01a215ac0771f810aae079822900050a4629184590ab10a3e0a4815308590a362d286a8849b178c05283fe802b0054693423f802a44aa11ec01522f908d600a916a844300548c241f7802a35ca0f3c0151bc5057600a815c828f00540a341cf802a42e20e2c0150c8903c600a80f081c300540e24029802a00a2047c5b300b60934018808f2112038417e808a81c3162c21886ce811f016c2c5824d00621c5c38d8fd120c2087c181808a807300e4072862508b6187c0718461182e3ca47978c7301c2073c7648aa7011e389a0e7c3bd1f85038679482510496094c0708e26807300e4797861d1e7103867318e990d423cec79b866f1e69018602d81cb001100e61108061007217a42ea81e680c317a40308f2901c2389c55381f681c33c2c0e780e0807300e4110c0611e5100e678581cf1c4e2a9c7648039182e01141128221086a169c7778f35212211ec7318d2304920aa474c40398496398c848803883ef3cbc7858ec9080e3ca41da8ccd01b2035c1fa80f31391079e7978f291e1603847138aa71d920ed420381e7199a036406b83f501e625da0f3c2d9182e037c63980b5086a16cc77790911cc5073e785824504a2398c60b909101b200da070c08f18e6035c06f8ccd182e179c1e180310c5a3bbc83090910f6e4234731408f84be2532030c6231e7100de01b8ccd007310d47774037886610dc65c400580e21af2000c039000a00dc0308001011e189c07040ed833e03b2070c0e124a20384198833505ce3f140e782c903ce2cac1da8b0083cf079c1da926e83cf0b2493641cf81c20cc419a82e71f8a2b92070c335203217540fb9073008e0cc482f82e715ca1a443328565201d023e0028037000208d44b6400183ce41d40008d0101b2073a000c005011e079c01c803700c208f4070800121ae2b92000c001066a0ca41598505066206bc8f18a6911ba27ac0ba8a4c847b000419a8329056641d42ea86910a0a0cc434786270c960b242b2859f047a411c8bf91e2847b00042828331051a08648d1823f047a2a9433b8aba847b08f456b8aed13fa356452a423d8bce1b7c508408f83ce00e4002803700c241d42ea80010d220ca428283310d1e0cd4047823d056a30b431391fd0c92167c84a807522da411c146c001150629cc4f58a7d150e2a4401888d0847b001401b81e70d1e19342828331256208648d1823f15c9079e01c8005006e018483a85d503ce189c80c41e786620cd403781630da603940fb41cf8a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c0048bb907ca0272016c0090b962ee2004c0091b92010469a802d1b4e01ec7ea402d805e00246e4803b1ada18cc6c58051008234d44698d7b048e016c105901f1b7e065c106810115320d941d7806b191a0b7400a8c43013600b40468bd5037a373c36786cd09161b6c3d58dfd05860b0407a86d9080202c4059834504b20c7a035c0090c1a3722020c02f0012372480f8dbf007635b43198d8b0082369c2b08d7b1fb601d431c4041805e00246e4901f007635b43198dbf1b160f34616867f1ba900ee0048dc90076369c1e689dd1af601040398fc8808332340048dc9008218946da4041805e00246e4803b1b4e27746bd82430062407c6df83c10fc6188201dc0091b9200ec1218040807700246e4803b008335ec3bf860d191900ee01780091b92407c6df83af00a200ec6da8c4907be310c066858f04be185a01dc0091b9210d41f18c8c801300bc0298009192e375401d83dd013900ee0358db4801300246bd90911b4e00ec0208db480d700246bd90911b4e010621a8c8d00ea010201dc053073a00bc1ee841f083a36fc62180cd007635b41288d3d02e2060c0458d348077106c20f805307ba0df40048d7b00fe00bc0288041146e006403c81b50f4e049a004c05300760df4035802f001228dc6b64009801241843db824b0b66014c1ce86108077014c0178c971baa19ec6df83cb07ba1b646d38db5045635b2004c053073a00ec0048d6c811703dc028841f08361e9c7fd403b80d600ec017406b80a60e740178d8b011e35b433e806785623752020c02f00a2010412888cf1ad9010602087cf1ba101068488da70b62014c1ce802f00a2019c6df86811b16233c6b686bb1a6a060c020901b00d1019e02983dd101d014e0178c2d1baa19f40458d8b00a62ee40358d7b00ce0ec4324406780d635ec1078067005e30b46ea805102d2072c6ef90b720fa15942b384eb0a4618f4320897d046a256a0e5c02f185a02746ea406b805e30b46ea806b02d306ac04e406b805e30b46ea806b013b19ec6df406b80d6014c5dc802f00a22a6c54e8ddf216e159404e83b10786369c6da8417073102760298bb900b616cc0188067005e30b46ea858716a101ae017805100323c3c6ef8127054a45a2029c02f216a01ac0294067805e019c6c5803b1ada09441228bb90c6a35ea01dc5a9146d00be3178dc90076362c04e802f00cf093c045402f8076362c3178dc9055e02740338da70076362c017862f1b9233d48398bb918fe0ec4969870f1ad902760338da7005e0f746da84331bb2184c6e84067805e0f2c033808b98fe35b2033c02f0076362c3178dc900ce17bc5dc406780ce00ec6c5862f1b9202746bd808b011d027601783cb20e9019e31780671b9100ee3178dc90076019e2d882b71b4d00ee01d8aa71ad900ee01781cb1af602745dc862f1b9209440338c4302d21f3c6e8821d00760f2c1ee8548843b18bc6e4802f013a2ee41288cf5043a0f0c3748db51fa2107c2c9913f1ba900ee0e58d7b005e02745dc81690f9e37443178dc904a2019c62187b9019a177c2c58cf50076082441c86110f6a3f443d68593043e18ac6ea82871a5505a63178dc904a233d4017807500fa01e46468da71a6a0ec421a82c71b6a1b3c1ee8fd1210e182a04ec04707ca06b43e14067839635ec0178cf500ce37548398bb9013a08bc16387d11a6a31f435d409d8c5e372467a821d07861ba46da8fd102d1019e0e58d7b005e18bc6e48cf50b261c34856809d00ce08761ce83b11b4e439485f87bf214e34d204eccf50b261c4c8308209039635ec04e8bb9058e023469a81712165072e0e5804d1886082c5538d6d0c5e3724122821d013a2ee402d8ca3045f18bc6e4858b2105072e1058aa71ada18bc6e48245043a02745dc805b005e2a641178c43070a37542d290b707960f746d38db5086610d40e58ca2870b18bc6e48245070a33d2117c20b154e35b43178dc9048a087404e8bb919ea08bc6ea83858b261c4c8308008845f18bc6e4802f0b4a0e2485b841f079636d46d3822b80c219ca04eccf5007600bc02383e520e603640d686d30132037c41c8dd5191a34d402a8c430b2602742c8421d954e35b4017862f1b92022c033cbb9008e019a045c39d0c5e3724122822b005e016c1d883c31b4e36d4045800d009a326462181690e1a1eac11780dd14c505a6017821d226a0332045d163019a022c12f811581c6310a045d163019a18bc6e4824519ea00ec11587990e1a1c443d587bd045e18546e88a6308320f2420085650709019e1ce81ad013203940388db50752369a029c0e5191a01c4322402f8c5e37246df83d31b16014c3178dc90116369c1e98d8b056e36fc0338bb919ea00bc54c858b04a2123c6bd805b022a05a436786cd02623f443d581b1043e422414382bf0615123e3178dc900ce2ee4128858b0116369c1e98d8b056e33d46df83c5005e439469a805916a10ade2d985ad1af60adc6e843d38c5e178c6e4408b9b7e18bc6e485d10c5e372467a8dbf00ce2ee404580539ada014c63d864a81170bcc02e85b1071606341e2802f1532162c128808b0d9e1b347e89007043e44dc02082870b7205a46bd82db0611019e6df862f1b9233d432c8d6d0cda172c6d386811b160f4c3af8763209e1c742ed80671a6a0684859830d1af60afc1228dfc80cf) (q (ReplayFast.packedGroup 6 0x5a2002c08f00f217a42b6820f0afe083400286130c461acc0228bbd011612bc25a81270302223470e80c710ae211443882590cba169a0c0c5750afe1994107885710e2180432d822d1ce5049e2ba820f0afe084c1af8d3b0301023e03c85e90ada15fc04786b30a4a3ebc351834d0c9d023e03c80df1f36036407285e9041e083442b8845112606f40e68887011e112c00181270c1e28ba0e6cf9b0a52422c7d783211ec2209c25a80cb191d06f6449884510ae037c7cd80d901ca08343098127089a180443f8a51012e12ba03cc5e9000a184c3138857108a01e40e680d901be06f4093820b1126113443f8025812e0094257420b81e615b48078494839b211442b82590c4e073407381d1818e324a0e6c04510ae189c3098575041e006c05480d70182073425784b51c3a3b5c1cd8871045a18044508e4e839b226440a8521108a0d1c42b8613042608342cf88651f6e18043f2857d0de61f5406581d71a7e209c080863703ea0aea0dec0050c46189c3098169841e08342bc4089845a442203cc845113217ac44340638026006c2ad84db09b20262002c57b0aea018c301800480e733541228cb080cf3bec1228e52800b17a41068e3f00f2039406c80df1e42336c63c825f0816213421a80f3000a3c02031c20f00c6039406c80df00ce01cc6648c6f107e3972039c0e501b2037c2f4820d086e30c40b4840b109a10cc0798005197d019e1068003086e329a031c5e90aea15b4107801b041a01ac31281bd00c610dc65380d700ce01cc2198e131f7e0f5c1e680890ab603cc29c88ac80c72114107820d00d618940de825f086e073406b8cb10486018c42b41cd96de090c62a41cb869645a20dec20f041a291400141979e3e3d3c21b8cd882d3336412f8ca6824f083c1068003024e097c6178c6b04da314a093cf1b1cae09b466241158196215a07aca231875035613382951e320ef460940058aea001205ac9df14461b5a059cbcb1c9637e41218bec8163083c1068d6f1b9609146be409d841e08347388e3b0486309a04dc20f041a3a9472582451bf1023e4228815015e221a045c5c1235a193a044c20f041a39947168243183101e6107820d1cea38fc1218c2880eb0d1c86985eb1fbd01ce0018c4f081638ea037c20f041a187430c806b94ba462c6f4824b1c69019e06c8045841e08340224063841e08348c58bdb16f6183c1368c2880c3144c4e1405d8cb6002202dc5272066189c453405988ae125430e855a80af3ccc84b405385f2402a022c48d0c462292020c5290d5100be26c904c805b0b8c170833a801318bc6e480091b3600b41de8bb9076a19a2016c0091b3618bc6e4802d1772014c6da802f0d9e3eb495580cd0c3a3762017c62f001200b4017805307ea0fc46da8d9b177200cc0208dc90c5a323403b805700b635ec2e9804480af00240168d9b177200cc020808880a700246cd802d177200cc02080531b4e0174044862f1b92014c6d385b10012366c020805880a718bc6e482b700a600bc1e88dbf0c5e372402080091b3619ec6ea805700b341843db90d880af00b45dc80410c5e37240048d9b00ae11d467a87d1039a310c0b88197030601246c583931a69011602c839b094a34d2016c0410012366c3178dc901ca36d401680b500e500b63178dc90b6616b40168d7a80830114066804100c22ee2020c0631af618bc6e48a9b153a094c1288d8b008235b2030c045019a00bc0308dd10c5e37241ea83d907d21522031c62f00c63722030c62f1b9201846bd8063849609145dc83171ad901863178dc915362a7403080411a0235b41288bb8808b00bc3178dc9008a35ec1258bb907aa0f641f48066808b00bc3178dc9008a35b41288bb907aa34041ec83e9102101160048d9b0c5e37242c480450f9e37442ef88cf0096310c2e6840d0eaa1ef414f85ec80c318bc6e48d8b0bce17e2022c62f1b922a6c54e8017001a01bc5dc82531b161f2c11285650ace08e410882d68083168c3bc8223001e003415190950ade084416b8236805f01040048d9b00c23eb401780410c363762020cdd9008a2ee40048d9b0c5e372401980611f5a45946da84091886018c066806b0b1201d46e885ad0bb21edc830862d008101ae317806b1b9101d60048d9b008a2ee401980611f5a18bc6e48db500c6181c066406b84a245846b64061808a2ee43178dc915362a740308253049609446c58d7b1ada41d46d3806b1ba21f3c00b800d20ca1f2c0e882d680d710f42198605191901863da86cf0012366c3178dc90b1217642d885ad1b4e37440048d9b008a2ee40198cd709423232022c04500c2369a022c66f0c5e37240358d6d008a01d41248d8b1fe237540308da700e202640d6809c80eb01ac6b68075062e033203ac0091b3618bc6e485b30b1217643da8fad0b9a01ca035c62f1b9216cc0048d9b048a01ac3da90d880e7037c621406b8c5e37240048d9b007e3eb4035862f1b9209140048d9b0b12182430f8dd11b6a455c1198c4301aa3232035c0cd00c619a2030c0610cd1019e6da8da700c310d406c8c8c80a70374646404181ae323201dc46507f21e32017c0cd0b9a0452016cd011ba100260168dc900122ee406c863a805b00b46d380091772014c1f08db50ce600bc6b6802d1b4e00245dc805307c236d40308d7b1a02191a017c02f00ce) (ReplayFast.packedGroup 6 0x65c3fd81e710523fac43983570cc20a8a0cbc18b111e065c40b81b90a36042c1b181cd110212ec1b4847f038a1df20cbc18b111e073444084bb06c60da40e382c3032e1e2c118847f0a2e14640e7c1cf1135065e0c5888f039a220425d836906ca065c24c8829026204ec29882668587149c080810d21f6219a0a3c36906ca051a15bc3030d0d079e0c5888f06d20d940e68881098a079a133ca3110e5082e22c9032838b0da41b3874883170b0c0c5889b0a3212dc1b483630c7a11f43c087d9038a222474d8846838b0b0c0c5889b0a3212dc1b483630c7a11f43c087d9038a099c40b41c5a2d20cf47b1418b8316111c29785252081062e161852f038a20a40c58ff310e60b8432e81f3094e00220c5c1c510520b0c26d87fb096e3fcc439836306d20d941b382e11eb6031c22087730eea062c118820a83170734293818b1136146415b42e186ca0d9c1a888590cba180421f41c5858612dc0dd81c511360b76297801285af440421b91d4858714bc161889b223e07344408527102e133c133429586d20d9414a42cb86422e6214fc36906ce0a7a161c52505850b1e1b183691ff2190c80942c38d66155a0a3c14718490ade1b1836906ca1d943c0847f020204340c290fb078e21aa157c70b08fd0a961b483650cb60a8e8e5905284671b8c119429f9d4e3eda14ac1470f16126211ec65b047a0602147d0130d3d084e86985eb0fb61db420a41cd839a0d8c1b4882908be084c40b8e15096e211c00d889b0a320d1c31e90131ec5084e0e688290426006c44d4213839a20a428d836306d20a3c3fd84df012e18f47a887d90f021214080847d036212f4109428f8216146c1b1836909a23d44808847e84db1e2c118847e84cf14841b183691ea218f4809423f8a62149c2ac423d892e1e243be421382a2223a0e6c2130d66073211ac35d046a45da117c1bb06d20d9c25f8473045d08d626386ff1f46065a119c7e520a508be3c581968457149c2aa42139136084c0dd845d06d20d9c28c84bd0e92223c3e9802f1ea2149c40b42258e92471210ec52308a5084e106889a839b0734172420f88be00ba106c1bb0389049e1b4836506ce1b8c09341cd896e136426f81cd041a20120e2c519038908361b4836503cf196c0f384968417205c28d810b08fd073e4449117102d073626c81cf0462073425b819703cf3e8c3f39096839b12dc1b18369039a22e431e851908f907360e685170a3622ac88b881c839f136425b878b032e223a0e6c4b706c60da423f810102161dbc40e41c586c60da41b3863d037b39bc3ca419786d20d9409c8498824f1e2c0934181890613b4243415d9d4a30841238e6a828f0d9c1b486e2824f196c24b41159ff21f743c284cc81f70bf417c88da81eb027446480a6816b02d407a4079822e0272034c53100f207ca01dc5bf0b2a00cc03486cf0d9a3eb47e887ab200e25ec801821f1bfa33ec89b8517067e096413c82cb007503c62898e0c81c306fc07d850a800b00141cb40b1800a0a3a04ec00507d9026e002842c802b001400a408f800a08f2045c00503cd01e6002815c80e700140a3406f800a073a033c0050389018e00280f080b300140704029800a00a2022c1d903b60c8427b81f2804b144c269844d1385008e1ad8f688043149c885401b8a62004e29284632081001641a88450af615d42b6820f0026006c1068021000a187430f86190c12011402c80d900c617dc05880251f7e026470e800700e6019c21a8022804b037c012406380b2037c06c8021000a011430c861f0c3a15ec2ba856d003615fc7cd85f5016212bc76b8e1d012e0e6c11f80631de606a40d6809b0b1a0bd2031c20f000a187c02c80d9041a008406f8f9b008a186430e80b1095e3874003857500360e6c03380971dae182442e8875045a228202cc06f0009011630f861d0af615b421185310ab214942fb400580c60114002857b0aea083c30180591cd9018e00280e50c4a022a02cc045000a083c72b8437195a036404586231ce10116002857b0aea006c1068063018e01640728603008a000c78d8245087a3c4c8608ee4808b001403180c700b203942bd85750c06023c21b8245008a3d02031c00500f2018c0454079800a15ec2ba820d01ca036464f82450c063344022c623032d0086002801b041a0084069804500f2039404e8115193e091466886230c1e065a08ac115104d02760228827003600840698005041e04546564059800a022c307862500b2023c1218b77086e308a047c20d193e10dc71b408b841e08340b44079808a209c00d802101a600141068079022a327a03cc005008a083c09380638c46027202cc20f041a395c00182431819011603786190c3a02c4413804500b215b42bd85f722d20d2c30e801b0042034c106885710ca032c10a8ca680b3037c2b6857b0bee186430f861d0aea15fc25a859900b2018c0d6866313c1011600d802101a615ec2ba856d0026083403c8045096a166423190570d66137c8aa86030bba42dc10c862909c217d410a80c501ce06a40d6858d10c9011600d802101a6022c047861f0089023e002808e82d311ac093c1271cce090c60d412784a209145eb408f841e08346b4408b8036008406980050c3218943078c891b5e10dc6e640798e7215b4107857f041a3e6c3b780df0b2e426c5de40458c12))) (q (q (ReplayFast.packedGroup 6 0x52a1e6c9d51ff226ba167c65d059d052e0a580288793135442f439187220fba1e3c359019608321cec44b21cd0e5e2258a571f6d0186225806087270bdc283427389a6113429d42078c0209cc7db412b8032003409540f9803e03e410343858996134447a437f899e0516320868c80170514827800a86fb173424343698cba26f21b3cfed0d590d9632e896886c7137c10e431f916e3d4218dc37508210bd61bf80f285c70b8c17a42538a2615047d390d2808b094c8e8400b808a002a18bc0450d6d0bd6022879685cb01143d642e3808a1b0205ac0b513bd0b861fb842885ab3fd44d042d3830634da163cb4f1bbe386215dc37308f90ade17e863d20150a7e18185c48513134431e8dfb1ea109b606580ef8c0203ba133cf9122f501a61af806901423d6a109c1d11dad0836300844b1f9507de76c8f62839f112c1fc8ff5019618047b5410f9ec63e9c92440eba3ae4754022863f00be47947c091810fba03ac08786c7028a43747e386e8808b0114133851503720a7c42c41c5818e11120dec45b2115062e08483031ef901160228266829b2a9c5de40f59162030429580c3022e03d2022c4cb0089049e08f828120f602740aa8091036103be12c8022808b049c40b8267029a223c077818b008a1fcc0c588b1008a202c4004045808a08344588513037a076405481f6837b0d2c15b404582a234ec70e804506560c8415d418b8202062c028826d037a07143be831b03761bdc3578213023e045c0e78824842718043fb418b8202062a0cec533054607c40ce82d883171a540c58363038a1ad458141cf85463872077c51301de223c136882910ce14cc1a5819722d222240e781df03b213ec0918288839f144c0548213108d053644d8267102e073c0a68888839f10040e7414d88960532161c4dd04310abe0a88d3b1c3a0cac19082af008a0aee0ee80bd09f203fc15142af823a045c151428985460a547b0806f065a029a0e2c36906ce146438581bd86c60da428c847e833b02dc03740ef86d20d9c0dd81fd01dd065e233815b02360a220a6c51106c60d9c0a691ef082105361b183690ed61e042a24127824e205a0a3c14902a60272093c127029a07140a38197033a1dbc7cd810101520d8c1b4836508fe1df43c187890eda125c0de874f105906f63b781171f3602a485d8363054a19843a78876833b1dbc08b81012176062c1b1836906ca20bc23f82a50efa06f443c41978316143c28b88ae828f062c0a3850d09e2143c7ba81971179051e1b1836906ca051c080811d022e067441882a508fe21ec3be81bd8f12198424b419d828e04041b1836908fe1df43c187890eda067405481bc833b047c0c5819d04da21ba0cec11f022e047408083650b5e04c40ce829585460b520a3c18b112a0d8c0a3883111660abc054829510c50abe1b2836703b6076402284f7064204c47b080c708961e3a0a3c36906ca051c83d82af0f1612640988045056f09b441242af86c60da411887d508fa190c43690d31085051e05481f7055e213c430814704b21804330802323e621da157c3630426210414ac74f0e9a3eda109c36306ce084a0fbc36306ce208c109882c838b053409382950a1e049c0a681f7038a1df444d836306d215120e2c1bb03890a560fb81bb03160d8c1b48367117a22bc3b7851702020aba0fbc1bb06d20d9c14a8f7520f6143405487490ece06f61b18367108e07dc4444197831606f4437414d824e062c29580c11eea3e6c45880c3022e03d40a6882f117a21bc0dd81bc829b04040cb819d113503d60ef8321054607bc16c814d01ea01ca151c0d105450a9676b823d0547033c014419d86d206744124197820206ec0cb4295837606f4433426d8a320b1a0dec36306d20d9c28c86430379065e1b1836906ce143c1574127824e1fbc0c58809032e144c4068511222e200211ec0d117bd051e1b48365092e051c7d1831b223508be19980a683ef17ac20a41e78cb60ada07ac50301e9049e0c5822f024e207c41781e7031609b4457823d117a146414a84f709fa07dc163886e83ef1b641b1836906964544903903705461df423f8101057607641958333016e468c0fb42a389120da41b28789038a1264151817b05a50a5628c818b06c60da41b388510bd6086c437834b21f6077c08080a908fe10e420a426d831608f445e9169069628d4437423d86c60da41b2852d069e17cc0ee8f9b0202108402086370479079e0c58127103e122413682c3054a079c1b18369038a0a543be847f02e6364a152c48905490b0e0c5836306ca2bcc57489f307b2138a136c18b024e207c13681e78a2e14640f3426d89120b0c151836306d20d940bd818504da1262161c36306d2071414a877d05c5049e244818b06c60d9409382c315e62ba427183d905c227ca161c1270912062c1b282e509c62c341618a0305c30b8415142e5824e143c1b282d305c214fc1b1836906ca1e843d1878904621264171c17508fd0b86287836306d20d940bd818504da16ba169c2d3161a0f944fc42d387960f3c50141278a1e049a161c071244612ca152c18b09c90a8e0c5836306ca2a2453f8a790796138a133c18b112908d611682d2845f08bc09c81bb031608d414a81fd0a2e207c0f3c8bd222e22ba0e6c2310301065e093831b0549062e0c581cd06d20d94440888f0976) (ReplayFast.packedGroup 6 0xd0418e86411f3d138e4eb84e1863a41642c244cd812200a208cc119024200a2261c991015e2482248c68d09221a12258c65b21963e947b1449387f2180424944ab8cb64464865449d87f2112430084aa8927145c32d84651d4e1ac2238c493088910ce1fc81bb06ba12c21eec46507b9089623282248303239c4758181118210cc47688d50bd602bc28f81b90c7a434c2b587d30fb61db423844338026415c29788e911aa006c463835d096e1acc292865b015e0fe428f81b908ca449c25686e30ece236c3f2878b069a1ac424b8faf08663ef20c0c46311ce235424e88ed068e17ac0c088e911ae0d6c26141818a3a149c297802f0aaa239425b863d1ec60dd43ec87db0f021db40c044c391aa12d61a390530fca1f5425a449d80361acc00990570ede23e4463852f096e040431b81bb212623a20e2c7e70fd23e8c362838d0c02127424b813109e607147f044bba2ba1a3225ac51d1ea510568d090d28303060423e810109e6105470c44b384621612250d0530fc2128222bc1bb097a119422b431b8a2e0fe4224831a8963145c11944398c0210e220ac0a9082912be8dc873287a314cc1e844ad8372384423284f48957032c3bb42cf8fd21cbc3f38741059d046e1a590fb023602740ef423388ca08ca253c3410fd9128625e9038892b002439e8dbd0cea371a247cebb1e0e0eec605448b9182044446d44859d06317c2048e928247048c15144838216043448941cf8a1e120a09dce310276073a241c48509060174064848b03fa27444a080f90cb647244dd448b80ba032424589d0890b01744ea898d090a3e1c8df429f89860a7a242cfb7133d120e287805d09061214245c37b0f421bdc8cc899e890b07fc48e4483819201744e84475827619847bc44738c864632236c0d71f35115e8428746866f112c19b41cf8cc242aa0cec44b07d5017606481cf08ae0174261819d08da03e634780f8833b130c2888135033911b61e789a508cf202c4c2429f8cb60a7a02ec0c900ba115c0fe84c3079e24ca22bc4d5079e26820e7c05d019207fc48f89090986144409a91988287112c3308226826b1fac225901c80bb14dc064845709aa04d4288918700ba073c07ccf9b016e1dbc1a7852d037e0d7c11e809d011e03e42f88142839f1ad446541358a22032426a853f0f421bdc09a8943039e268209ac135233224ca02ec66700b904d61ae813488af144406484570a22032426a853f0f421e8c37b86f308ba414c18891aa88bb3edc4d0405da10214fc3d086f700ba3edc4cd445789aa247c48484438cb645d2075cf810fa63d7c0754371861e36341b882ff0ca111061a991028873032c01144198c02110a044c0890fa50f9e45b90d2879f14441e4c44b07ad0e562258a6086f30d6c6854377849e36b21b7c43909550ba60ff8418841b0d6c106418f8882441a0b6c16d031d062e1a0818a85c712e49224253897e28d207ec25101f9089e25c8394826b07f41f3413382e20dba078cfa9099903260648253044e094c09a80c91fe604cc0ff844b13aa24744dd819701e226ba129c0c9026604d48ff844b133e07a626a801c826b03240f48135044f04cc0fe844b128104d60f48135128208ec4cf41e983d204d447381ff079e24720f4c135133e0d6c47383cf0c02247428a81e189aa3f9a033c34d00ce1a9209ac44b019104ce22588e681930ba41e4899f01922694129898481930ba41e48227133e0ddc484893306ba14448b9865511ae13542a087a30ed208c43d08f5f03d204cc09a8fe90b6a1bec42a8511019217ec171906d0e9e17a405485c103c218dc080848686ef14442a087a30de6436c4c242e9844e0f24174851104762502171c37906ee0b8a174c3c905d1106e4e090d313110cde1ac841a844f089c8ff845c844f14dc11384570792119c4cf891d0a2a0cda235cff31331119e288845d88ae0f2426a853d0f421bdc7f9819c866f135419b853c88af235c47383c90a220ba61ad82e887a301bc0f943cf8a6e089e1e780e0832f14cc0cb8227017a02dc151829580de07c2113c533032e048c14a806f0546089a1e4c3c91fe60f440fe89331282135428883d786b6180442f86ae87a3239c46b83c7118d048e1a5812303b10f2629b83d103fe07f41e4891d1376250426a83cf14c203848ff43c987a214441e4819d87a60f5a070c5330d1e1dc42968f9b21760934070819c879f14cc0df86b50cd614b47cd876f2176067408d80e1079e09340a143d191ce237c28884cb14c1089e7b0832d07a20b62027c227009e012c0f04343868641220ead21b03a9114e1508f2a8883424435082db096110fe27b9078887b15a47c744399f7612b2216d0751c020bb2211cd71084609248c944239ace09046ba415d808e40da022c15d008a2fb41258e4a8843000c210824f04823952210ce8b048a390a0c7cd8516fe2eac0c78bb2883f144c28888f286870d0c1a08922883b0f141dc8bf08837032c37d4419899a3ea48bc4417a3ce1bcc3d19248881b3fcc48a43ed808e01440d843e980a204b21f2c5650711050e0a185c081f703ec1f242f993320be44cb43e591be0c0c4d543e38c8218f44da43e185fa258a1efc4f90dc10116022815c87bb18f424043d78d5e180470f899887ab11b41948a131d5d0f4e1ad923c87a313ec05343cf803e119c6ee414b82aa)) (q (ReplayFast.packedGroup 6 0x81e46d9049136a144c34e85e9040e291c4874207a2d222c42db80bb064201441e8417d8c4e188c210404581662f3c02240899ea209641a98088811b05f413b82070cce023215bc65b06d10236265850f07ae1134045850f1f6e1fac3c284cb0a7e1fa439787e71f4618040f1808d056e103632d8226856f26f44c7844112e102367db87e90e5e1f9c7d1860102e2245448f89031236080432e84650882025c38482b70da2023450742578bea46f431b8256840f0aac70e84b709ba031c28783d7089a081c4dc822d12d90e46226891a844f14540dc84650972089c15bc2eb092d07a620d89ba82fb07a40be88c103960e5c473417d839e072c15b834d0996143c1ad91bd0c6e18047db81e10fce3e8c3618385122a3fcc48f854102fa448a15bc1cf0396248c0e58903068e0adc48f9199070f444c3f242b789aa0adc206438585fa428a0f4c51503720e1c0f486011f6e1fa43f5872f0f0a09cc472838508c20d6c1a691bd0bea18dc12b88e91fe6237c46a844111990e1e0f4831f11d90e1606488e711d2112c53b41e983fe14540f4437f8a2a07fc0f042f58982110a09ad1990982144409a427786be09fc183827685a3115406882a301360bd2045cf7520f602f405b808a8557033c09080cf02a2024c0d842538cc238c4701917084970d64825421388b647d20dec00321e20aaa084c24b1921008e12c8212802b26cc168845b014606f44c889a313b625cc10a837f070a0d7c0c588eb002a13dc0f9816104a6275a00ac2d108b606f44c889a30146276c4b9821506fe0e140c588eb002a2484084852106be096419f8fb70c021f9401186f3018e075c5e68f610152140c2154385934625cc81889be802b0d7c06092471162422c05d805103e600547b0418b9ede062c76b41bd837a26421bfc6090c3a43c43008e3e84c71a64131424f849e2f24719824b1bcd0b4605189b312e6264410a899105a2274a17bc36705ed0c8e191892686d70044006816e849f093c122825117b1093e7348243183909261b58249049e090473342499c5e09246f2436b9d3e37cc1228e4886cf0d9c20e848e86cf0ecc1df83c117e9060e6778cdf03062dfa1aacc0b1bc20eb45fe42f7a46a3022168c9a313b6096403a42bb801e454a14bc0f7204d0a5623a8e031751058e0b182e6850b3fec0f9426782e20e1211cc09108c213741c8419180123be476a8f17073e086207cc7cd06fd033e70e82810545022e03984f909ee07cc0f8832b01a20a8c04580fe81472644067817101460d3407c91bd0c6e064447191dc8323033c051834d01f246f431b85f508b614a40c891171fe624844eb81b9068a042c28d8bc714321e1c1fb86f91ee610a20c8c0f90146033c1a6819122d249a2067c99101460d3407c91bd0c6e17d422d9169037a248447581b90a36033c11c89bf07a6268c32e825713ae387406385a6832306444a24257897a119482982330fca0fdc11882bb225d03e64c880a3037a095c4e980f9137e0d5c32e8267032e24841a2836702161552133c9bf02e20daa07cc1bd1fe606f407c89210372274c4eb89a304c30d6c249425781460d340de8181019e26fc32e83570d5a1fa439789a30c0211044b9423984b2268a067c27f1dae053c11e8307019e046410841bd837a2512108d1d3035d06f613689a2832308ec4d141659eca1102051c0a31321041632e835706f21f9471e40e184b2196c2d340a3936603840b2855701460cfc0c88921137e190408881b904f20a5c082873313ae34ec1a889a304b21b9a0c8c33f01c205942ab8945124226fc320811104f21974133829681c326cc07089a2824b146c270858508ca02a43be82e10e9103862ab80a3024a3b5c7b78ff301c217d422d818b81ae422a070c0e113a504962ab894512421904088823b070e12bc87f40e19242130c27140a3932226cc47580a3037a26fc07089a30cba0d5c4908109037209e417b833f04b20de4373873f0de21ccc2d582d10aaa062c4eb813113a618dc29981f3064246f2070c0a324d606f4471830b0249028e4c8804f037a09840518f9b01be0d3c8b481810616238c0c880e10cce13944e38beb03263a720c8cf9b01be0d3c8b481810ede42ec18586130c4604ac81d823703222ef4300895481473e6c05b876f037a0c2c027834f037e1a3c39c80df050a0d8419d82570422028c2b787710472188c5de84e884c306f41308f9b217614f423680b70a660a52130c9b311d625140de8355137d06f64c889b311d6268c4b982150ac22484084850724d63fcc4eb835f1322096419f835b0c02196c2d386b1018e1f947b086f30e421554130826313a602a42f481bc8a0f15844908991136625cc47582ff061e141a2b0c9910aaf26cc4b982151346096419f87390ede3e6c31b810101521c8a2aac9210986147c0eb42758e5e0d6c13a45498c021102274c92f12be25ac0dd84e8832315240c8817d174515265f4817b1a9105162688144885710ac8f645458222190482e858486d723ac4eb836b08ca04ea2a0c4c709e114f633389c700110c4e18986ca870b131c1c24507821208542838cea885708a4878842a89db025c22a80e6820b161483b84ec8017041400545079a863582027c34f0a5a438402744f587161112278c65b1e3a466211ac65f05f604fc24d8743046913b61a091b289d7) (ReplayFast.packedGroup 6 0x132c22580aa827f3b5c7f980c713a208344d0410593762634082899e815714ec1eb87a3133e04fc4c2403d808202ac01e8040827f1bcc70840ab933e12b44c24023806a143c0558ed71fe6031c0118929041a2432011c4b9027e0fac011844b121502ae01a850f099602ac48b83c9120d04fe48283c9120102ae530844b123900d62878034807b3edc25987e4806b00d4020814f02a202ac01e411f8972070a01ec041027e002c01e811f008104fe0dc813f1f6e1f943ea83791ff227020a8c041134a3fe43ec87370222190c4c290ff12a1053e01a804112460ce448440ab804600f619c8992806b00d4020834108b617d401e8f6f1fe608f40a78501211610fc054809b06e60a0c07f81010996075c37886f50dee1e047db9039134100f62fa845b008214a4005803d015634ec19091bd0c6e047c4c484cb00a5047e0dc8fb70fca0de40a884cb023e26e2055c0ab027f26240f4898e815706e47db87e50de60de44de831d08ca02a4170909e807b01041a081b9001626644c28279022207a44d08d3b064246f431b82f9053213ac12e84a6806b00d422d85f5031500d64818915121218040b288fc804f0a1c01a400b8a1e0a1c01a800b050e0102005c4cb004e002c02f826b082604fc01e8347101607dc49d403d927a0e544a44027827e24c2005c2e9050e02ac129800b004e047c10c402785d20a1c0558253007a09fc1838287001602ac8cc87e71f461f94118865b08c2025c1ad82e9027e094c2329171092e04c41c581af0202009c23f8481128e0dcc31b834d03a60fc2129c4891c8d00f614380ab05d204fc91687eb0f0a14ec3f38fa30fca1f5411889390cc2025c244800b0a6e44f40b8866708ca125c225803d066e251a01ecddb069a17d48de80cd0c6e11f4240860105d600f40b282df141d089e1b5922b1f7203120f4c65d1c621f9c7d1822683b31f24919413f85d2094c0e5825703fa04fc46a88e711da03241a3805703b104fe12981cb04ae0a1c02f835d0156196c35687e50faa04fc0f4425385d207ec29b81e3227a095c4918347050e02ac02bc63d00ad04fe09f825284af0ba40fe81bb04ae072c3b784130202239c06484cb03b20d7417a425785d207ec1ae81e30a6e49ac1a681bb09960da411990970fca1f9c3f582311f461e1424d91230a762454098844704fe0c1c1088257020213bc6ed4369850e02aa1a5c9d9027e2702110c0910442474a033c52d0ee217c4033405f860e017a19bcf5111ed0c7e90585dc85d30a1c174431b8db247ea18ac3ab1dd9074e905916680bb0d1428a81d2806b02ac046804105d2017429b82730636107c46388e711da425c31e83150fca00d43f5431b95de1dbc08084cb0a6e09cc46381bb06b2143c47382f5a12e128411987eb0806407202ec1fd0a6e09cc02e894085d302ac103808c84d3251c4988347021d081e28782f482cb0d6c0b286ae82ab024c266411f889a0f5a055c0410156047c0aa81d91286023410389d9131e132c40542078a22104c48f81fb066d076602e88e882ab047c05589d0824f42fc1b7411f840e02ac046804104d2047c1e38dda823f0ba418d834b0192047c0ec850f0502049c04e84b709ba02440aa8219035e113c179906b0a7625343d285d70c7a37aa18dc34b0192047c0ec850f0502132c31e8127013a13744c6809102aa272491981af0fb20bcc361868d0bae25ba174c34b0192047c0ec80a90826275409384dd04320b8e22786a70f461da418d4269811a08ec103c041015602341cb89408297096487740ab811a052c02080ab039609b489d40ab8156052a0f0c4d3139d073626a88c082970234020814b12850076265850f0039052e0a5894703960c7c47b414b869a46f431b85f50996143c1ad86010d5e07343f287e70fd608c4361878521ce113449f809709ba052c1798307214624e20a5c281036e06d4080812102aa052c243809b07fa0dcc7d041cd918e07840e58aee81e31a9c10c40ab84760236005899680bf09fc1a5811f20f6051c108400b8016010402f893303f624241a591690996119c4cf405f80161a5404640358462115a005c0f10082002c49981fb134a104c484400b899601040058933134242643d082e28017010449989a501e212240b888550a1e49241ae908111fe17843d1805f0de6104c4848985068a48c405581d3006a002a078c997008224cc46b81fd09aa023449988d703fa081c1a691bd0c6e03c492282690b761e8c0808373039909ce0e5926a81e3235c07888d7130a297c484408d934a47e40874041811a01044cb808b121209dc4cc8985068a09cc0fb89a484e709dc4cc808b1212145413989a10982298422383d303720ba4225899e85d30d3412b427384ee266470f87eb0f0a022c484851505561374139899c840f235c02e899e808302344cb88d7039e081c4d081cb121207fc28a837b0f4608c417489a5069a17d4020863723510ba646b81cb05d22422103c1cb121207fc28a84d5210211aa09ac6671e7d0236103808d026a243c28a835b0c021abc3f387eb1f461e1413989ad02a210344d84151812e05447f984dd061206d209ac2af01ea26c409a89ae840f023446d81cf040e26c48cc87e50fd61f543c28327121e45a488b833d1ec626d2103c08d11b6073c1ad88db1f6e18043f286f30faa081c88b837f121d)))) (q (q (q (ReplayFast.packedGroup 6 0x14dc083810f0d6a008c1b8410fa22e0172083c1050192041c19385151f521f5a083c207121104160648287020a269418183e30a81041606481ff00ba445c48483030c821502064c023020a0ba406488da820b032402e80230a6e010413988da8193032429b86b50912008c47682870a6e193426584e50c7e3cf2064c02300ba445c29485f508b623040dc812480bb008c02a80c911ae239c47484b90046015402e83c881f3196c1b240f187164822075c17f030502de1818144816314641ee408786a6052a03cc4b706cd018628c847280bb143c0c0405582e2073a01dc3a5007500f688780ea806b0dac0d74025816206ba011c00b0046261c265803d131a00940308992804b008c265803d131a144401282310209009601e8023131a14440058987006a1dbc7cd8101015223ec043898f00f2262a011c4cb004a002c29b850f00aa017432683e31b7a008c26e853f0f461da411887d521a6273c22781428047017401280550a1e008c29f82690f461f5486980f080bb015401e850f006a0094005876f1f360404054805d00f214fc3d18735010e26b4320872880bb00d402a850f004a008c005853f0f421e8c7af82310ede040409f88fb05aa250a02ac035004a00f400589af067e1904087924913aa1e8c3b78735016d009626580551016015401e8023001626bc882863f0fb21cdc012821900ba274407c80b7820202da07cc4dd012e06dc0d881570611017604b800b007a008c4a08025135e0d1c2898a49098244143ec86c30f021f4c3c4863f03762214112811f08ca0404089810708fa0fec2178499026204f40d7831705e61d448b28490804b00944d740558016015407c805d029e137432683e3099611842258f0c829f008c02e80f90a22002c29b821903c2113c29d87a30ed208c40a1c9b506ea1904326847d09e61044207825f0d6a3b741148e4080bb03e402a803d006a008c02e40f980aa00f401a8023001626bc4ea876f00f2040410c896f01ab190418085d701f243fa02ac03d006a008c00580d500aa251c078c0f113b104fe49a89b101e316841ce40d5935e27544e8876f0a1e040432088fb0f0e1b2405bd0ff12dd01e63b78f9b00f217cc11c40878a22113c1ba84c9010e1e8c29d40878ed208c4218405d8be61dbc7cd807901520b8c11c821880ab00f401180350a6e3e6c05b876f022e0d3c296868f037e14d402a86a90f3e0ffc7ff850a80ab1dbc7cd81170a5a1a3c0df824d0a1611a43188738809f04fc3e9403d807a00d488b802322d20c9419e88b1022e030c060845b0072031c087850f128e26941ac84cb11fd00f601a91170a1e008c4588101001600f44c3805d132500f601e80350a1e22c40808023009e015402ec38f0a7201741b986431ff24044243405d8182030c458811722d20c9422d80390a5616dc21283fd0052024403b86190c3a0fc406a821880ab09b4046404f801600d4109845b222e030445889b512ea08540de853907c619347148301035637d201ec035222e143c0119169067a22c408080c1038e05c40058935126208044a387070c863fe47d687d90fb61f743c087250f0a00f44998259125608540de91b704c614e4226837c807b111c22a80f080731f0426680e6806b00e402a803d006a031c1ae81eb0dfa1bcc11d804e807300e402ac537004644f401e81fb126609640e88034809f479c046403d9206242412c8023087223da01ac4cb006a00e4287853f0f461bcc3d08f5f007a479c043403d8a1e015201cc0230016059447b4035899600e40fd8909004600d41e78dda8073008c01a800b007a14dc89e84cb028500d6265800b004600f429b913d006a013c1098bd3042a38b464d8613086e00e201ac00b096e00d4287814f02a214fc3d186f300b9059620b893482a3053c28784b7004623dc02ac53f0f423d7c02a405d80ba479c4c3405da1b6017408889ae829f00d428784b70046002c29b913d007a050c0fd89090046376c25b83c88287376c28788f71c221bcc082c7a30669021e7fa808c80ab3fd44844035896e008c043850f006a14fc3d087a31ebe1bdc379810505ae0152082c6f71ebe002c16b8934806b021c011800b0a6e44f401e8bd3042a00d40fd86410602050c25b87e50f8e425c08241438e421cd487580a909da0e4201ac215067e12dc47b81110c820c042a290ff006a1cd426e87c7097504fe7af86f705ad041634680350bae0b0a043c4b70046002c02785430f461bcc04391e70016240c22d8213248623f2043c4b70016008c02785430f461bcc287890f130e48c4054898708b636dc073821312b206f4311861d035a0ddc6c4404f88b6013a02ad1e711ed013e01e8537227a47d49218bd2807b24d40fd890e806b250c0fd891e80633edc28287e48047008c15780f5006200d401e839713a100f60118031006a143c07a84b90792002c7db87e50faa0f3201ac04101ea0abc01a89a71352132c0304035833a03d44cf40318a1e008c02082af01ea071c0f1817100161dbc85d8f9b0be6013c08b80b700f20a94151807300aa024433381ef06a2132c01a803d020a0adc8ba86ad04021f943f5870906f21e143688a0f15722bfc29d83b70062021a01ac9a1006a2662082c3c9131900f61e489ba806b050c4cf4023806a143c01e802281570d6c1ed403d807a01040dc813f020a) (ReplayFast.packedGroup 6 0x5e65d981791729081e1ea8207076e0e7c600420797ea0eac759420581ca07a4819420189f61dea0ffc5230522422c281907e83fb13ec70541ed9282267c4e881ed137507ee1ef910a83ef148c8f0908e805b00b487941f18aca419a01ec853007907be88e81eb839606020f4c0910126068c0d480df01b201620f3c0a702a9077e17e81de83c3136c15541df8cba0d5c31e838520de0c4c3e241db868a1c9c13241d388ca46fc7d2849683a337ec34b41cf85f606f20e6c0a1045a06f20e1cf1718ea102476a40a39fea0282019c3b70066070a005c00b014506060058180838b002c26141c3801611420dec00b137d067600589d68333002c102418b801625120c1c00b11d5050600589da8277002c4e941158016273207dc00b118903c6005899081ab002c4b940b780162482050c00b1345023e33e8677028101ce6908d05048a33fa037ce95048a3912034c18d19ed018e5dd82d31b81014600589db00a2273c034806f13b2136c4768073011e251c0fc892308c6018a047c00b13b601a403789d909b623b425b8051139e3fcc4e082fd0cba023c3f386c30d16175c4ba408f9f6e2692039c073011e251a039c00b00d2276c03789d909b623b402889cf08c6018c491810b096e3fcc4d289c10c023edc17e865d0fce002437786c30e32066434583c31b6101be00589db00e6251c4d28069096e01444e7865b038a4662034c06f128e01a44ec807380a2273c1c6835d098a196c82987e70fd21fac7d186c50e06125c2798115134901be005806913b2276c298908f00dd01a60058051139e276c297908f13aa0dd4034892300e6133c224818a80e7002c23189da80d3002c4ed852f0a4e447a02ac4d90a5e0872028c00b13b6117c028806911da01740178055128d01a6005805113b6117c0398947000a40cc49184d9134a06e428d810b13b218041ad8233033a128414a83f713aa0dcc4e08fb3017e01a2039c0550016014410789da80a3002c4ed852313aa01440ce89d880a3002c4ed8527124601444a3807311da07e4047c23b134901ce00589db09b201444a3807322f6194c32e83df02ae2702039c00b13b6136402889470a4627541fc84f709f226943f587030fd21b140658601049603c422240518016276c29189d507f213e44d2807313b213647f986011f6e1fa436280511c3a20f406384f480a3002c4d28fb70fce1b0c4ed8527124606e429189d507f214343f286e30c02270432e88ed021613441c2846f011e1c6421e8d231d9201442ae408f85923b348138d2480e7002c4ed852300df06744ea406380c627544d28005128e0d6424e4063916204040e58063136901564ec835d00aa060a031c99301aa25d2002c00b13b6001403180bd1c31018e00589db0a4e0014007800d011e3854298805100860474024864d17320c840f9813100c6276423288ed136a12dc27383e300e601bc1f8407393b20e2c24c87890f8a079a037c5d5016e1f143c4912280c7002c4ed8ff3005e129418580fb07c6273c73f829b1d1d001600589db1c2a12dc293800513b23fcc88589c1134a23b417e83530cba43d40cb83e2800b002c03789db1c2a12dc298848908ca00147ad81f3033e018a002c00b13b6149c190835f03be270409d88ed022e001404e406f8016276c29885271c3204940ee8069136a0c840fa89c103e60284039806f11da0c644ec418b9b563ae40c58ddf0392346a02ac79100aa23b409c912280ab002c4ed8791012e137c891835d091204c41a581b5060e0bcc1f1865b00a90676005840113b610cc4a38531033a26940c0835b0c020a544e0835f03e604c432d8f432195067600589db097a3fac4e089a506a6197c2448667033a1f9c7d184931c722cdc26f89ce833b002c4ed89a51fd627043008ba8808f0e0c5a7804716d5062e75c8b4f18cd049629390fa823f148c10540158016005208ac24b0c02032c238410f8876125a083cd5503ca333a064c6410c7a24da058c0b108a60a8475086791e8d02c631b867105423cb433f8ea280f30bdc03c80b1091e0edc76240b187864862046c63d0c82258202ec4df0abd015625e90f480a7196c1ae90f4808312f480880b08077468434d4031848600ea013c00b138d008e25e80b0803b1acc4c1400b8016008c00e81ff038e009c01880c90372235c474835b1fe63edc46f81250fc900c6577801c8017002c018804100a603241c9833913323fcc4d0405380620104011800b0672235a018c023004e0074018811f11b500c601180530062002a029c01d11ae07f4499400b80aa007429b802301920734935891f00163fcc48789150c82014a02ac10f003a008c02e80c922d2041c4ec8321132614cc4d2825903a23d8200ec055031605c400e808c80ab045402a818a822b062c0b8801d0229062e00e802311ad023604688d721a224220c1c7eb20a5045604688d7022a2692083c10711d9059632d891882a341146a181da829f3fbc82d40398126039406c80388297042c245414980e607c20a2c1110d7238420a1c98d135e08544b7413f9206243c10a88fc827b190c3a2412591ae236c68588d4822726244b18215135504160a4809e80ab445c02a40c981920414089811f05d246ec49a411f80ba07f408f81cb1269047e0118aee82270104082c0c9053e0412083c1fd128d041608282870192)) (q (ReplayFast.packedGroup 6 0x6f406a90d304ae1f4a012c0cb04dd008e0a08023014203c406a8183004a1be43988293016e042c7bb926b008206747f98549037901060af8038804b057c3ef8f628047028400a8023024209ac07880b701aa00940de8041033a033c0c580cb011101060af8023020200e2012c0f104b2009400a403980823d8a012c2770872062a011c015010e06f413f8307004606741408157035e084406f83250071008e0af801508b609ac0788519010e06f4183827701463d8c3ed87250fb21e0431e80b708ca008c25e847d03920dcc86f85e9053a009407940a382be028c7b1408781e2057c15f80d5039e18f47b187d30fb21cac3618087026e031c0ce8e1d036d0a7600a80df059a025c04980f320e20ae212ec1af03620bcc12e429383960052051c7d31ebe028c0c5423d814203ec86f41cf839e0352091c349068e240a08dc35f047a046c27b81f31ec2056406b812284af1cac065808684ab17ac0098922844b00f4491863d0a3212dc232847d0efa1e0437b87d920a60c4434d41c5838a0aac1648daa838b364c1108d90834307146d6407f9b8236741648dca80e713e41ef8e010cad01660398059035a025c03f81a1040e118c55483e30bca19340fdc1fb044a3afc12b8f0c844b0a541298eca83f73bc475a81c51dcd07de04b83e30bca19340e68ef104423b9a0e6c29905163afa0c8c3e30c9a3b4c79582571ded01fe0728097034206b402c8aa9060e01cc03f855b0bca188c10381cd0cce0adc10c8190839b01444b8896f129a10544b141a1835a068404b805901ca069e2978187052607ea07fc61d06d9036e84b845c81370c241b0829d054e0cea039c059035a024404980970342069c847850100e6026c901809f061101ce03981f680ff01640d081ad034e14c40f9832b1fc2024c06d82a3030e03fa02cc2250122024c04b80d50342069c179807f037a03c405081cd0432095438f872b010e031c0db80df00b100161dd800485a70ef400242c987720012161c44900090ace1db800485570ed4002408181020012152c3c100090a861d88004853f0eb4002429b8756001214cc3a900090a561d38004851b0e94002428b8746001212bc3a10009094e1cf800484670f0c0024221877e001210cc5d70009051628f81448417095c12941fb89b607ea0fbc45903ed052e0a5848a8027004c0054207a0ae002a08fc11f0015010e2938e1900861e9a0efc1a9035a08820e2c3b3000906de065818a81d3462415980e9244205ba0b3c59d229d01f62e9807d0a5e0e6a04cc8fd02222562036c06d23223db40b34019836e05b40c040118022006404c41b38ba6171c02740d3803e0064069407980f20fd40024197881637c20cac00504161eec23d4161871a00120a5c171029504ce3268133011a3432097c12f060a0bec46f412f87c2233208fc34d0d6604ba041c083000904561f981950009043e5539139009d03d60c68c57080e3162027c3f1040e001201ec375000900ee32d84c721e9006e26b8004801311943c94005800a0864027803d00110016002891b022a006c4e785210692013c4e5803d137218f401d404f807a26e408a80051236013c49f801b2242273a027c1e3043200f408a81c509b6078c10c81150a5e00f44dc8005123619748bd87e5211e1bcc4e490db131500f643e8115000a246c0278219127e03d44e7803d135a043c4e58197215e239408084db0365043e02780f5139e24fc0028f89123503d6027893f0432045429280f5023e239488589cb02c212dc23280051236146c32d835d0372425c7e982330fce3e8c0874161a0ae045208fc04f127e086408f91bb1395047e08a86b3022a149486180f588c60452027c1150a620d7c7f981f30026272c09889cf000a12ac48d4005800a045488b89cf039626b431f80f5127e086422c864d1ff2013c6d940f5800a045488b89cf22d20c8407a811f0ac6239425b84e7026205840ef89b884f3196c358400584f2086408a89c908c6006c4c5899d07ce001213cc1151f2a262c4ce89c904f2272c297801307ce273a13cc4b50cb6273c8cb801b127d082e10582791a220f0c6894279877a0edc68e4273986a2d840bd8c3284cf3f0400b80190b0108b631e84f0838b23944dc9145127d065e48d91b5139d0026333902b001104d6359855281f7071409d40278d2a071c0cb80fb04ce139435a80270269057e1a380f08283002c0a040d18a6603440af4225860e005210ec63d097a43da0cac195044a08741168bfe84d305ec5c842638ad2496a12ec4b703a1095e0c2817b19d1094e5c981731749093632e89148297052c086890e84770e045e2828c83d724540ef892281f707ac07d42399d3e3a2c2058c5a821304245ba8cab04863272084c10916e609145b8410984a20422116c22507523052114c003244a47c45e84225832a08741df83a7180108761e183c1062906561aa8de1078a0ebc771417f82fe25020c4c3d91551061e27c828a80e741f42b9406f884601cc0c4818700de37ba039c073032a33e2109c92b047625420bcc48d02f22f0a103c20707aa0ca4521406b80d616f2107cd33176e05d4679420d9a6205d4678420b970e2e2c1da8b8e8327102c2038c51188e090462b418d9cfa3a342048c5c82ff07e448e41798312064c5c18b8f048a2e02075c17f01d605e40ba818d1a5d) (ReplayFast.packedGroup 6 0x18f42b58a19131d00260058009005e00cc29880132436014415b803b09be0604097906e8077002415b800b0a62004c028866708be00bc01981b90ab61874066803b12de27444dd82fb043900ee2f5898504c2263a004c00b08c60022016cb97009d002600580091fc22e5c017803b00162d3c01981c72456037c00485311ec20d7c15b833103ea3f840e0832d005a199c009810f009e033c311855b205e05ac03780e9032a19341f18099012a30aa01dc00b0a6200247b0832d00aa039c102809309f6029c0a44009805e031c02d800b0a6200ec7b780d70cce002415b82c318d900ee15a80d701b2031c01781810012016c1618b6b0076020c4b84009818e002c2988013005e00cc02885210012016e4c6899f01c22742004c1b9015e002202acfe101ce0044036403b82c23192004c985131e0fe41618601001100be0178033001614c400980510a420a4430984590076016c1a2908f0372254491d80ef1f6e180412c80c70fca1fa435f8fe11ec2039c379872f06be02a405f80b904e2258c81781d503ae05241608be9030a2332017c00b08b200ec29882910c46423c2918055005e03447f984db043208dc186812f1d1605345f282b31cf50156019800b0a62004c02885210522116401d861d0c46148c02d908f096e015415b866700e20174097863d03b101c610c8f17183e0a6c77c9251056a3f8202dc00b0a620a4430e8985129a3edc30082cf13123fcc02ac073013900ce00580331206021c11f8e1500fe187402a88b1039603b49234055801600cc4818531002601444c2894d131a14747db86010fca0b3c3ea89891f26046c4c34033801614c4019805508b20a44847805b00fe4944311807080b700cc005853100aa0a4402d86130c4601d204ec53101e6423a03ac90911fa247c30080ef0432058432d80c71e8a3bd467e8fe080b7002c2988055211e3fcc26d8013025e248c091824d20de230202ac0330016118c02a862300ea016c03f925101ea0344157815b058e0274021804e81eb002c29384e7058e081402740f39fd6139a03ac0550c3a188c00586130a62004c01981e31212204c491891d11fa095412c835b0246434c03a8219096a1f4c10b8dc3167e3d0448f86e7033217f42ff8ff30e0e0b9413e891480ab002c298801308c608fc2ac850d00aa02a44848923123a095412c863d2381015602a800b08c608fc01980e7018e242448e825906b60fe41618418812b091c14d8e5080df3a445f5829b1d0d015600584630ab612dc298823f002603640f48fe11ec20604098835f03d500ce00585310382117c821803301b2037c04a80971fc207d47b0813117320cac196833106be3fec016830d025e474c36e803b030203ec02a855b096e07aa02ac6230c3a05f40378cf904921b4c0c984828077002c06c8fe101be14c4148908f0c3a1b4c0794033801614c422f803b05220d8c02a86230c3a01cc186812f0cce03d447e81651d2203345f58ea3006609447408aa71bed03d60058531211e117c03883cb248d00ee00585312086117c01d8527005e01fc098805101d626841f389d081d70d1c258403b801614c482180eb09be13640c088fd1212248c31e891f06b60c1401d40eb801614c422f855b0c46187408a807921222a9c48e88fd04aa05a2044c18d032e03d2038c07f001645a445881cb00e207d203fc00b1fc2158c06b82ca80e714c41af8f5b03e60564168407181b203b4027406b84e606140b98b6280d3083c034818502e62e82034c26919cd018e7848ee524723542020c0411835006e1908fd8800b002c7f9852300e606040a0806b000a006c12d83810b52377c2f2920d01d60b6c0bc85bc803706047f9817f007a006c2de808317e6039406f80ff0ab50016002806b0016148c03981810282018c2a7862300e20e045a785e50aca039c15e811480c7156c07280631b3a37045dd829700d10016035800b06e601c42a780e51b8200145dd407180d6002c2ad862300fd01ae005854d0a9601ac0af80891b6e05b415580711f92372a0b6cdb705662eea0afc06b001615342a585231b3a36dc12d85e51b9608cc5dd406b801615342a58ff30a4601cc0c0814102fe00f40af81810db2096c6ef85e5241a082c16d806a82bf06040bf82c31d8502266db82531b5101ce00584db02ae0c1c03981b480ff01fc2a781c5011104de09b815f1b2a094c6d1415f85560a646c741418a4e002a09dc30704fe08441908162826f367c6c8828b1b5904ce1468eea81f704a409940f189b205b200ac96f13aa24741a4801481c718f44ba40dd81ba038c66182951975038e110829f196d03766608cb90532332a06accbd19a60a2c65a40cf9d823ba41468c10816f30141298c0e814708645da40a189b63e72045c7bf05d902266ca81a11b71021e00585270a62038c06e82d880c30864144405fa456039a02bc347042a0bfc086864320ba0182020cc0b08162db2013c51900ad009612c824b04ea1c02011caa708f2458439d40158036020c376400b802a009c011800b00a204ec07880d5014214640af85eb21a609643e987db00ea1cac392823d00be046c0c0818b06b2010431e84d103a20914012404186b209641208024804f008c00a80410282057c09d80f1031617ac86987db01421c9412c826501f6022c013404181e2028401181410276))) (q (q (ReplayFast.packedGroup 6 0x149c26f84db0f7e00cc0d581dd1f9e0c8a019c00b09be136c3df8032807700ec60e8f1505663b4a01dc03b1db6154421b8cb480770aac1698c0e80673f3c176401b8016137c26d805b000f002c26d84df096e036406f805901221b740d181a90bca001c70c813f0076006c0b1832d007e011401982ef011501167ed820305d900ce1f1864d026e00cc06a81e51aad00fe35980130402140404f81e6806719341f181cd01aa07946a7401b8016136c26f80df096e00ec2f281a301b20ccc1418155014e140c10081890026188c09b864d07c6014406a81e51a96023c6ab4019801e060400c80910036068c0d4813a8037024407280df01b2002c0c381fd0036055408c810480370c1c13f80a7065a0c948e9819b234900660c0800f001607bc00d800b08c6002c2ad8033060e06d40a980190242055c02d8fe3006f00dc1c4401b8302003c183827f001607bc26f84db241a118c02f8045009e00fc03986b30732173c00d404589be0c1c13f804500ea170c00dc01b03e101d6183827f063e1774190903f033e0b9a02fc7bf0366013c84a877f00bd01ce03b805e8063067c0a38e18802f196c8298efd0d05003e0c08017001e00c40058525035a136c26f8309008a0d3411d84630d6600fc02740458c4618647d840318062060400b800f0016136c022800900a201cc2f581ec80e7263c4c48931129a08d44c24071920617ac48e4045835606b400584db034a137c25b804500e2247c112891c80e3014409180510a4201c403989bb093618f4643878a80e7119401e863d051d01c629089710c7a086412e40458016136c26f84b705e60024028894311ee24ac49c81230a42086432f863d0d12381c34f40358012014447b8941126243e449a4031802e00c4005400f8016005c007803183de0c22007c017030200d4022800b08be442c292850d09fe13f428481870a5e025c00481270c4601e45538071006201bc127809b206e48140078576806325bc028894d0bd600c2038c00b08be025c284862300f22a9c0c3852f024e442c004807101ae01cc036c06d12a2032c4954073845210dc084407180f22a9c004800b0a4a039c06382bb206e01b4127806f8c7a0142036c95101de2532022c00b006a14bc0098035002e0604022806d0016156c02c86230c3a441c03c8aa7070205a421e80cd0cba258a036c00b0ab60164311910700f22a9c6ef83810b4a01b41148bc3049e08841528477171d01b6028896f00cb17ac4a6404588c6002a01ac0170016060401a84630089016e7e082b500bd0116004800b00b2156c022838300b500d600b800b0302117c04b80650aca01b401a83ee80db01942b2800b08be025c2cd803502290196004800b08be025c2ad80450712016e3118078808b003c006836b0362046418440378aca00d61cd90e300bd00c600480511256048c512402f822e386200bc00b03020024017801701b2037c0728097012200c429280130d66081c2818fc10bca00dc01a861900d900de0d48093069a473c11781de8063024404b80e501b2002c018855b0c26188c7e080dd0cce3a2421a8437006e088477a4031812e039406f80d9001606a470c85e50062358c0038045207e0ae48fe85dc808b186425b814f07c604fc01d814301120b0c17c80cb198d00ee0048931128224d44a1803d08ca0512018c00901ca025c06f85e5006200d633381ed056e070c1618ec105163ba2018c1a9034644b4048809701ca036417783990aca47f4492800705720f8c15b81131d5235741628e76802f00240c0800b005e00ec26f803508c600c4027803f0a8e153400085c91f820ad4828801701ce15c42b780c5037e099a01ac3831bbe00d201fc00b08c63f0415a8e1720a2005c00680e70c52031472f81ef1fde1ce2018c00b030200ec26f802f248206047048623008a06bc0b380b30016060402281af02ce188c01d84df04b618647048463005e00c433380f912de03342038ede8063000c01f806500b60a1c018852500db053c35140658b1e165475e403f800648fc01f8bf080b7019410f870d0e261eac830808517362f445fe879b17c100c6326808d1aa6303c7738b271cb600c475f40458c46002c0c0803b09be096c7048463005e002439680e7044e07bc2cb864d0cce011404680f9019e015602a8eb505362fe202ac2b3016d00ee017800b030200240da801901ee05bc03d846320aa00ce3118114805f060400584db08c64154311802f006606d400c811500f212a464b80b080670a0400584db03fa036406f809702aa069c05390bd1aed00be00584db20aa188c23180210a5e004c0178097034e179432683e303f633f4058402f836a006403c80f707d10026005802f00123fcc019818103c2387418480d9014100ce00580090a62004c7f9802f00a200cc7fe89ba8067002c0048ff302e204bc18684630a62004c0178033038e00ec02e805500b6022430e848480b72a9c02d405d829604a41f18d0c80b70c6c15c921f050900ee00580091fe605c4097830d08c614c4009802f0c9a403401d80550112483464b80f080ab002c0048ff3061a00cc0e3853101ae3f840fa8f610656477c8ec403b801614c4009802f0012118c8068ff3025e0c3406f815d01110026005800906be3d6c063802f1fd60604019853100b600ec009805080770fe428f81b90216) (ReplayFast.packedGroup 6 0x36005800702e2007c18684d9061e0014001852f0012003471090fb235a156406b82ad0c2601bc01d400d89b205fc4b780830145000e00584d9000e002412d85e518fe0e0c1c0800d0aca0b1c001817f212a12344b74003801613641c08bc5003e008c63f8ddf050e0b1c2b28583070600ac0068b4f0bca096c0038025003a000c0138083010205d410f870d1fa21ed401780fd18d200b4789402f896e018c0168c39094a3192016c20904be240c0568103062d009e63f8003178a17940238c0d04be240c0e48bb0803b002c26c8007003a08cc14c8027094a00b42058068805b12940358b64804f2da42058c02803b002c26c8007003a0102012c00b09b200940038171001216f484a808302d208a42058b60804b33b4678823316fd008e6528006803f002c26c8007003e096c2f2920d1bbe0e0c1c08bc5169e00342b285a5004a08e40138be102ee0a84011402784662d9c2058be6804b001c84a814d12ba04343208d0c803f002c26c8025003e360c6bf82ab04a6361c2138d80803f009400584d91756007c6c14025801613642978007004e39e4012803d0053001c0048028804f001c0048027058600a6008817e804f0b0c0038009001605fc29385590c4625bc0418be505562f72012cbe11cf205ec1468d4700471294742401f856635fa00ec01d1b5a083414d84a51b4500760c2817b1a3a339414d84a51a31006e06088b1017604ac8af4011800e05c400580df0022010a00cc30d061e00148614017801201b2007c00f001600640038139002e26144a8801b132e072c092802501d6014200dc951130a0064003805700461dbc0284017801600642938007001e04e40dd8463097e119400f801b003a03040e58051002e146409e821b07ee463a00dc007001e04e4232801a804b002c71080df08c61acc39c85970be646bc03382b103662ef2011c00b0032149c003800f027212240b88009050e085417f8151025640f41878d38803f040408690fb002d006e0dd802504961c144c64019800e003c00d81f90272006200dc0072376003a00bc017130d006648180251211005e0128996801f0024498893304b2001c25f8465001e250428b801911ee06e41a2810b015e076c00b81d68033002400789410a2e001c4998465097e0d6c30080190e721dbc31b81010cb612043f086b080330024007894112660d6c00c8930801f0024495800b0036003c47b401b801224cc300800b000e24ac00d82910a46118c1008465097e0d6c49882590a36042c00f837308fe1df437b8278803f10fc45f85e90152076a007c01d0396003a00dc4bf0d660144182822c803312d402840178de21bd43a48781080a11fa007c007001224c449a805700a1001e005800f0032137c003852308b2442c0048017222e45a445880c10036014419e81a90356039c13d8623056a0ff4027914d029a00cc4954017802e001c08f80510246002c007801909be001c2918459221612dc0048f630fa6007c37b80db1285007e32d8161004e074c4984017803e002c00c80070a4611648858017131e008613689a0802f0d74005800f0032137c25b8021121e190447e8219002d008684b87e50faa08c4005800f0032137c00384590b0a3d4486289b4803f002c00c80070a4611648858009128623dc49a851b022202ac499401b88b2030c06081fe8033235446b800904da231a007c0190012003c4634019801e235413688d6801f002c003800f03de0024036800b040e0144091852308b2442c2ad8623211e187484580df022a1c5421f814d060e0adc1e983870d59003e005800708b2156c0fe908f0a46442c103861d0c46008c84580df018204541a1871500a20f8c326824f12e2026401c4007801606040078019000e118c010801b0052037c03c804d018a007c016815720d100b6014801b0042037c03c804d022a00dc03c40298042006c004802901b201e408a802d01b2002415d8036805b055c0d883ed01a604b2014c0e7012e0164014842d02ae2aa2014c0970bca081c010809703ee064200dc01b0043002c2318e1a8037006c005852702a20024014845f004208ac2ad8079022a17cc03e802d01ae02f40a38389206e098c3098495005e023449581070062337433a8cd2806307946a984371ab500be5e18109049e03240f2867b1a822e7c1218d44805b00840738e1921c604741f2402980160b1c23180788037002c06c80df01ca024c0488b99005e07f40148325014d001e00584630016060426f8019001e0024003803f0302003c00c801b0062002c26d8153000e137c016800b09b6137c0a787bb00aa186446c83e28063002c26d8031034a067c0a9800709be188c01a804f032a1efc91380990aca088c5de4035800e01141f18034808b002c2a38012806b002c26f83810b4a159436c862309b600d4028909506ba093c47e89591e9a25c200dc181001e0064003800b09b6137c25b801b008a151c311804f0db2377c1c182c7070206bc00685650b4a0bcc009803507c64254127805312e101160c0800f0032006c003800b09be0024022804f029e186446c80550192023402d805f04a60a6c5fd405f980e0acc75b405b809e2f3c0018c13048604cc6a68d911c9a07943bf8cb280ab01547738c0f051a3afa022c00b09be002401fc383169e0aec0734033804e25c200dc00b0036)) (q (ReplayFast.packedGroup 4 0x484780030002002c2978463045604d4003800900a201c400285eb02fe46d2002c93103f246d2001c00b00060004231855b0c3a36ec268800680070004005852f08c608ac09a800702e2002402885bd0ab60c1430e862309a218f47938e971e62063c79d8e61048a3892000c00b08c6002c00084d90a5e001c0b88003000a0c3c00680130c9a0172006c00702e20024008801a800b000400181cb023e002c26c800702e2002400285bd042500160038009043201441448903121209b447b40038006001a000c0070002000e18280168003000400f800b09b2001c0b8861d00310006001801f00161364297800702e2003400a80010a4e156400286130c460c3c71090fb01ae0aa4156803b0586013c848822901c5001616e800a8003007c000800702e2002c18786b31f6100060068003003e005400e80b500161364297800702e20c34187800504fe15643118001009e1294251800700a24244178832f093e02940628049009601a42468064803b002c26c800702e20024028803d0b7a020c5fb806100e100560068003003e002c26c852f000e05c400480df002202d4186830f0b7a0014009803d0ab201443118219051201c4768400d801613642978007001a00a4008801300290036005800702e2007c18684d9061e001400686232185) (ReplayFast.packedGroup 0 0x2003c4c780090042250a000c00b0a5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28272 : (runProg 6 (evenMask 217) (s28272,get4 s28272 0) p28272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h32 h39 h42 h60 h63 h64 h72 h80 h88 h103 h106 h120 h124 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s28272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4087,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z798 u8 8) u32 32),Z6000,(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7525,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z150,(R (R Z4515 u32 32) u96 96),Z150,Z150⟩,⟨(R u93 Z1286 93),(R Z6314 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2159 42),(R Z7068 u80 80),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 Z3072 60),Z7695,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z459,(R (R Z5088 u86 86) u87 87),Z459,Z459⟩,⟨(R u60 Z1428 60),Z6564,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),Z7209,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3464,(R Z7793 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z573,(R Z5385 u84 84),Z573,Z573⟩,⟨(R Z1759 u106 106),Z6750,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2521 113),(R Z7435 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4184,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z6064,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1969,(R Z6873 u64 64),Z1969,Z1969⟩,⟨(R u120 Z2883 120),(R Z7545 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4556,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z6348 u64 64) u80 80),Z1343,Z1343⟩,⟨Z2220,Z7091,Z2220,Z2220⟩,⟨Z3195,Z7720,Z3195,Z3195⟩⟩,⟨⟨Z499,(R (R Z5143 u32 32) u96 96),Z499,Z499⟩,⟨(R u93 Z1484 93),Z6608,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z7272,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3528,(R Z7814 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z599,(R (R (R Z5536 u32 32) u87 87) u96 96),Z599,Z599⟩,⟨Z1820,Z6774,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z7454 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4315 u86 86) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,Z6140,Z991,Z991⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6942 u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7565 u64 64),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4910 u32 32) u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1362,Z6412,Z1362,Z1362⟩,⟨(R u60 Z2248 60),Z7145,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3325,Z7746,Z3325,Z3325⟩⟩,⟨⟨Z533,(R (R Z5259 u32 32) u96 96),Z533,Z533⟩,⟨(R u29 Z1506 29),Z6656,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u47 47) u64 64),Z7314,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3575,Z7833,Z3575,Z3575⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5661 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1836,Z6798,Z1836,Z1836⟩,⟨(R u113 Z2602 113),(R (R Z7473 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4387 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),Z6224,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6994,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u63 Z3018 63),Z7613,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u72 Z392 72),Z4992,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1400,Z6520,Z1400,Z1400⟩,⟨(R (R Z2289 u106 106) u124 124),Z7180,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3382,Z7769,Z3382,Z3382⟩⟩,⟨⟨Z557,(R Z5350 u84 84),Z557,Z557⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6714,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2498 49),(R Z7400 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3649⟩,⟨⟨Z722,Z5942,Z722,Z722⟩,⟨Z1857,Z6831,Z1857,Z1857⟩,⟨(R Z2705 u61 61),Z7494,(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6012,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1937,Z6856,Z1937,Z1937⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7533,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4519 u32 32) u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1310,(R Z6321 u80 80),Z1310,Z1310⟩,⟨Z2189,(R Z7077 u80 80),Z2189,Z2189⟩,⟨(R u60 Z3076 60),Z7705,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z471,(R (R (R Z5104 u32 32) u87 87) u96 96),Z471,Z471⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z6570,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2325 109),Z7241,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3471,Z7798,Z3471,Z3471⟩⟩,⟨⟨Z578,(R (R (R Z5443 u32 32) u86 86) u96 96),Z578,Z578⟩,⟨(R Z1763 u106 106),Z6755,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2525 49),(R Z7439 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4211 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z934 u86 86),Z6076,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1974,(R Z6880 u64 64),Z1974,Z1974⟩,⟨(R u120 Z2887 120),Z7549,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z247,Z4584,Z247,Z247⟩,⟨Z1347,Z6366,Z1347,Z1347⟩,⟨Z2235,Z7099,Z2235,Z2235⟩,⟨Z3209,Z7730,Z3209,Z3209⟩⟩,⟨⟨(R Z508 u106 106),Z5159,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1488 93),Z6620,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z7286 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3534,Z7819,Z3534,Z3534⟩⟩,⟨⟨Z606,(R Z5575 u87 87),Z606,Z606⟩,⟨Z1824,(R Z6780 u80 80),Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4328 u32 32) u86 86) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,Z6160,Z998,Z998⟩,⟨(R u39 Z2031 39),Z6950,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7583,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u39 Z315 39),Z4927,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1370,Z6428,Z1370,Z1370⟩,⟨(R u42 Z2253 42),(R Z7151 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3339,Z7750,Z3339,Z3339⟩⟩,⟨⟨Z541,Z5283,Z541,Z541⟩,⟨(R u29 Z1510 29),(R Z6672 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2469,Z7349,Z2469,Z2469⟩,⟨Z3595,(R Z7841 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z682,(R (R Z5708 u32 32) u96 96),Z682,Z682⟩,⟨Z1845,Z6803,Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R Z7477 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4428 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1160,(R Z6236 u80 80),Z1160,Z1160⟩,⟨(R Z2133 u106 106),Z7010,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),Z7620,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z406,(R (R Z5006 u32 32) u96 96),Z406,Z406⟩,⟨Z1408,Z6533,Z1408,Z1408⟩,⟨(R Z2293 u124 124),(R Z7187 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3424,Z7774,Z3424,Z3424⟩⟩,⟨⟨Z561,(R Z5357 u84 84),Z561,Z561⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6722,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7406 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3672⟩,⟨⟨(R Z747 u47 47),Z5968,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1862,Z6835,Z1862,Z1862⟩,⟨Z2734,(R Z7500 u64 64),Z2734,Z2734⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6024,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1946,Z6861,Z1946,Z1946⟩,⟨(R u120 Z2874 120),Z7537,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4532 u32 32) u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1323,(R Z6332 u80 80),Z1323,Z1323⟩,⟨Z2199,Z7082,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7710,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u42 Z478 42),Z5117,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u29 Z1468 29),Z6580,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z7249,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3491,(R Z7802 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z582,(R (R (R Z5459 u32 32) u86 86) u96 96),Z582,Z582⟩,⟨Z1800,Z6759,Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R Z7445 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4247,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,Z6092,Z960,Z960⟩,⟨(R u39 Z1981 39),(R Z6900 u64 64),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2927 113),Z7553,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4604,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1353,Z6380,Z1353,Z1353⟩,⟨Z2239,(R Z7106 u64 64),Z2239,Z2239⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7734,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z512,(R (R (R Z5211 u32 32) u86 86) u96 96),Z512,Z512⟩,⟨(R u93 Z1492 93),Z6636,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z7301 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3543,Z7824,Z3543,Z3543⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5602 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1828,(R Z6785 u80 80),Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R Z7464 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4351 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z6184,Z1005,Z1005⟩,⟨(R (R Z2056 u8 8) u56 56),Z6961,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7603,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4943 u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1383,Z6444,Z1383,Z1383⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7158,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3353,Z7754,Z3353,Z3353⟩⟩,⟨⟨Z545,(R (R (R (R Z5329 u32 32) u84 84) u87 87) u96 96),Z545,Z545⟩,⟨Z1553,Z6684,Z1553,Z1553⟩,⟨Z2478,Z7372,Z2478,Z2478⟩,⟨Z3632,Z7846,Z3632,Z3632⟩⟩,⟨⟨Z689,(R (R Z5719 u32 32) u96 96),Z689,Z689⟩,⟨Z1849,Z6810,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z7484 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4470 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R Z6292 u64 64),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u42 Z2145 42),Z7017,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u60 Z3055 60),(R Z7626 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u1 Z420 1),Z5015,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1412,Z6540,Z1412,Z1412⟩,⟨(R u45 Z2301 45),(R Z7196 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3451,Z7779,Z3451,Z3451⟩⟩,⟨⟨Z565,(R (R (R Z5367 u32 32) u84 84) u96 96),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6734,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7412 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3679⟩,⟨⟨(R Z772 u80 80),Z5988,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1867,Z6840,Z1867,Z1867⟩,⟨(R u120 Z2762 120),Z7516,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4148 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z6036,Z900,Z900⟩,⟨Z1960,(R Z6868 u64 64),Z1960,Z1960⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7541,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4546 u32 32) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1332,(R Z6341 u80 80),Z1332,Z1332⟩,⟨(R Z2211 u47 47),Z7087,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7714,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z488,Z5132,Z488,Z488⟩,⟨(R u29 Z1474 29),Z6596,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z7259,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3503,(R Z7807 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z591,(R (R (R Z5521 u32 32) u87 87) u96 96),Z591,Z591⟩,⟨Z1815,Z6770,Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R Z7450 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4275 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z6120,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u39 Z1989 39),Z6924,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u60 Z2947 60),Z7559,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u72 Z277 72),Z4687,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1357,Z6393,Z1357,Z1357⟩,⟨(R u42 Z2243 42),Z7138,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3318,Z7741,Z3318,Z3318⟩⟩,⟨⟨Z519,(R (R Z5247 u32 32) u96 96),Z519,Z519⟩,⟨(R u93 Z1498 93),Z6648,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2453,Z7309,Z2453,Z2453⟩,⟨Z3569,(R Z7829 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5653 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1832,(R Z6791 u80 80),Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R Z7468 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4379 u32 32) u87 87) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z6208,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u72 Z2071 72),Z6984,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u60 Z3003 60),Z7608,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4969 u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1391,Z6504,Z1391,Z1391⟩,⟨Z2273,(R Z7166 u64 64),Z2273,Z2273⟩,⟨Z3372,Z7761,Z3372,Z3372⟩⟩,⟨⟨Z550,(R (R (R Z5341 u32 32) u84 84) u96 96),Z550,Z550⟩,⟨(R u29 Z1567 29),(R Z6700 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),Z7390,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3641,(R Z7852 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5741 u32 32) u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1853,Z6815,Z1853,Z1853⟩,⟨(R Z2651 u56 56),(R (R Z7488 u64 64) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R Z6309 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2154 42),(R Z7033 u64 64),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u60 Z3062 60),Z7689,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z440 65),Z5063,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),Z6552,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z7204,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7785,Z3458,Z3458⟩⟩,⟨⟨Z569,(R Z5376 u84 84),Z569,Z569⟩,⟨(R u42 Z1730 42),Z6744,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2516 113),(R Z7419 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3688⟩,⟨⟨Z778,Z5993,Z778,Z778⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6845,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,(R Z7521 u64 64),Z2787,Z2787⟩,(R (R Z4078 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4088,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z799 u8 8),Z6001,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1925,Z6851,Z1925,Z1925⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z7529,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z161,(R (R Z4516 u32 32) u96 96),Z161,Z161⟩,⟨(R u93 Z1292 93),(R Z6316 u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2160 42),(R Z7069 u80 80),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7696 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z460,(R (R (R Z5091 u32 32) u86 86) u96 96),Z460,Z460⟩,⟨(R u60 Z1429 60),(R Z6565 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2319 109),Z7216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,(R Z7795 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z574,(R Z5388 u84 84),Z574,Z574⟩,⟨(R Z1760 u106 106),Z6751,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2522,(R Z7436 u80 80),Z2522,Z2522⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4195 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z6068,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1971,Z6874,Z1971,Z1971⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7546,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4566,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,Z6352,Z1344,Z1344⟩,⟨Z2223,Z7092,Z2223,Z2223⟩,⟨Z3205,Z7721,Z3205,Z3205⟩⟩,⟨⟨Z502,(R (R Z5146 u32 32) u96 96),Z502,Z502⟩,⟨(R u93 Z1485 93),Z6612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z7274,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3530,(R Z7816 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z600,(R (R (R Z5537 u32 32) u87 87) u96 96),Z600,Z600⟩,⟨Z1821,Z6775,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z7455 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4319 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,Z6148,Z992,Z992⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6944 u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u42 Z2965 42),Z7580,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z291,Z4911,Z291,Z291⟩,⟨Z1365,Z6416,Z1365,Z1365⟩,⟨Z2249,Z7146,Z2249,Z2249⟩,⟨Z3333,(R Z7747 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z534,(R (R Z5262 u32 32) u96 96),Z534,Z534⟩,⟨(R u29 Z1507 29),Z6660,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2460 u47 47) u64 64),Z7323,(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩,⟨Z3578,Z7835,Z3578,Z3578⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5663,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,Z6799,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z7474 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4415 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R Z6230 u64 64),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z7000 u64 64),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7614,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4997,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1403,Z6524,Z1403,Z1403⟩,⟨(R Z2290 u106 106),Z7181,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3408,Z7770,Z3408,Z3408⟩⟩,⟨⟨Z558,(R (R (R Z5352 u32 32) u84 84) u96 96),Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6715,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7402 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩,⟨⟨Z724,Z5956,Z724,Z724⟩,⟨Z1858,Z6832,Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z7495,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6016,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1940,Z6857,Z1940,Z1940⟩,⟨(R u120 Z2871 120),Z7534,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z165,(R (R Z4520 u32 32) u96 96),Z165,Z165⟩,⟨Z1315,(R Z6322 u80 80),Z1315,Z1315⟩,⟨Z2191,(R Z7078 u80 80),Z2191,Z2191⟩,⟨(R (R u60 Z3077 60) u64 64),Z7706,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u42 Z472 42),(R Z5106 u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R Z1462 u96 96) u124 124),Z6572,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2328 109),Z7242,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3472,Z7799,Z3472,Z3472⟩⟩,⟨⟨Z579,(R (R (R Z5454 u32 32) u86 86) u96 96),Z579,Z579⟩,⟨Z1765,Z6756,Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z7442 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3718⟩⟩,⟨⟨⟨Z35,(R (R Z4212 u32 32) u96 96),Z35,Z35⟩,⟨Z936,Z6080,Z936,Z936⟩,⟨Z1975,Z6881,Z1975,Z1975⟩,⟨Z2893,Z7550,Z2893,Z2893⟩⟩,⟨⟨Z255,Z4599,Z255,Z255⟩,⟨Z1348,Z6368,Z1348,Z1348⟩,⟨Z2236,Z7101,Z2236,Z2236⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7731 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),(R (R (R Z5197 u32 32) u84 84) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1489 93),Z6624,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z7296 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3536,Z7820,Z3536,Z3536⟩⟩,⟨⟨Z607,(R (R Z5587 u32 32) u96 96),Z607,Z607⟩,⟨Z1825,(R Z6782 u80 80),Z1825,Z1825⟩,⟨Z2575,(R Z7461 u80 80),Z2575,Z2575⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4332 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R Z6168 u64 64),Z999,Z999⟩,⟨(R u39 Z2032 39),Z6951,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2994 u124 124),(R Z7587 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4939 u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1377,Z6432,Z1377,Z1377⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7152,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3341,Z7751,Z3341,Z3341⟩⟩,⟨⟨Z542,(R (R Z5314 u84 84) u86 86),Z542,Z542⟩,⟨(R u93 Z1532 93),Z6676,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2472,Z7350,Z2472,Z2472⟩,⟨Z3596,(R Z7842 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z685,(R (R Z5711 u32 32) u96 96),Z685,Z685⟩,⟨Z1846,(R Z6805 u64 64),Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4431,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1165,Z6268,Z1165,Z1165⟩,⟨(R u42 Z2138 42),Z7012,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7622 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5007 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z6534,Z1409,Z1409⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7191 u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3427,(R Z7775 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z562,(R Z5358 u84 84),Z562,Z562⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6723,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7407 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3674⟩,⟨⟨(R Z748 u47 47),(R Z5972 u80 80),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1864,Z6837,Z1864,Z1864⟩,⟨Z2754,Z7513,Z2754,Z2754⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4145 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1948,(R Z6862 u64 64),Z1948,Z1948⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z7538 u64 64),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4534 u32 32) u96 96),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1327,(R Z6336 u80 80),Z1327,Z1327⟩,⟨Z2204,Z7084,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7711 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u42 Z479 42),Z5118,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u29 Z1469 29),Z6584,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z7251,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩,⟨⟨Z583,(R (R (R Z5462 u32 32) u86 86) u96 96),Z583,Z583⟩,⟨(R Z1812 u103 103),(R Z6763 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R Z7446 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,(R Z6100 u64 64),Z962,Z962⟩,⟨(R u39 Z1983 39),Z6901,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2928 113),Z7554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4615,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,Z6384,Z1354,Z1354⟩,⟨Z2240,Z7129,Z2240,Z2240⟩,⟨(R u120 Z3304 120),Z7735,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z513,(R (R (R Z5224 u32 32) u87 87) u96 96),Z513,Z513⟩,⟨(R u93 Z1493 93),Z6640,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R Z7302 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3563,Z7825,Z3563,Z3563⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5603 u32 32) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1829,(R Z6786 u80 80),Z1829,Z1829⟩,⟨(R u49 Z2579 49),(R Z7465 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4352 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z6192,Z1009,Z1009⟩,⟨Z2067,Z6963,Z2067,Z2067⟩,⟨Z2999,(R Z7604 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4946 u84 84),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1384,(R Z6448 u64 64),Z1384,Z1384⟩,⟨(R u60 Z2259 60),Z7160,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3355,Z7756,Z3355,Z3355⟩⟩,⟨⟨Z546,(R (R Z5330 u84 84) u87 87),Z546,Z546⟩,⟨(R u29 Z1564 29),(R Z6688 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2482,Z7374,Z2482,Z2482⟩,⟨Z3633,(R Z7848 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z694,(R (R Z5720 u32 32) u96 96),Z694,Z694⟩,⟨Z1850,Z6811,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4471 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R Z6296 u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u42 Z2150 42),Z7018,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u60 Z3056 60),Z7628,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u1 Z421 1),Z5027,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,Z6541,Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z7197 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3452,(R Z7781 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z566,(R (R (R Z5368 u32 32) u84 84) u96 96),Z566,Z566⟩,⟨Z1712,Z6735,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z7415 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3682⟩,⟨⟨(R Z773 u80 80),Z5989,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1869,Z6841,Z1869,Z1869⟩,⟨(R u120 Z2771 120),Z7517,(R u120 Z2771 120),(R u120 Z2771 120)⟩,(R Z4063 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R Z6044 u80 80),Z901,Z901⟩,⟨Z1961,Z6869,Z1961,Z1961⟩,⟨(R u120 Z2880 120),Z7542,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z194,(R (R Z4547 u32 32) u96 96),Z194,Z194⟩,⟨Z1333,(R Z6342 u80 80),Z1333,Z1333⟩,⟨(R Z2212 u47 47),Z7088,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7715,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z491,(R (R Z5138 u32 32) u96 96),Z491,Z491⟩,⟨(R u29 Z1475 29),(R Z6598 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z7265,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3505,Z7808,Z3505,Z3505⟩⟩,⟨⟨Z593,(R Z5526 u87 87),Z593,Z593⟩,⟨(R Z1817 u103 103),Z6771,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),(R Z7451 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4276 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z6128,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u39 Z1990 39),(R Z6936 u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u60 (R u42 Z2949 42) 60),(R Z7560 u64 64),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨Z282,Z4688,Z282,Z282⟩,⟨Z1358,Z6396,Z1358,Z1358⟩,⟨(R u42 Z2244 42),Z7139,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3319,Z7742,Z3319,Z3319⟩⟩,⟨⟨Z522,Z5249,Z522,Z522⟩,⟨(R u93 Z1499 93),(R Z6650 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7310,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3570,Z7830,Z3570,Z3570⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5654 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1833,(R (R Z6792 u64 64) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2589 49),(R Z7469 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4380 u32 32) u87 87) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z6212,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6986,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7609,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4980 u32 32) u96 96),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1394,Z6508,Z1394,Z1394⟩,⟨Z2275,(R Z7169 u64 64),Z2275,Z2275⟩,⟨Z3373,Z7763,Z3373,Z3373⟩⟩,⟨⟨Z551,(R Z5342 u84 84),Z551,Z551⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6704,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2486 u80 80),Z7392,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3642⟩,⟨⟨(R Z719 u80 80),(R (R Z5745 u32 32) u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1854,(R Z6817 u64 64),Z1854,Z1854⟩,⟨(R u120 Z2660 120),Z7490,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4507,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),(R Z6310 u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u42 Z2156 42),Z7039,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 Z3066 60),Z7691,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5075 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1422 60),Z6556,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),Z7206,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z7786 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z570,(R Z5377 u84 84),Z570,Z570⟩,⟨Z1735,(R Z6747 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2517 113),(R Z7421 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3691⟩,⟨⟨Z781,Z5994,Z781,Z781⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6847 u64 64),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7522,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,(R (R Z4079 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4099,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z801 u8 8) u32 32),Z6004,(R (R Z801 u8 8) u32 32),(R (R Z801 u8 8) u32 32)⟩,⟨Z1930,Z6853,Z1930,Z1930⟩,⟨(R u120 Z2867 120),Z7531,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z4517 u32 32) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1304,(R Z6318 u80 80),Z1304,Z1304⟩,⟨(R u42 Z2161 42),(R Z7073 u80 80),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7697,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u42 Z466 42),(R Z5093 u86 86),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u60 Z1433 60),(R Z6566 u64 64),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2320 109),Z7220,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,(R Z7796 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z576,(R (R (R (R Z5420 u32 32) u86 86) u87 87) u96 96),Z576,Z576⟩,⟨Z1761,Z6753,Z1761,Z1761⟩,⟨(R u49 Z2523 49),(R Z7437 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z6072,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1972,Z6876,Z1972,Z1972⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7547,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4568,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,Z6360,Z1345,Z1345⟩,⟨Z2224,Z7093,Z2224,Z2224⟩,⟨Z3207,(R Z7722 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z506,Z5148,Z506,Z506⟩,⟨(R u93 Z1486 93),Z6616,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z7276,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3531,(R Z7817 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z601,(R (R (R Z5540 u32 32) u87 87) u96 96),Z601,Z601⟩,⟨Z1822,(R Z6778 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z7457 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4326 u32 32) u86 86) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z6152,Z993,Z993⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z6945 u64 64) u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2979,Z7581,Z2979,Z2979⟩⟩,⟨⟨(R Z298 u86 86),Z4916,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1368,Z6420,Z1368,Z1368⟩,⟨(R u60 Z2250 60),Z7147,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3335,Z7748,Z3335,Z3335⟩⟩,⟨⟨Z536,(R (R Z5263 u32 32) u96 96),Z536,Z536⟩,⟨(R u29 Z1508 29),Z6664,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2466,Z7326,Z2466,Z2466⟩,⟨Z3589,Z7838,Z3589,Z3589⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5666,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1838,Z6800,Z1838,Z1838⟩,⟨(R u113 Z2604 113),(R Z7475 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4426 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),(R Z6232 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z7001,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7617 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5002 u32 32) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1406,Z6528,Z1406,Z1406⟩,⟨(R (R Z2291 u106 106) u124 124),Z7182,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3417,Z7771,Z3417,Z3417⟩⟩,⟨⟨Z559,(R Z5353 u84 84),Z559,Z559⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6716 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7403 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3654⟩,⟨⟨Z729,Z5960,Z729,Z729⟩,⟨Z1859,Z6833,Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z7496,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6020,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,Z6858,Z1943,Z1943⟩,⟨(R u120 Z2872 120),Z7535,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z4530 u32 32) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1321,(R Z6324 u80 80),Z1321,Z1321⟩,⟨Z2197,(R Z7080 u80 80),Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z7707,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u42 Z475 42),(R Z5109 u87 87),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),Z6573,(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨Z2329,Z7245,Z2329,Z2329⟩,⟨Z3488,Z7800,Z3488,Z3488⟩⟩,⟨⟨Z580,(R (R (R Z5455 u32 32) u86 86) u96 96),Z580,Z580⟩,⟨(R u39 Z1770 39),Z6757,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4219,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z6084,Z941,Z941⟩,⟨Z1976,Z6887,Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z7551 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z256,Z4602,Z256,Z256⟩,⟨Z1349,Z6370,Z1349,Z1349⟩,⟨Z2237,Z7102,Z2237,Z2237⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7732 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5198 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1490 93),(R Z6628 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R Z7298 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3538,Z7821,Z3538,Z3538⟩⟩,⟨⟨Z611,(R (R Z5598 u32 32) u96 96),Z611,Z611⟩,⟨Z1826,(R Z6783 u80 80),Z1826,Z1826⟩,⟨(R u49 Z2576 49),(R Z7462 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4334 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,(R Z6176 u80 80),Z1003,Z1003⟩,⟨(R u39 Z2035 39),Z6953,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7589,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4941 u32 32) u84 84) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1380,Z6436,Z1380,Z1380⟩,⟨(R u42 Z2255 42),Z7154,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3351,Z7752,Z3351,Z3351⟩⟩,⟨⟨Z543,(R (R (R (R Z5316 u32 32) u84 84) u86 86) u96 96),Z543,Z543⟩,⟨(R u93 Z1533 93),Z6680,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2473,Z7354,Z2473,Z2473⟩,⟨Z3613,Z7844,Z3613,Z3613⟩⟩,⟨⟨Z686,(R (R Z5712 u32 32) u96 96),Z686,Z686⟩,⟨Z1847,Z6807,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7479 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4435,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z6272,Z1167,Z1167⟩,⟨(R u42 Z2139 42),Z7014,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3051 u127 127),Z7623,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5010 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,Z6536,Z1410,Z1410⟩,⟨(R u45 Z2298 45),(R Z7194 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3433,Z7776,Z3433,Z3433⟩⟩,⟨⟨Z563,(R (R (R Z5363 u32 32) u84 84) u96 96),Z563,Z563⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6725,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7409 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3675⟩,⟨⟨(R Z750 u47 47),Z5976,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1865,(R Z6838 u64 64),Z1865,Z1865⟩,⟨(R Z2755 u56 56),Z7514,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4146 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R Z6028 u64 64),Z894,Z894⟩,⟨Z1949,Z6863,Z1949,Z1949⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7539,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4535 u32 32) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1329,(R Z6338 u80 80),Z1329,Z1329⟩,⟨Z2209,Z7085,Z2209,Z2209⟩,⟨Z3158,Z7712,Z3158,Z3158⟩⟩,⟨⟨Z480,(R (R Z5127 u32 32) u96 96),Z480,Z480⟩,⟨(R u29 Z1471 29),Z6588,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),(R Z7256 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3498,Z7805,Z3498,Z3498⟩⟩,⟨⟨Z584,(R Z5464 u86 86),Z584,Z584⟩,⟨(R Z1813 u103 103),(R Z6764 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),(R Z7447 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4270 u32 32) u84 84) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z6112 u80 80),Z982,Z982⟩,⟨(R u39 Z1984 39),(R Z6902 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2933 113),(R Z7556 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4616,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1355,Z6388,Z1355,Z1355⟩,⟨Z2241,Z7134,Z2241,Z2241⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z7738,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z517,(R (R Z5236 u32 32) u96 96),Z517,Z517⟩,⟨(R u93 Z1495 93),Z6644,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7305 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3564,Z7827,Z3564,Z3564⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5606 u32 32) u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1830,(R Z6787 u80 80),Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R Z7466 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R (R (R Z4377 u32 32) u87 87) u96 96),Z88,Z88⟩,⟨(R Z1014 u24 24),Z6200,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u72 Z2069 72),(R Z6970 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7606,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u72 Z380 72),(R (R (R Z4955 u32 32) u86 86) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1385,Z6496,Z1385,Z1385⟩,⟨(R u60 Z2261 60),(R Z7162 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3357,Z7757,Z3357,Z3357⟩⟩,⟨⟨Z547,(R (R Z5335 u84 84) u87 87),Z547,Z547⟩,⟨(R u29 Z1565 29),Z6692,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),Z7380,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3635,(R Z7850 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z695,(R (R Z5723 u32 32) u96 96),Z695,Z695⟩,⟨Z1851,Z6812,Z1851,Z1851⟩,⟨Z2628,(R Z7486 u80 80),Z2628,Z2628⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4474,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R Z6300 u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u42 Z2151 42),Z7025,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u60 Z3060 60),(R Z7629 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z429,Z5042,Z429,Z429⟩,⟨Z1415,Z6544,Z1415,Z1415⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7200 u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3454,Z7783,Z3454,Z3454⟩⟩,⟨⟨Z567,(R (R (R Z5371 u32 32) u84 84) u96 96),Z567,Z567⟩,⟨(R u42 Z1723 42),Z6742,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2514 113),(R Z7417 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3683⟩,⟨⟨(R Z774 u80 80),Z5990,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1870,Z6842,Z1870,Z1870⟩,⟨(R u120 Z2774 120),Z7519,(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4167,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,Z6052,Z906,Z906⟩,⟨Z1962,Z6871,Z1962,Z1962⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7543,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4548 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1337,(R Z6344 u80 80),Z1337,Z1337⟩,⟨(R Z2214 u47 47),Z7089,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7716,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z496,(R (R Z5139 u32 32) u96 96),Z496,Z496⟩,⟨(R u29 Z1477 29),(R Z6600 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z7266,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3506,Z7810,Z3506,Z3506⟩⟩,⟨⟨Z594,(R (R (R Z5532 u32 32) u87 87) u96 96),Z594,Z594⟩,⟨Z1818,Z6772,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4280 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u84 84),Z6132,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1996 39),(R Z6938 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 (R u42 Z2958 42) 60),Z7562,(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨(R u72 Z284 72),Z4703,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1359,(R Z6400 u64 64),Z1359,Z1359⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7142,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3320,Z7743,Z3320,Z3320⟩⟩,⟨⟨Z530,Z5256,Z530,Z530⟩,⟨Z1500,(R Z6652 u64 64),Z1500,Z1500⟩,⟨(R Z2457 u47 47),Z7311,(R Z2457 u47 47),(R Z2457 u47 47)⟩,⟨Z3572,(R Z7831 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5657 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1834,Z6793,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R Z7471 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4382 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1101,Z6216,Z1101,Z1101⟩,⟨(R u120 Z2073 120),Z6987,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7611 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4981,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1395,Z6512,Z1395,Z1395⟩,⟨Z2277,Z7170,Z2277,Z2277⟩,⟨Z3375,(R Z7767 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z555,(R Z5343 u84 84),Z555,Z555⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6708 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2487 u80 80),Z7395,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3644⟩,⟨⟨(R Z720 u80 80),Z5756,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1855,Z6829,Z1855,Z1855⟩,⟨(R (R Z2678 u84 84) u124 124),Z7492,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4513 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1267 29),(R Z6312 u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u42 Z2157 42),(R Z7053 u80 80),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 Z3067 60),Z7692,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5077 u32 32) u84 84) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),Z6560,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2316 109),Z7207,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,Z7789,Z3462,Z3462⟩⟩,⟨⟨Z571,(R Z5380 u84 84),Z571,Z571⟩,⟨Z1750,Z6748,Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3707⟩,⟨⟨Z784,Z5996,Z784,Z784⟩,⟨(R u109 Z1906 109),Z6848,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2802 63),Z7523,(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R (R Z4080 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4100,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z803 u8 8) u32 32),Z6008,(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,⟨Z1936,(R Z6855 u64 64),Z1936,Z1936⟩,⟨(R u120 Z2868 120),Z7532,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4518 u32 32) u96 96),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1307,(R Z6320 u80 80),Z1307,Z1307⟩,⟨(R u42 Z2162 42),(R Z7076 u80 80),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7703,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u42 Z469 42),(R Z5103 u87 87),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1442,(R Z6568 u64 64),Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z7240,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3470,Z7797,Z3470,Z3470⟩⟩,⟨⟨Z577,(R (R (R Z5432 u32 32) u86 86) u96 96),Z577,Z577⟩,⟨(R Z1762 u106 106),Z6754,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2524 49),(R Z7438 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4210 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),Z6074,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1973,(R Z6877 u64 64),Z1973,Z1973⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7548,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z244,Z4572,Z244,Z244⟩,⟨Z1346,Z6365,Z1346,Z1346⟩,⟨Z2225,(R Z7094 u64 64),Z2225,Z2225⟩,⟨Z3208,Z7725,Z3208,Z3208⟩⟩,⟨⟨(R Z507 u106 106),Z5152,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1487 93),Z6617,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z7285,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3533,Z7818,Z3533,Z3533⟩⟩,⟨⟨Z605,(R Z5553 u87 87),Z605,Z605⟩,⟨Z1823,(R Z6779 u80 80),Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R Z7459 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4327 u32 32) u86 86) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,Z6156,Z997,Z997⟩,⟨Z2030,Z6949,Z2030,Z2030⟩,⟨Z2990,Z7582,Z2990,Z2990⟩⟩,⟨⟨Z300,(R (R Z4926 u32 32) u96 96),Z300,Z300⟩,⟨Z1369,Z6424,Z1369,Z1369⟩,⟨(R u60 Z2252 60),Z7149,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3337,Z7749,Z3337,Z3337⟩⟩,⟨⟨Z539,(R (R Z5266 u32 32) u96 96),Z539,Z539⟩,⟨(R u29 Z1509 29),Z6668,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,Z7345,Z2467,Z2467⟩,⟨Z3591,Z7840,Z3591,Z3591⟩⟩,⟨⟨Z671,Z5693,Z671,Z671⟩,⟨Z1840,Z6801,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z7476 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4427 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1120,(R Z6234 u80 80),Z1120,Z1120⟩,⟨(R u109 Z2122 109),Z7009,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7618,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5003 u32 32) u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1407,(R Z6532 u64 64),Z1407,Z1407⟩,⟨(R (R Z2292 u106 106) u124 124),Z7183,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3422,Z7773,Z3422,Z3422⟩⟩,⟨⟨Z560,(R Z5354 u84 84),Z560,Z560⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6720,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z7405 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3671⟩,⟨⟨Z730,Z5964,Z730,Z730⟩,⟨Z1860,Z6834,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7498,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6021,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1945,Z6860,Z1945,Z1945⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7536,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z4531 u32 32) u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1322,(R Z6328 u80 80),Z1322,Z1322⟩,⟨Z2198,(R (R Z7081 u64 64) u80 80),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7709,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z476,(R (R Z5116 u32 32) u96 96),Z476,Z476⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z6576,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z7248,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3489,Z7801,Z3489,Z3489⟩⟩,⟨⟨Z581,(R (R (R Z5458 u32 32) u86 86) u96 96),Z581,Z581⟩,⟨Z1789,Z6758,Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R Z7444 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4235,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,Z6088,Z959,Z959⟩,⟨(R u39 Z1978 39),Z6893,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2921 113),Z7552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z267,Z4603,Z267,Z267⟩,⟨Z1351,Z6376,Z1351,Z1351⟩,⟨Z2238,Z7103,Z2238,Z2238⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7733,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),(R Z5203 u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1491 93),Z6632,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R Z7300 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,Z7823,Z3540,Z3540⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5599 u32 32) u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1827,(R Z6784 u80 80),Z1827,Z1827⟩,⟨(R u49 Z2577 49),(R Z7463 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4335 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z6180,Z1004,Z1004⟩,⟨Z2041,(R Z6958 u64 64),Z2041,Z2041⟩,⟨(R (R Z2996 u106 106) u124 124),Z7601,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4942 u84 84),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1382,Z6440,Z1382,Z1382⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7155,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3352,(R Z7753 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z544,(R (R Z5317 u84 84) u86 86),Z544,Z544⟩,⟨(R u93 Z1536 93),Z6682,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2475,Z7367,Z2475,Z2475⟩,⟨Z3620,(R Z7845 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z688,(R (R Z5715 u32 32) u96 96),Z688,Z688⟩,⟨Z1848,Z6809,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R Z7481 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4451,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),Z6280,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u42 Z2144 42),(R Z7015 u64 64),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u60 Z3054 60),Z7625,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u1 Z415 1),Z5012,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,Z6538,Z1411,Z1411⟩,⟨(R u45 Z2299 45),(R Z7195 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,Z7778,Z3434,Z3434⟩⟩,⟨⟨Z564,(R (R (R Z5364 u32 32) u84 84) u96 96),Z564,Z564⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6730 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3677⟩,⟨⟨(R Z771 u80 80),Z5980,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1866,Z6839,Z1866,Z1866⟩,⟨(R Z2757 u56 56),Z7515,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4147 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z896,Z6032,Z896,Z896⟩,⟨Z1951,Z6865,Z1951,Z1951⟩,⟨(R u120 Z2877 120),Z7540,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4536 u32 32) u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1330,(R Z6340 u80 80),Z1330,Z1330⟩,⟨(R Z2210 u47 47),Z7086,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7713,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z486,Z5129,Z486,Z486⟩,⟨(R u29 Z1473 29),Z6592,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7257,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩,⟨⟨Z585,(R (R (R Z5510 u32 32) u87 87) u96 96),Z585,Z585⟩,⟨(R Z1814 u103 103),Z6766,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),(R Z7448 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4274 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z6113,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u39 Z1987 39),(R Z6916 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2946,Z7557,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z275 72),Z4676,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1356,Z6392,Z1356,Z1356⟩,⟨Z2242,Z7137,Z2242,Z2242⟩,⟨Z3317,(R Z7740 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z518,Z5245,Z518,Z518⟩,⟨(R u93 Z1497 93),Z6645,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R (R Z7306 u64 64) u80 80),Z2435,Z2435⟩,⟨Z3566,Z7828,Z3566,Z3566⟩⟩,⟨⟨(R Z617 u80 80),Z5608,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1831,(R Z6788 u80 80),Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R (R Z7467 u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4378 u32 32) u87 87) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z6204,Z1042,Z1042⟩,⟨(R u120 Z2070 120),Z6982,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3002 60),Z7607,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R (R Z4968 u32 32) u87 87) u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1388,Z6500,Z1388,Z1388⟩,⟨(R u60 Z2262 60),Z7165,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3359,(R Z7758 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z5340 u84 84),Z548,Z548⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6696,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2484 u80 80),Z7385,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3637,(R Z7851 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z696,(R (R Z5738 u32 32) u96 96),Z696,Z696⟩,⟨Z1852,Z6813,Z1852,Z1852⟩,⟨(R u60 Z2648 60),(R (R Z7487 u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4479,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R Z6308 u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u42 Z2152 42),Z7029,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u60 Z3061 60),Z7630,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5062 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z6548,Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R (R Z7201 u64 64) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,Z7784,Z3456,Z3456⟩⟩,⟨⟨Z568,(R Z5373 u84 84),Z568,Z568⟩,⟨(R u42 Z1729 42),Z6743,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2515 113),(R Z7418 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3684⟩,⟨⟨Z776,Z5992,Z776,Z776⟩,⟨Z1871,Z6843,Z1871,Z1871⟩,⟨(R Z2785 u86 86),Z7520,(R Z2785 u86 86),(R Z2785 u86 86)⟩,(R Z4067 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4171,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,Z6060,Z907,Z907⟩,⟨Z1963,Z6872,Z1963,Z1963⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7544,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4553,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,(R (R Z6346 u64 64) u80 80),Z1342,Z1342⟩,⟨Z2217,Z7090,Z2217,Z2217⟩,⟨(R Z3183 u61 61),Z7718,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z497,(R (R Z5142 u32 32) u96 96),Z497,Z497⟩,⟨(R (R u29 Z1483 29) u61 61),Z6604,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2338 45),(R Z7271 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3508,(R Z7811 u64 64),Z3508,Z3508⟩⟩,⟨⟨Z595,(R (R (R Z5533 u32 32) u87 87) u96 96),Z595,Z595⟩,⟨Z1819,Z6773,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R Z7453 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4314 u86 86) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),Z6136,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6941 u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u60 Z2959 60),(R Z7563 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u72 Z286 72),Z4704,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1360,Z6408,Z1360,Z1360⟩,⟨(R u42 Z2246 42),(R Z7144 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3323,Z7745,Z3323,Z3323⟩⟩,⟨⟨Z531,(R (R Z5258 u32 32) u96 96),Z531,Z531⟩,⟨(R u29 Z1505 29),Z6653,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u47 47) u64 64),Z7312,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩,⟨Z3574,(R Z7832 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5658 u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1835,Z6795,Z1835,Z1835⟩,⟨(R u49 Z2591 49),(R Z7472 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4384 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z6220,Z1114,Z1114⟩,⟨(R u72 Z2074 72),(R Z6991 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3009 60),Z7612,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4991 u32 32) u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1396,Z6516,Z1396,Z1396⟩,⟨Z2286,(R Z7173 u80 80),Z2286,Z2286⟩,⟨Z3376,(R Z7768 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z556,(R Z5347 u84 84),Z556,Z556⟩,⟨(R u93 Z1591 93),(R Z6712 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R Z7398 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3647⟩,⟨⟨(R Z721 u80 80),Z5759,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1856,Z6830,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7493,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3879⟩⟩,⟨⟨⟨Z141,(R (R Z4514 u32 32) u96 96),Z141,Z141⟩,⟨(R u93 Z1281 93),(R Z6313 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 Z2158 42),Z7054,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 Z3068 60),Z7694,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z455,(R Z5078 u84 84),Z455,Z455⟩,⟨Z1427,Z6561,Z1427,Z1427⟩,⟨(R u109 Z2317 109),Z7208,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,Z7792,Z3463,Z3463⟩⟩,⟨⟨Z572,(R Z5384 u84 84),Z572,Z572⟩,⟨Z1751,(R Z6749 u80 80),Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R Z7434 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3708⟩,⟨⟨Z790,Z5998,Z790,Z790⟩,⟨(R Z1920 u103 103),Z6849,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2805 63),Z7524,(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28272 ok28272)
