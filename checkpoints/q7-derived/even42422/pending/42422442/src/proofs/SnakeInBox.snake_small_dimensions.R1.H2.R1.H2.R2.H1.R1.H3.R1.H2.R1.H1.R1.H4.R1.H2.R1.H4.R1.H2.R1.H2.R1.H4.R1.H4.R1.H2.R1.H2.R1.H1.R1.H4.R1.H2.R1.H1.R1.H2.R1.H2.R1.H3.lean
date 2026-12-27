import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s18782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83567179055128) (lf 57349) (lf 57349)) (node (lf 9002857885867424645268) (lf 738671705165398036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321693) (lf 3506485)) (node (node (lf 1188989885655097348) (lf 109963242962996) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16980091037) (lf 7674728330355460833316) (lf 16980091037) (lf 16980091037)) (lf 7047258149) (lf 3277173)) (node (node (lf 47832447000599) (lf 1144014369366392878) (lf 47832447000599) (lf 47832447000599)) (lf 14027399305) (lf 202317522370640) (lf 1144021518205829148)) (node (node (lf 10773348927598900822020) (lf 138004547862560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12544308438262509879364) (lf 9445881521099734106334) (lf 116553870237760))) (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651826838) (lf 7674737328758622568468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9298167940976408625308) (lf 3522881)) (node (node (lf 9887797112474035109892) (lf 13690830912) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 565315) (lf 8560181064089500958776) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3359103)) (node (node (lf 13745439023113) (lf 9298167918430513791028) (lf 13745439023113) (lf 13745439023113)) (lf 100344827885064449117683724) (lf 69826975031351) (lf 13690830915)) (node (node (lf 1351817) (lf 1044943972181000219) (lf 1351817) (lf 1351817)) (lf 12618104422856248672326) (lf 3547567) (lf 954875284275494988))) (node (node (node (lf 11074117765) (lf 810733699129049116) (lf 11074117765) (lf 11074117765)) (node (lf 516157) (lf 8707908120375079010326) (lf 516157) (lf 516157)) (lf 12986944728738600452128) (lf 3391829)) (node (node (lf 1155209) (lf 139651667968076) (lf 1155209) (lf 1155209)) (node (lf 8412670172895966150788) (lf 8707908152260916215888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1621353597059760200) (lf 900809545872900120)) (node (node (lf 10268876937) (lf 1144052852273938496) (lf 10268876937) (lf 10268876937)) (lf 5436399631) (lf 2105589) (lf 17047249022)) (node (node (lf 11068532857727317475340) (lf 8707529810309797806088) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1761433) (lf 3326231) (lf 1144030866671910996))) (node (node (node (lf 9597689991) (lf 14362001452) (lf 9597689991) (lf 9597689991)) (node (lf 1466523) (lf 1062958370958917664) (lf 1466523) (lf 1466523)) (lf 1925349) (lf 3408225)) (node (node (lf 99516339626131) (lf 138546787123244) (lf 99516339626131) (lf 99516339626131)) (lf 44535120437257) (lf 130307833233612) (lf 89620667007004)) (node (node (lf 990895282651873420) (lf 882790749048438804) (lf 990895282651873420) (lf 990895282651873420)) (lf 6510223437) (lf 14020088513050675216444) (lf 98966985769012)) (node (node (lf 64325255864371) (lf 7674728314962298044424) (lf 64325255864371) (lf 64325255864371)) (lf 778267) (lf 3162407) (lf 10200924184)))) (node (node (node (node (lf 1106053) (lf 810731500105793560) (lf 1106053) (lf 1106053)) (node (lf 65424767508519) (lf 936830091722489876) (lf 65424767508519) (lf 65424767508519)) (lf 8389369933) (lf 3178809)) (node (node (lf 1253513) (lf 123157382692916) (lf 1253513) (lf 1253513)) (node (lf 8523358271) (lf 8560226089090658467876) (lf 8523358271) (lf 8523358271)) (lf 16443580645) (lf 3309943)) (node (node (lf 10256777044238889312262) (lf 1008918473160097838) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 13758980235) (lf 9224480056519836713138) (lf 1335342)) (node (node (lf 10847144907794593103878) (lf 936838892849070116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14295916693) (lf 9408965512754617893054) (lf 138549404860480))) (node (node (node (lf 1409359877) (lf 112160655638556) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558553) (lf 9076861015148939018260) (lf 35737953558553) (lf 35737953558553)) (lf 8523620447) (lf 3162439)) (node (node (lf 13758472325) (lf 16912449600) (lf 13758472325) (lf 13758472325)) (node (lf 1614019) (lf 8707908139066776682552) (lf 1614019) (lf 1614019)) (lf 6912794663) (lf 3473791)) (node (node (lf 31337759301641) (lf 7822338321638029361206) (lf 31337759301641) (lf 31337759301641)) (lf 114912724082885) (lf 16577880247) (lf 14228676692)) (node (node (lf 1515657) (lf 1062977065811017832) (lf 1515657) (lf 1515657)) (lf 14967038151) (lf 3260681) (lf 1008918473160097859))) (node (node (node (lf 13221798021) (lf 7822338307344378200092) (lf 13221798021) (lf 13221798021)) (node (lf 1007677) (lf 1062939679260966944) (lf 1007677) (lf 1007677)) (lf 17248821471) (lf 3359063)) (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (node (lf 963880284776317062) (lf 9076870070726705397868) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040943819) (lf 918841536568459288)) (node (node (lf 1286299) (lf 9298167931624653324364) (lf 1286299) (lf 1286299)) (lf 7449665551) (lf 17248886969) (lf 10939269164)) (node (node (lf 34637770711055) (lf 882780298318970888) (lf 34637770711055) (lf 34637770711055)) (lf 1745049) (lf 3375389) (lf 1135024766928781398))) (node (node (node (lf 10134610055) (lf 12080021550) (lf 10134610055) (lf 10134610055)) (node (lf 4362575925) (lf 140751447654432) (lf 4362575925) (lf 4362575925)) (lf 1990887) (lf 3514795)) (node (node (lf 117110136316053) (lf 1008918473160097836) (lf 117110136316053) (lf 117110136316053)) (lf 13490512069) (lf 1957999) (lf 107212853215260)) (node (node (lf 53330676293661) (lf 140747554906134) (lf 53330676293661) (lf 53330676293661)) (lf 15101206729) (lf 9445872513900345131196) (lf 918833285130903604)) (node (node (lf 64325255864341) (lf 8781713103371979554824) (lf 64325255864341) (lf 64325255864341)) (lf 1810635) (lf 3375405) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 954846689523925016) (lf 1597573) (lf 1597573)) (node (lf 93696104730989123407855638) (lf 7674584206371291693076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16980386013) (lf 3391803)) (node (node (lf 2885804043) (lf 109963377180726) (lf 2885804043) (lf 2885804043)) (node (lf 17114325175) (lf 1153035864822644772) (lf 17114325175) (lf 17114325175)) (lf 15906676901) (lf 3219847)) (node (node (lf 819738705199775878) (lf 1135024762163740718) (lf 819738705199775878) (lf 819738705199775878)) (lf 59928551710733) (lf 16980549875) (lf 12214362166)) (node (node (lf 1035927981061849222) (lf 891813885987192859) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295802005) (lf 17249050849) (lf 918844288233209928))) (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (node (lf 12416639157) (lf 8707601875600417259542) (lf 12416639157) (lf 12416639157)) (lf 17114603743) (lf 3391821)) (node (node (lf 1171471) (lf 117661166649416) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 8560226106682844512324) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 878287699444989976)) (node (node (lf 31338296188937) (lf 963882476215304256) (lf 31338296188937) (lf 31338296188937)) (lf 130305886822541) (lf 16577650871) (lf 15033720928)) (node (node (lf 1044936279761125512) (lf 1108015261108060268) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 135804116066455) (lf 3244301) (lf 1135019269370642508))) (node (node (node (lf 2617319431) (lf 9371954881531346681884) (lf 2617319431) (lf 2617319431)) (node (lf 1007679) (lf 140749836845088) (lf 1007679) (lf 1007679)) (lf 141302345474257) (lf 3359067)) (node (node (lf 46732801122323) (lf 138553498501216) (lf 46732801122323) (lf 46732801122323)) (lf 1646665) (lf 8389501005) (lf 1134996726496591896)) (node (node (lf 18143888187405) (lf 891787497707888648) (lf 18143888187405) (lf 18143888187405)) (lf 5436448841) (lf 1024123) (lf 116559171977260)) (node (node (lf 1466419) (lf 140746615422984) (lf 1466419) (lf 1466419)) (lf 1008923978503880856) (lf 3490077) (lf 1144052856904466556))) (node (node (node (lf 13355901063) (lf 13690830894) (lf 13355901063) (lf 13355901063)) (node (lf 4094074925) (lf 1108015258624950304) (lf 4094074925) (lf 4094074925)) (lf 1925315) (lf 3309929)) (node (node (lf 7822122132367603810436) (lf 1135024762163740716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 128107132035271) (lf 8523735087) (lf 918841536836894748)) (node (node (lf 319523) (lf 138001863180320) (lf 319523) (lf 319523)) (lf 16309199059) (lf 2089087) (lf 1008905279020490804)) (node (node (lf 134702322573477) (lf 9076861010750892507148) (lf 134702322573477) (lf 134702322573477)) (lf 1826971) (lf 3506477) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 7822338305145354944536) (lf 1204363) (lf 1204363)) (node (lf 7010591510958326464662) (lf 8707691946493453205524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832803997) (lf 3375425)) (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (node (lf 11806208975238779568160) (lf 9076861025044543668262) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1892455) (lf 3441021)) (node (node (lf 963870386017198214) (lf 918833285130879028) (lf 963870386017198214) (lf 963870386017198214)) (lf 59928820162573) (lf 16443416757) (lf 1597504)) (node (node (lf 1368201) (lf 936856480001851419) (lf 1368201) (lf 1368201)) (lf 9003002017000365523092) (lf 3219847) (lf 1135017068199903304))) (node (node (node (lf 10000343173) (lf 1008892084880769052) (lf 10000343173) (lf 10000343173)) (node (lf 12416639129) (lf 1153022669743390742) (lf 12416639129) (lf 12416639129)) (lf 53332689952801) (lf 3539277)) (node (node (lf 1171597) (lf 116561923440716) (lf 1171597) (lf 1171597)) (node (lf 8412670172896167502018) (lf 1153051260133146692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927) (lf 89620398571544)) (node (node (lf 101715094462613) (lf 1144030862041055296) (lf 101715094462613) (lf 101715094462613)) (lf 8707854109071898132620) (lf 2105591) (lf 16912449603)) (node (node (lf 33538124849165) (lf 140753327054956) (lf 33538124849165) (lf 33538124849165)) (lf 14430150809) (lf 3277077) (lf 1008922877850550356))) (node (node (node (lf 4764852231) (lf 524332) (lf 4764852231) (lf 4764852231)) (node (lf 1548467) (lf 1062957271447273504) (lf 1548467) (lf 1548467)) (lf 827459) (lf 3490139)) (node (node (lf 46732801187861) (lf 963869282075574316) (lf 46732801187861) (lf 46732801187861)) (lf 57729796874311) (lf 139104127639757) (lf 1144021517937393688)) (node (node (lf 85837127663780156267462668) (lf 1062934733606715404) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 663625) (lf 2056435) (lf 138549404860460)) (node (node (lf 12282388627) (lf 7305739390291907379208) (lf 12282388627) (lf 12282388627)) (lf 1007709) (lf 3178789) (lf 702645109048705048))) (node (node (node (lf 1188963496369373188) (lf 16912449582) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8389107757) (lf 140753998102560) (lf 8389107757) (lf 8389107757)) (lf 8929278100447367282850) (lf 3408241)) (node (node (lf 7822230220957885309060) (lf 1144052852273938476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 128107132035269) (lf 17047609574) (lf 963877533110681628)) (node (node (lf 1466531) (lf 114359611818016) (lf 1466531) (lf 1466531)) (lf 46734814781461) (lf 14093884496544365527102) (lf 109964249595968)) (node (node (lf 9002857885867424759972) (lf 7231799298206673846292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1810525) (lf 3457327) (lf 83567179038744))))) (node (node (node (node (node (lf 155653) (lf 954846689523777560) (lf 155653) (lf 155653)) (node (lf 1499191) (lf 747678904554356756) (lf 1499191) (lf 1499191)) (lf 6241820749) (lf 3522869)) (node (node (lf 10268778631) (lf 112162266251316) (lf 10268778631) (lf 10268778631)) (node (lf 1564735) (lf 8560172045895129923620) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 3162487)) (node (node (lf 10256632912558071889926) (lf 116553870213166) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 8560226109437932765320) (lf 7986913395) (lf 1335340)) (node (node (lf 1026919682161262724) (lf 17181138976) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12544200348022960848916) (lf 9445881521099734106302) (lf 116561319460928))) (node (node (node (lf 7158066364012550996100) (lf 100066027552796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515577) (lf 8560181044298291658772) (lf 1515577) (lf 1515577)) (lf 1826911) (lf 3547567)) (node (node (lf 10537246859) (lf 14227767360) (lf 10537246859) (lf 10537246859)) (node (lf 581699) (lf 8707755016679445807160) (lf 581699) (lf 581699)) (lf 7449927719) (lf 3383707)) (node (node (lf 31337759301653) (lf 9371954894725486215220) (lf 31337759301653) (lf 31337759301653)) (lf 100344827939109294114947084) (lf 13798732086116386390102) (lf 13691805772)) (node (node (lf 1908901) (lf 1062958374113345606) (lf 1908901) (lf 1908901)) (lf 12617996332616565440534) (lf 3178761) (lf 963882481382768716))) (node (node (node (lf 13221601413) (lf 7527091322972686172188) (lf 13221601413) (lf 13221601413)) (node (lf 499763) (lf 9076861016248450646038) (lf 499763) (lf 499763)) (lf 1585320401457250336) (lf 3424597)) (node (node (lf 1712269) (lf 117661971955796) (lf 1712269) (lf 1712269)) (node (lf 5839069255) (lf 9076861048134287851600) (lf 5839069255) (lf 5839069255)) (lf 1908967) (lf 900803493190197272)) (node (node (lf 1269787) (lf 8265060189303468556360) (lf 1269787) (lf 1269787)) (lf 7449747471) (lf 2007273) (lf 98966985670700)) (node (node (lf 11068532865973856059404) (lf 8781316786604770230280) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 15101239497) (lf 3408153) (lf 1008923977362178134))) (node (node (node (lf 10134560903) (lf 15033172012) (lf 10134560903) (lf 10134560903)) (node (lf 1400987) (lf 140750776483872) (lf 1400987) (lf 1400987)) (lf 1876163) (lf 3440993)) (node (node (lf 86321931657349) (lf 139646432968748) (lf 86321931657349) (lf 86321931657349)) (lf 57729259970569) (lf 138554371817676) (lf 810737553593761820)) (node (node (lf 8117414155484147122316) (lf 891797948303196180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 6510223433) (lf 14020088513050138345532) (lf 98960543318068)) (node (node (lf 64324987412517) (lf 7674737322161552801800) (lf 64324987412517) (lf 64324987412517)) (lf 680011) (lf 3260711) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 7379508360984463310872) (lf 1138821) (lf 1138821)) (node (lf 65424767508503) (lf 1044916484389994516) (lf 65424767508503) (lf 65424767508503)) (lf 6241755165) (lf 3211577)) (node (node (lf 13490135177) (lf 138550545711156) (lf 13490135177) (lf 13490135177)) (node (lf 4228309039) (lf 8781587017975575740452) (lf 4228309039) (lf 4228309039)) (lf 15638241477) (lf 3342711)) (node (node (lf 100615582834835) (lf 1144026463994478638) (lf 100615582834835) (lf 100615582834835)) (lf 1053954476615417994) (lf 2007157) (lf 12080930868)) (node (node (lf 10847144912192639614982) (lf 936838890701586468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 117112149942421) (lf 17249067261) (lf 138546787147840))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 35737953542169) (lf 1062931982679539734) (lf 35737953542169) (lf 35737953542169)) (lf 778327) (lf 3293511)) (node (node (lf 13758603405) (lf 17046683712) (lf 13758603405) (lf 13758603405)) (node (lf 1630403) (lf 9076861034940148318264) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 3506559)) (node (node (lf 18143619751945) (lf 9371954895824997842998) (lf 18143619751945) (lf 18143619751945)) (lf 121510062301381) (lf 17114783959) (lf 14362001475)) (node (node (lf 1908921) (lf 1071986464089030764) (lf 1908921) (lf 1908921)) (lf 16577650887) (lf 3293449) (lf 1008918479804039244))) (node (node (node (lf 1105927) (lf 7896125283639350624284) (lf 1105927) (lf 1105927)) (node (lf 516147) (lf 140748494503968) (lf 516147) (lf 516147)) (lf 141302345490641) (lf 3408215)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (node (lf 1035937878814244998) (lf 1153052362329145452) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040943787) (lf 954852741401444376)) (node (node (lf 1269907) (lf 9371954912317672259668) (lf 1269907) (lf 1269907)) (lf 12322920488879407054918) (lf 2105529) (lf 13086752812)) (node (node (lf 61026049777679) (lf 891787497707929608) (lf 61026049777679) (lf 61026049777679)) (lf 1843401) (lf 3391773) (lf 1144031966183538774))) (node (node (node (lf 11208351879) (lf 12214255662) (lf 11208351879) (lf 11208351879)) (node (lf 4362575917) (lf 1062977062656868384) (lf 4362575917) (lf 4362575917)) (lf 1892547) (lf 3539297)) (node (node (lf 99516339626117) (lf 1135019264605519916) (lf 99516339626117) (lf 99516339626117)) (lf 128106595147973) (lf 1040495) (lf 900809546141335580)) (node (node (lf 53330676293657) (lf 140747555692566) (lf 53330676293657) (lf 53330676293657)) (lf 123159329734856) (lf 9445872513900345000124) (lf 954862087988478004)) (node (node (lf 64324987297813) (lf 9076861008551869251592) (lf 64324987297813) (lf 64324987297813)) (lf 2056413) (lf 3391789) (lf 112160387203096)))) (node (node (node (node (lf 1204359) (lf 963853888912883736) (lf 1204359) (lf 1204359)) (node (lf 101717107859607) (lf 7231952420594004721684) (lf 101717107859607) (lf 101717107859607)) (lf 15101304989) (lf 3473723)) (node (node (lf 11476770955) (lf 112162400469046) (lf 11476770955) (lf 11476770955)) (node (lf 35738222010401) (lf 9076861023945032040484) (lf 35738222010401) (lf 35738222010401)) (lf 16443547845) (lf 3375485)) (node (node (lf 963853893275631750) (lf 1144037459110920238) (lf 963853893275631750) (lf 963853893275631750)) (lf 51132727140421) (lf 16980549861) (lf 13087719478)) (node (node (lf 1368229) (lf 1062950677531951160) (lf 1368229) (lf 1368229)) (lf 16443416725) (lf 141304291885280) (lf 954873077803057219))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (node (lf 101717107974297) (lf 8707610882799672016918) (lf 101717107974297) (lf 101717107974297)) (lf 17114587351) (lf 3440973)) (node (node (lf 1215997189164187654) (lf 123158724870216) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 46734412161093) (lf 8707800059272789360708) (lf 46734412161093) (lf 46734412161093)) (lf 16040911047) (lf 10939990040)) (node (node (lf 10330428900450345598996) (lf 1008918473160097856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8707854109071898132676) (lf 140204310192311) (lf 15033172035)) (node (node (lf 3154485291) (lf 1108015258960576620) (lf 3154485291) (lf 3154485291)) (lf 9076798001593970114710) (lf 3260685) (lf 963886874261880899))) (node (node (node (lf 4764803079) (lf 376876) (lf 4764803079) (lf 4764803079)) (node (lf 417835) (lf 891820483057057824) (lf 417835) (lf 417835)) (lf 17248821457) (lf 3391835)) (node (node (lf 29139004497941) (lf 139653010145376) (lf 29139004497941) (lf 29139004497941)) (lf 44535120453701) (lf 8389500973) (lf 1135014318682636312)) (node (node (lf 85835946946058649289785356) (lf 1062934733338279944) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 6510223437) (lf 1040507) (lf 117658683621420)) (node (node (lf 3691421747) (lf 7674584199774221926408) (lf 3691421747) (lf 3691421747)) (lf 778333) (lf 3522845) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 14227767342) (lf 13356032135) (lf 13356032135)) (node (lf 4094074909) (lf 140753326932000) (lf 4094074909) (lf 4094074909)) (lf 1925283) (lf 3342697)) (node (node (lf 7822230220957885309074) (lf 1144031961552699436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 15638012103) (lf 139654017663206) (lf 954852741669879836)) (node (node (lf 1351843) (lf 108856349032475) (lf 1351843) (lf 1351843)) (lf 14430134419) (lf 14093884496544902529118) (lf 1135006073083625524)) (node (node (lf 134702859460773) (lf 7674584203072756809742) (lf 134702859460773) (lf 134702859460773)) (lf 1728667) (lf 3522861) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 9298077831044803428376) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925158) (lf 7305793440084505690132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980353229) (lf 3408193)) (node (node (lf 24740957888523) (lf 138550679928886) (lf 24740957888523) (lf 24740957888523)) (node (lf 1441187619047702560) (lf 7305793459875714990136) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7449944167) (lf 3473789)) (node (node (lf 963870385950048390) (lf 954862082686713908) (lf 963870385950048390) (lf 963870385950048390)) (lf 59928551661581) (lf 139104664330421) (lf 13422362691)) (node (node (lf 1908903) (lf 1062957274601717828) (lf 1908903) (lf 1908903)) (lf 1761367) (lf 3449251) (lf 1135017070347386952))) (node (node (node (lf 11074084997) (lf 1134992876326191132) (lf 11074084997) (lf 11074084997)) (node (lf 1515701) (lf 8707745990788493377558) (lf 1515701) (lf 1515701)) (lf 1585320401457348688) (lf 3359055)) (node (node (lf 14026924173) (lf 117661435084876) (lf 14026924173) (lf 14026924173)) (node (lf 7822338331541218279556) (lf 8560226107782356140102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15503777959) (lf 107212584615960)) (node (node (lf 10268893333) (lf 1144031961552699456) (lf 10268893333) (lf 10268893333)) (lf 8707854107422429315212) (lf 2023657) (lf 16913031292)) (node (node (lf 59926403915789) (lf 7231790284410349322248) (lf 59926403915789) (lf 59926403915789)) (lf 1843415) (lf 3162391) (lf 1135023665269669972))) (node (node (node (lf 2617434119) (lf 13422362668) (lf 2617434119) (lf 2617434119)) (node (lf 1548459) (lf 140750642249760) (lf 1548459) (lf 1548459)) (lf 843843) (lf 3539291)) (node (node (lf 83418980840614172431630340) (lf 1135006070465789996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 44535120453641) (lf 139104127590605) (lf 10940022812)) (node (node (lf 846763051944411276) (lf 1062934733740933134) (lf 846763051944411276) (lf 846763051944411276)) (lf 794705) (lf 2056427) (lf 138551552344108)) (node (node (lf 1482805) (lf 7674674271766769500168) (lf 1482805) (lf 1482805)) (lf 761883) (lf 3195173) (lf 7379400274593406222360))) (node (node (node (lf 1188989884648439812) (lf 17046683694) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8389107741) (lf 7674593222366639472676) (lf 8389107741) (lf 8389107741)) (lf 1876069) (lf 3457393)) (node (node (lf 1237015) (lf 963869282075574318) (lf 1237015) (lf 1237015)) (lf 15638012101) (lf 7449944145) (lf 1008895937198424092)) (node (node (lf 1351717) (lf 138002668584992) (lf 1351717) (lf 1351717)) (lf 64327135158293) (lf 115457101795695841518534718) (lf 112155286855744)) (node (node (lf 9002857885867424759956) (lf 7305586274501646270484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510321749) (lf 3506479) (lf 1008889885857513496))))) (node (node (node (node (node (lf 548871) (lf 1008889885857529880) (lf 548871) (lf 548871)) (node (lf 31339772796967) (lf 882786895388737556) (lf 31339772796967) (lf 31339772796967)) (lf 8389369941) (lf 3424567)) (node (node (lf 1122439) (lf 116560312827956) (lf 1122439) (lf 1122439)) (node (lf 4362592311) (lf 7674737337554715590692) (lf 4362592311) (lf 4362592311)) (lf 7852564517) (lf 3252619)) (node (node (lf 10256777027746147745798) (lf 123151745286190) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 630859) (lf 7852679219) (lf 548908)) (node (node (lf 1368103) (lf 17181925408) (lf 1368103) (lf 1368103)) (lf 12544308438262509879316) (lf 9445881521099733975230) (lf 117658683621440))) (node (node (node (lf 1089541) (lf 10469507100) (lf 1089541) (lf 1089541)) (node (lf 35737953558581) (lf 8560226080294565445652) (lf 35737953558581) (lf 35737953558581)) (lf 6510338135) (lf 3195205)) (node (node (lf 13758472331) (lf 14362001472) (lf 13758472331) (lf 13758472331)) (node (lf 614467) (lf 1153030368606601272) (lf 614467) (lf 614467)) (lf 7986798663) (lf 3408255)) (node (node (lf 18143619768329) (lf 918834384642506806) (lf 18143619768329) (lf 18143619768329)) (lf 100344827939107644646129676) (lf 13798732086116386390070) (lf 14228414548)) (node (node (lf 15637880997) (lf 140750776483867) (lf 15637880997) (lf 15637880997)) (lf 12618104422856248672278) (lf 3211529) (lf 963882476215304259))) (node (node (node (lf 11074183301) (lf 918820090991345692) (lf 11074183301) (lf 11074183301)) (node (lf 499755) (lf 1153051257046138902) (lf 499755) (lf 499755)) (lf 1585320401323032608) (lf 3473749)) (node (node (lf 1712265) (lf 123159530176596) (lf 1712265) (lf 1712265)) (node (lf 98531217821732469624815622) (lf 1153052360450097232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908937) (lf 918823944382414872)) (node (node (lf 237595) (lf 9298167929425630068808) (lf 237595) (lf 237595)) (lf 5033746447) (lf 2007225) (lf 98960543219756)) (node (node (lf 11068532865973856010252) (lf 7674521149379438624776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1843413) (lf 3424537) (lf 1135024764781297750))) (node (node (node (lf 11208302727) (lf 16912449580) (lf 11208302727) (lf 11208302727)) (node (lf 9224227824150015983770) (lf 1044949469739221024) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1876131) (lf 3473761)) (node (node (lf 99516339658901) (lf 1008916274136809516) (lf 99516339658901) (lf 99516339658901)) (lf 57729796874249) (lf 1135037413930598604) (lf 89620667170844)) (node (node (lf 35736342732825) (lf 1062934734143586324) (lf 35736342732825) (lf 35736342732825)) (lf 14027432137) (lf 114852565098911132447113276) (lf 900818892459933748)) (node (node (lf 31339638464533) (lf 8560226073697495678984) (lf 31339638464533) (lf 31339638464533)) (lf 104576584825608356753915930) (lf 3309863) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 7379517368183718068248) (lf 1204357) (lf 1204357)) (node (lf 65424633258023) (lf 1062930883167911956) (lf 65424633258023) (lf 65424633258023)) (lf 8389369885) (lf 3277113)) (node (node (lf 1646729) (lf 139650057355316) (lf 1646729) (lf 1646729)) (node (lf 8523341879) (lf 9002947946860493013028) (lf 8523341879) (lf 8523341879)) (lf 16443613413) (lf 3449251)) (node (node (lf 100615582834823) (lf 1008922871206674478) (lf 100615582834823) (lf 100615582834823)) (lf 1679437) (lf 68727329169461) (lf 12080144436)) (node (node (lf 12282290311) (lf 1062939682415673380) (lf 12282290311) (lf 12282290311)) (lf 14832804037) (lf 141304359002337) (lf 138551552344128))) (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (node (lf 1405154423445291032) (lf 140747554947094) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 8523604055) (lf 3342663)) (node (node (lf 112710479093893) (lf 112163608428616) (lf 112710479093893) (lf 112710479093893)) (node (lf 1663171) (lf 7674737355146901635140) (lf 1663171) (lf 1663171)) (lf 16577798375) (lf 3539327)) (node (node (lf 31338296188949) (lf 1008916274136809536) (lf 31338296188949) (lf 31338296188949)) (lf 114912724033677) (lf 17114783927) (lf 14362894422)) (node (node (lf 1908873) (lf 1099008061853302892) (lf 1908873) (lf 1908873)) (lf 14430036119) (lf 3326217) (lf 1135019267223158860))) (node (node (node (lf 1006706695) (lf 9298077833243826683932) (lf 1006706695) (lf 1006706695)) (node (lf 516139) (lf 140748628738080) (lf 516139) (lf 516139)) (lf 15101305041) (lf 3424599)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (node (lf 8486466154191170060422) (lf 9076897092324469669996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224444023324234301610) (lf 963859940656201752)) (node (node (lf 1269899) (lf 129752774959212) (lf 1269899) (lf 1269899)) (lf 12322920488879407022094) (lf 1908921) (lf 112161125400620)) (node (node (lf 11142328850567594852390) (lf 1044909887320227848) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1843353) (lf 3440925) (lf 1135030262339436640))) (node (node (node (lf 13355835527) (lf 524334) (lf 13355835527) (lf 13355835527)) (node (lf 4362575901) (lf 140753058463776) (lf 4362575901) (lf 4362575901)) (lf 1892515) (lf 3178857)) (node (node (lf 117110136348821) (lf 1008922871206674476) (lf 117110136348821) (lf 117110136348821)) (lf 110514274869385) (lf 8523735087) (lf 900827138327379996)) (node (node (lf 1297089471455658008) (lf 107756703186971) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 5839167571) (lf 9445872513899808129212) (lf 963877534721294388)) (node (node (lf 93089501971846011145191444) (lf 9003083039456151584776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1810587) (lf 3440941) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 1134990677303099416) (lf 1335431) (lf 1335431)) (node (lf 135802102669463) (lf 7305739396888977145876) (lf 135802102669463) (lf 135802102669463)) (lf 14832804045) (lf 3522875)) (node (node (lf 13624254603) (lf 116560447045686) (lf 13624254603) (lf 13624254603)) (node (lf 11806208975238779568160) (lf 7305793449980110340134) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16443547813) (lf 3391869)) (node (node (lf 963870386017198226) (lf 7527091336166825705524) (lf 963870386017198226) (lf 963870386017198226)) (lf 59928820162629) (lf 16980549845) (lf 1335360)) (node (node (lf 15637733541) (lf 140749837393976) (lf 15637733541) (lf 15637733541)) (lf 121510330671253) (lf 3162371) (lf 954873085252239432))) (node (node (node (lf 4630683653) (lf 918820090991181852) (lf 4630683653) (lf 4630683653)) (node (lf 12416639157) (lf 7674674279463350894614) (lf 12416639157) (lf 12416639157)) (lf 139653010940118) (lf 3457357)) (node (node (lf 9597698182) (lf 138551887888456) (lf 9597698182) (lf 9597698182)) (node (lf 97926681079912863791333380) (lf 9003074065242245660740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 10201096216)) (node (node (lf 10330428900450345582600) (lf 963886874261880896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8117504253868195217548) (lf 16577896681) (lf 15033983072)) (node (node (lf 128654337392778) (lf 1130538762238869612) (lf 128654337392778) (lf 128654337392778)) (lf 14430150857) (lf 3162383) (lf 963886881576763476))) (node (node (node (lf 1543626759) (lf 12080021548) (lf 1543626759) (lf 1543626759)) (node (lf 94905178124558540946620442) (lf 936856480001851424) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1153045214564942032) (lf 3440987)) (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (lf 57729259987013) (lf 7315497005) (lf 1144003925751349272)) (node (node (lf 85837127663781805736280084) (lf 738675560435449868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 663629) (lf 2072827) (lf 123156241842220)) (node (node (lf 3557187603) (lf 8781388844198808289288) (lf 3557187603) (lf 3557187603)) (lf 761939) (lf 3244321) (lf 702645107840745496))) (node (node (node (lf 7305658333200028598407) (lf 14362001454) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8389107765) (lf 140753461166112) (lf 8389107765) (lf 8389107765)) (lf 1990851) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 1135030259721961516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 13490512009) (lf 16040935654) (lf 954870333855924252)) (node (node (lf 1368227) (lf 108862053597216) (lf 1368227) (lf 1368227)) (lf 8929188018558074372242) (lf 14093884496544902529086) (lf 1135007172595253302)) (node (node (lf 134702322458773) (lf 9076861011850404134926) (lf 134702322458773) (lf 134702322458773)) (lf 1663131) (lf 3359023) (lf 139648178307096)))) (node (node (node (node (lf 1597579) (lf 10469343260) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651925142) (lf 7674728321559367811092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832738461) (lf 3473729)) (node (node (lf 24740957888517) (lf 139650191573046) (lf 24740957888517) (lf 24740957888517)) (node (lf 1441187619047669792) (lf 8560172056890246201400) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 7986815079) (lf 3506557)) (node (node (lf 1253401) (lf 1008905279020466228) (lf 1253401) (lf 1253401)) (lf 100344827939109294114947140) (lf 9298262528114529304756) (lf 13423370312)) (node (node (lf 15637733513) (lf 1130533261996294212) (lf 15637733513) (lf 15637733513)) (lf 65426781003847) (lf 3482023) (lf 954875282128011340))) (node (node (node (lf 13221568645) (lf 954848888547033116) (lf 13221568645) (lf 13221568645)) (node (lf 12416622745) (lf 8707754997987748134934) (lf 12416622745) (lf 12416622745)) (lf 12986944728738600452128) (lf 3457359)) (node (node (lf 1171593) (lf 123158993305676) (lf 1171593) (lf 1171593)) (node (lf 8412634141899923931268) (lf 8707800060372300988486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870068535266164902) (lf 810737553325326360)) (node (node (lf 10268893321) (lf 1135030259721961536) (lf 10268893321) (lf 10268893321)) (lf 8707854109071898083468) (lf 16577798329) (lf 17046986878)) (node (node (lf 11068316684945203691532) (lf 7305577260705321746440) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1761481) (lf 3277079) (lf 1135023667417153620))) (node (node (node (lf 4764917767) (lf 13690830892) (lf 4764917767) (lf 4764917767)) (node (lf 2056381) (lf 936857579513495584) (lf 2056381) (lf 2056381)) (lf 942147) (lf 3318163)) (node (node (lf 83418980840616371656237060) (lf 1008906378532012076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 57729259986953) (lf 1135037413930598604) (lf 10469531676)) (node (node (lf 990878240020267148) (lf 81366008160276) (lf 990878240020267148) (lf 990878240020267148)) (lf 53331750395977) (lf 2072701) (lf 13086752814)) (node (node (lf 31339638579237) (lf 8560117987306438590472) (lf 31339638579237) (lf 31339638579237)) (lf 778323) (lf 3227941) (lf 7526974227183351070744))) (node (node (node (lf 9740205143286557491204) (lf 100067638165556) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685058205) (lf 7674674287159932289060) (lf 12685058205) (lf 12685058205)) (lf 7852597349) (lf 3482023)) (node (node (lf 47830433718291) (lf 1008905279020367918) (lf 47830433718291) (lf 47830433718291)) (lf 13490495625) (lf 202317522370664) (lf 1134996726765027356)) (node (node (lf 29140078338053) (lf 138004279394336) (lf 29140078338053) (lf 29140078338053)) (lf 51132995510293) (lf 141304358887647) (lf 112163272884288)) (node (node (lf 9002839869819446395028) (lf 7674521155976508391444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510321741) (lf 3391797) (lf 1134990677302935576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1143997876691910680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772698647) (lf 891794094777696276) (lf 31339772698647) (lf 31339772698647)) (lf 6241820701) (lf 3506487)) (node (node (lf 1122437) (lf 117659824472116) (lf 1122437) (lf 1122437)) (node (lf 4362592303) (lf 8560181053094384680996) (lf 4362592303) (lf 4362592303)) (lf 6778560549) (lf 3277175)) (node (node (lf 84023517546404981246148614) (lf 1008916274136809518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 15772262603) (lf 16577896691) (lf 1597484)) (node (node (lf 56628540203047) (lf 936838887815544859) (lf 56628540203047) (lf 56628540203047)) (lf 102762974726246480931749908) (lf 9445881521099197104318) (lf 117660831105088))) (node (node (node (lf 872488965) (lf 109961632350236) (lf 872488965) (lf 872488965)) (node (lf 31339772813337) (lf 8781587009179482718228) (lf 31339772813337) (lf 31339772813337)) (lf 794719) (lf 3342661)) (node (node (lf 10537246853) (lf 15033172032) (lf 10537246853) (lf 10537246853)) (node (lf 680003) (lf 8707800052675719594040) (lf 680003) (lf 680003)) (lf 7986798631) (lf 3441023)) (node (node (lf 31338296188951) (lf 1008906378532094006) (lf 31338296188951) (lf 31338296188951)) (lf 100344827939109294114897932) (lf 13798700558169410289718) (lf 14227767363)) (node (node (lf 15637717129) (lf 1062963871671484496) (lf 15637717129) (lf 15637717129)) (lf 14430134471) (lf 3227913) (lf 1008918477656555596))) (node (node (node (lf 13221666949) (lf 954848888547180572) (lf 13221666949) (lf 13221666949)) (node (lf 499739) (lf 936838887815544864) (lf 499739) (lf 499739)) (lf 15101321425) (lf 3539285)) (node (node (lf 114358739894408) (lf 138552693194836) (lf 114358739894408) (lf 114358739894408)) (node (lf 1035945575462789314) (lf 9076861061328427384936) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040960235) (lf 918817891968114712)) (node (node (lf 221195) (lf 9298113888429124780108) (lf 221195) (lf 221195)) (lf 6375923727) (lf 2105577) (lf 100060054863916)) (node (node (lf 25841409253391) (lf 8707538817509052563464) (lf 25841409253391) (lf 25841409253391)) (lf 1745097) (lf 3490073) (lf 1135024762163740739))) (node (node (node (lf 13355786375) (lf 17046683692) (lf 13355786375) (lf 13355786375)) (node (lf 1548349) (lf 1062963868517138464) (lf 1548349) (lf 1548349)) (lf 1925351) (lf 3490145)) (node (node (lf 117108525703317) (lf 963882476215304236) (lf 117108525703317) (lf 117108525703317)) (lf 114912455614661) (lf 138554371768524) (lf 85766403784732)) (node (node (lf 53328528777241) (lf 1062934734277804054) (lf 53328528777241) (lf 53328528777241)) (lf 15101206733) (lf 9445872513900345131228) (lf 918833290969448500)) (node (node (lf 64325255864357) (lf 8707800026287440527368) (lf 64325255864357) (lf 64325255864357)) (lf 1827037) (lf 3326247) (lf 10201071640)))) (node (node (node (node (lf 1335429) (lf 918817891968090136) (lf 1335429) (lf 1335429)) (node (lf 65424633159703) (lf 1098959680723746836) (lf 65424633159703) (lf 65424633159703)) (lf 15101305037) (lf 3359035)) (node (node (lf 1006739467) (lf 12214337590) (lf 1006739467) (lf 1006739467)) (node (lf 8523341871) (lf 9076734923155465437220) (lf 8523341871) (lf 8523341871)) (lf 15906676933) (lf 3187075)) (node (node (lf 118209782161559) (lf 1008923970718318638) (lf 118209782161559) (lf 118209782161559)) (lf 44535388921925) (lf 13724904574675183108148) (lf 13087703092)) (node (node (lf 15503646887) (lf 1062940781927301158) (lf 15503646887) (lf 15503646887)) (lf 16443416773) (lf 17249067233) (lf 139651063988288))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 1405158271937314840) (lf 7674584207470803320854) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1040479) (lf 3375437)) (node (node (lf 918820095354028164) (lf 116561655005256) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1728707) (lf 9076689904751377694788) (lf 1728707) (lf 1728707)) (lf 15638257863) (lf 734172511369134104)) (node (node (lf 31337759285257) (lf 954875276826345536) (lf 31337759285257) (lf 31337759285257)) (lf 130306155323533) (lf 16577781943) (lf 15033172003)) (node (node (lf 15637880969) (lf 1108015258624950299) (lf 15637880969) (lf 15637880969)) (lf 16577650839) (lf 3195149) (lf 1135019264605519939))) (node (node (node (lf 1543577607) (lf 9298122869240100470812) (lf 1543577607) (lf 1543577607)) (node (lf 516123) (lf 1062950674377408544) (lf 516123) (lf 516123)) (lf 17248821469) (lf 3490135)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (node (lf 1035945575395639430) (lf 1153056760375722092) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613) (lf 1008913529116033048)) (node (node (lf 1286173) (lf 882780298318929928) (lf 1286173) (lf 1286173)) (lf 1712209) (lf 1153056760913526968) (lf 112163272884268)) (node (node (lf 11142328850567594852366) (lf 1062924286098145288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1646745) (lf 3473693) (lf 1135030259721961539))) (node (node (node (lf 11208417415) (lf 13422362670) (lf 11208417415) (lf 11208417415)) (node (lf 8389140541) (lf 1099008059235991584) (lf 8389140541) (lf 8389140541)) (lf 1990891) (lf 3211625)) (node (node (lf 6641530511650192507012) (lf 1008923970718318636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 14027399367) (lf 909359) (lf 918820090991370268)) (node (node (lf 303139) (lf 107762541953056) (lf 303139) (lf 303139)) (lf 14430150867) (lf 9335178535360133824700) (lf 1008905283517022260)) (node (node (lf 93091568025198314593337364) (lf 7674584201973245181964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1827019) (lf 3457325) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 1143997876692058136) (lf 1597575) (lf 1597575)) (node (lf 135801968320663) (lf 7674674278363839266836) (lf 135801968320663) (lf 135801968320663)) (lf 16980353237) (lf 3350935)) (node (node (lf 7453250302387237781643) (lf 117659958689846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1441187619047702584) (lf 8707800042780114944038) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15369543845) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 8264961099116549947444) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 44535388872717) (lf 16980549813) (lf 548928)) (node (node (lf 1515687) (lf 891820483057057819) (lf 1515687) (lf 1515687)) (lf 134704470204565) (lf 3195139) (lf 963880282359513160))) (node (node (node (lf 4630814725) (lf 963856087935975452) (lf 4630814725) (lf 4630814725)) (node (lf 1515703) (lf 8707691947592964833302) (lf 1515703) (lf 1515703)) (lf 1843297) (lf 3490125)) (node (node (lf 9597722761) (lf 139651399532616) (lf 9597722761) (lf 9597722761)) (node (lf 97926681115941660810297348) (lf 9076861041537218084932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959) (lf 13087473688)) (node (node (lf 84122774184073) (lf 1135023662652096576) (lf 84122774184073) (lf 84122774184073)) (lf 8707800064226900869260) (lf 2023669) (lf 16912769148)) (node (node (lf 24741897609229) (lf 140753326931995) (lf 24741897609229) (lf 24741897609229)) (lf 1761493) (lf 3195157) (lf 1008922871206674499))) (node (node (node (lf 2617368583) (lf 12214255660) (lf 2617368583) (lf 2617368583)) (node (lf 1564861) (lf 1044942872669356064) (lf 1564861) (lf 1564861)) (lf 942181) (lf 3473755)) (node (node (lf 46732801155093) (lf 138546786975788) (lf 46732801155093) (lf 46732801155093)) (lf 40136939708425) (lf 68726792233005) (lf 1143997876692082712)) (node (node (lf 85837127663781805736280076) (lf 882790748511567884) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6510223433) (lf 2089211) (lf 123158389325868)) (node (node (lf 12282405043) (lf 7231952413996934955016) (lf 12282405043) (lf 12282405043)) (lf 761931) (lf 3277089) (lf 6641530511643681980440))) (node (node (node (lf 1122313) (lf 15033172014) (lf 1122313) (lf 1122313)) (node (lf 4094009373) (lf 140753863868448) (lf 4094009373) (lf 4094009373)) (lf 1990819) (lf 3375473)) (node (node (lf 7822230220957683957892) (lf 1144037459110920236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 14027399365) (lf 17047609578) (lf 963856087936163868)) (node (node (lf 1400995) (lf 138001997414432) (lf 1400995) (lf 1400995)) (lf 1744981) (lf 14093884496544902398014) (lf 1144014371850010678)) (node (node (lf 6936804533563976614036) (lf 6789077440436839301140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9224371956932425629850) (lf 3408175) (lf 83565971079192)))) (node (node (node (node (lf 1335443) (lf 10469359644) (lf 1335443) (lf 1335443)) (node (lf 9076626847213796245654) (lf 8560172037099036901396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353181) (lf 3506497)) (node (node (lf 42334217805837) (lf 13422362688) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441187618913452064) (lf 8707746009480191049784) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 7047274567) (lf 3539325)) (node (node (lf 18143619768341) (lf 8265060178308352278580) (lf 18143619768341) (lf 18143619768341)) (lf 100344237589254090412032012) (lf 2023543) (lf 13691543628)) (node (node (lf 1515685) (lf 936857579513495579) (lf 1515685) (lf 1515685)) (lf 65426780905495) (lf 3514795) (lf 954875276826345539))) (node (node (node (lf 10000375941) (lf 1008892084880785436) (lf 10000375941) (lf 10000375941)) (node (lf 1515673) (lf 8707800033984021921814) (lf 1515673) (lf 1515673)) (lf 1585320401457348640) (lf 3375445)) (node (node (lf 1712271) (lf 138552156323916) (lf 1712271) (lf 1712271)) (node (lf 8412670170696942895236) (lf 9076861042636729712710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841) (lf 107212584779800)) (node (node (lf 12416393367) (lf 1144037459110920256) (lf 12416393367) (lf 12416393367)) (lf 7449747527) (lf 2023609) (lf 17046683715)) (node (node (lf 11068532865973856059428) (lf 7674512142180183867400) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14430052505) (lf 3293463) (lf 1144030862041055299))) (node (node (node (lf 4765048839) (lf 14227767340) (lf 4765048839) (lf 4765048839)) (node (lf 1564851) (lf 1044943972181000224) (lf 1564851) (lf 1564851)) (lf 1892581) (lf 3375457)) (node (node (lf 86321931657363) (lf 123151745286188) (lf 86321931657363) (lf 86321931657363)) (lf 57729796874309) (lf 138554371817700) (lf 13087506460)) (node (node (lf 990895282651873428) (lf 85222083526676) (lf 990895282651873428) (lf 990895282651873428)) (lf 5436448841) (lf 14020088513050675347516) (lf 139651063988270)) (node (node (lf 31339638579221) (lf 8707691939896383438856) (lf 31339638579221) (lf 31339638579221)) (lf 778315) (lf 3260709) (lf 10200907800))) (node (node (node (lf 1188989885655097350) (lf 12080119860) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 16980091061) (lf 7305793448880598712356) (lf 16980091061) (lf 16980091061)) (lf 7047258181) (lf 3178869)) (node (node (lf 47830433718279) (lf 1008906378532012078) (lf 47830433718279) (lf 47830433718279)) (lf 15638077641) (lf 1657385143260479568) (lf 1135014318951071772)) (node (node (lf 10773348923200854310916) (lf 129752774836256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 64327135043605) (lf 141304358887615) (lf 116559171977280)) (node (node (lf 9002857884217955877012) (lf 8707538824106122330132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8389402717) (lf 3424565) (lf 819738698689396760))))))
set_option maxRecDepth 524288 in
private def p18782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12845d642cf859e06465428b9903212f162a28a8c975304e45d44ba593a62e9410bc00113a5064653e89d30322185c2d68ba5000106465448673178a2f22037c06f02ea085c0c84bd38a6e2a3222bc6730d16115a5e8c5ad0b822e3a167c4b705560b3a5e7ca8f0a722a425e6c07105912f2e5448073174229ec5a78a8c859f01cc167464d8c9a1a3432a4bc9951a15045484bc78cc210ea5e2c47d16f92dce508802916e601f25e1c49d17112f061688b18973b01c45ce4af595ea28ba1d8c2ab00e20ec41664bbb80a2129c5dd42cb855601cc16545b58d1e16d25dfc01901692e9e2458ba6875f017c1d74ba787222e9a307c6a30c1e0952241c48316be2a02316c2a30b5a16ac30b865d0c5a17941628101175511be23784f4977b081c5d54bbb8102140c29386830bcd2ee62988104976f284453e8a8d03fa07a44054bb585520afa5d9ca11025a291a1d7cbab0102080c1d78a8e976310640ae4baf88c213d22ddc68f0b752eb6103818a966b0aa40218b3489070e441c98483150102060b88080973b12bc15582f3170d18ae235846d00451296151820f094a2eac5ce862a966b0cc415e43af875e045a256c2ab095a0bcc59a448389062a32341c6170d1519fe293867f0d1e1a0a5d4ca1116e704ac5234081894e2dca03fc4c709c1000603f800101012cbe26384f4827304e45974ba785522e9a5b3cb670c492a265d48a88974f011c5d34bab82e212a40c54ba98a8e2a425d3c2fb057d2db60b88129040e2db403f4ba58262291a5d1c67109812d3e10381e9169e2e025d0c009002e124c5cfc38f057d08060b88127040e040c100818a973b19742f24b9b94fa2e662a58a90972f01cc56f4b9594fa2e4e0938a469723124c1c78b5e95c70aa45714b8f809e041c001807c971b04945234b8b841e2e025c4c2d105d2130423f8a80894b12941cf82c4844319742d5421f896e019c1664105843e097c110405580aa04125a8c16f16a12e060b88b80970f0eb41664b85801a00240884b838012044a5c0c4a100b6062a46dc2ab058d08062f186750b7907f6100825903f9160e1d582c687d709bc134826b11b504661f583e70522161208ac11900260452273c52d0b05138e273846109c5097612e82570b1a161a5bfc69b0bdf19f42f745f38c4617ca5bec49f09812dee0d981ce96f3125c0c1438b87160fda34ac1cf0d2a1a5c2fb4add819a044a2f5c1cf0aa62b7225cc4b90bd52dde06680f496eb03b40fd44b98d2e1a920c8c4b903211a9e356861584aa188c30a460584221a9c346860482c305240b0437186e214225b9c20903152dc615482bd00160c2a340c5df0cea1a025b7c175096a11e25b6c18b16d713e42d1457d8afa13da5b4c07b0bb7176c5b3c6910b492d9627c866c96c70e045b0c6990c871a343214adb8aa22b6a5afc2a905fa00f415f4b5d850e0a5a5adc26f0abd2d6615082b496af1a3c314417f82de05fa2afc5510abd2d562a882750abd2d4e150847f05be0ad25a8c1e5090200cc0c04b4f845a17843478608969b03340784b4b860a0ff418f43d787ae10fa5a4c557086614cc2c24b31850e2cc25a3c27909ae158a5a2c44107af0a6c193c6670cd2187a190c32107ae0c9a5a1c3fb08752d062aa84170a2a15ba2b6c40909a22b6a283c41b0ad903e62aa856b0ada141c246847881e703cc00680f88b33011c15d4597800e16642cb4b3f89920c2a59ec4410af22cee56b865e8b8b1a342e24b3989160ae259bc48102fd2c761558b1c965712ec59545838522160a59ac3ab0599115e293845709812cce0eb821a966309bc14d41f3892601240f981828c172c8c3054b2f819a045a596c26b15a916262ab85888c1b19d43064b2185562c82595c2ef16312ca615481730092008a2dbc6910b6d2c9e591866e964b125c02482bc96471a442ed4b21875a0bbc16442f185e22c7e2578b18963b0eb417782cc812f053404b4b1b85560b2258cc2ab05952b7e1558b188c7b2b7c31e4b1989760b2a58bc17503212c5606681108c7718ec351865e82bf10640af4b1385560b3a584cb0908812c4615584bb059d16c634285b08c071a8c31d45b98cea16e22d0c5a10c052c3e2aa856c961b1a4431246498d461922585c6970bd52c2656c86608c9f19a4327459b8b361932303c64f0cd2181a583c149083e2c1a2c1c5570b052c1e14081608d431a842804b058b3e1a72350c6a10d4619da33dcaf109a61a6c280859d8b3a19ea578c27715e12c0e56b86928ae7154c21784eb0ae52b562a984eb15a92b962a88ae496032bb414c4aff8c36172e34b85ca95fb2bb414b45fd8d2e17f257dc2ad055e0fda57cc36d07092bde1b683a495eb01c41654af389a6070a578c40d09a6158a577c145081a0552576cad90c352bae41387e911022ba613e80e505392b9e0b0815d04fa03d2572c40d0ac12b8e24982be8bb3176427cc68f0bc113de27b846709f12b8635682970c4316843104add95ba15e256fc67d0d512b7635485f98cfa17e22fac6a30be92b6e28085630cf22b6634b869495af1a8c3504ad5851210bc2bc8ad38536174635086a30c31167e2cf85d095a30d6c14fc4270881057e0a480e702bd0a760a4815e84830a7c120829c888b0514200826d02d20552183c3070665110e22283d30885133611482850539098e266826307ed) (ReplayFast.packedGroup 6 0x2bc22b0c5510ac1158e2a885628af3154c2bc45958c46174a25fc669097d161e33486668b0b19a431b45838cd2171a2c0c6170b5915be32e85be8ad719f431a45698d1a17fa25bc697096d129634b84a48acf1a5c31845038d46140a2acc6750bad14e634285d48a4f1a442d740078d1e001a1f2c65b07c9142632a83e48a0f195c1f245038ca20f9225fc65907c912de32983e484ab184c12a44a58c220952003c595000d120e0a48bb088af12cc46d43b180be2eaa1d7c17316f10dc62ac837084bb10c412e43ab855a2cfa1cfc5550a0d0e56154859883e705cc0f9438b80e22c821bec2a916710dd60388b1c836b1564284417782ee06d2185c5570b010b362ab85848593155c2c342c7855a0c2a0adc14902b505760a4815c82c705240b1418382e6060a15dc2a905750b0615482c0857f15542b542bd8aaa15a215cc5550acd0ade15582cc843f0abc1ba42138aaa15ba100c27b15c904e615482bc80bb0aa415c405b85222d2202cc2a9164900d619682bc8007000c542803500b2084c4f9400380ba0aac001805b00c60eb4164405d85ea000a02dc2010006016c0328a2f00ba04e454242018006016c0328035027312ec083c2f51631016e5cc8a2f14f629f4544805b020e0b4401a8003027204145ca8201028228445a78bc8840329ec53e8003040202f44f942018006016c01a8067040204f45454201840e072c3ff4107820e28ba09ec4b31631041e001803502722a3c0838a89027a12741638b8a827b000c01a82f500ce2b7c53d413985ea0aac1d5821e807b123c59a4035973200d45428a8914fa04e416882d515022ecc001803d055229f408e8391057e0aec232848f056e04f209cc20114fa00d45428139176508061008a7a827b2e4c517410780062a2423e847f151a2e4454040c98c2e179a01ac035150a2e6c544849f027a0b4416a8a8105520e442cc800317222a345af8465091e080453d8141056e28bc01c8207175a17843478609045a076c54880f50a7203240838a8e856f00e403182b5819a2d3401180ab083a0c2419c413d840229ec5cd81398272000c0a08a89093e1304336868f0bc22eb45178063019a0eba09cc003151211ec23f8482806b2e6401a406f88522cf201aca7d14222a24542849f000600d416a8a8117222a34037813d145e032c5e781078a06082c1cf81070a4e1a0c2e0406f942229f40018a89150a0b545408b91151a07a40fe803d05520b444c480c113de291c0a887d71762057420e82ba806b29f45088a89150a127c001898b130e01bc517813d02722a0423f820114f60e2c5be8035054619bc33686910d1e189431482b5056e0b141be837908560c141f2864d07490e2e04082c796ca1302109c0bd000508060cc80028273000c5c882fd176d01be5088a7d150a000c037819914f501be54484a5169e2f4c547400393a62a2403782d105c60b745408a850552000c0258051009e29ec51784bb170d000e4e98a8900de0b8c54082a905ba2a14168800304020e4402382bf08be124c54682c707360eac1d68a8f145e127410985030a4e1a1c33a85e3170204e2100c9d3151201bc1718a8105ba2a141688201075a0aa45e6420193a628440148003151201bc16e8a8505a228bc065812104020e6c1d58a8f0426041c2de86750bc62e045cb8a7a84032a244e9806f05ba2a141718a8105a20e2c547839500e629ec1008b8a872b2a244e9806f05ba2a1416882e315020aa4164438b85520b3e25b85828403178434785a300f1000e4e98a8900de0b8c54082a905ba2a1416882cf0722011c15f845f15ea274c544806f05c62a0415482cf07220b4402382bf09262a3422f82dd150a29f4001839b07562a3c1058bbb059629ea001c9d314fa04a4544806f05c62a0415482cf07220b4402382bf08be0b7454282cd00e629ec2508bad0bc21a3c52385a300f2000c10042cf80de0b444e98a8905c62a0416e8a8505520b3c1d68bcc859f29f44e98a11025e01bc54482dd150a28bc06582cf07360eac547849d0416041c2e086170d16149c2818bc8859f01bc1688a8913a60b745428a7d142204bc1718a81145e2f2c15484bf059a12ec0d842178cc2085634b864083232bfc14a418b80e22c4209fc0731621045e1ca838a80df274c544819100de0e6c1d583ad151e28bc09f8a7d0426045c30b85ad0b82062a109c20f0271062e5c68b8e827f082c09481170c2e2f4208bc49d08ad01be4e9806f022e014409cc19714f5045e037819113a62a241d88a2f022e04fc547849d16e601c454481390406084c53d8171174a062a09fc11703220ec4517807100de274c10a8ba9042d045e0c883b1145e01c4037813f05562a242d685ab059e185c32e8a7b0ce617940b884a10316080c08b800d09822e2423d847d08fe2a345cf8a8097870a8415b4ba58bce185c33984c108fa2f121d8c9d307622e3410b43b180de2a242d5865d0bca0b3c53d8b8b0a7e2a3a167c19700df29f45d281910556274c54485ad059e185c0258051009e19cc53d8a2f09760b340378bc2859f06441558a890b5a16ac30b865d0ce61794167807107622a3c24e8081171229ec25d82cc87632a2425b83b1171212840378a7a97ab05c40c542cf8b5619742f285ad0c2e19cc0c882ab151228bc5d68a7b00e612ec16782cd17872f0c5474bad82e2)) (q (ReplayFast.packedGroup 6 0xdd455582cb15320134014812f00f2168c27c8bd50b4a2c8c5a88a930a922adc06e8ac305ca125c0248205031207240e382210ce2062c27489af136a26c44d984c108fa2b3c566818303e607c425d8099012629c413282930afe095430784a50bde1a4c35281bd0abe15d428b88f8897727d4514837515560b2c54c803313d60134014812f00f2168c27c8bd50b4a2c8c5a88a930a922adc06380dd892e012401989eb0052013409780790b5218342d285b70a4e030c53889f102a2023c050830d09760b0411280dc8a9300cc4f58375155628a401489f5009a04bc03c82210ce215222f3c4a90bbb128455f8b9d158d0ad62d185bb0569152617186088977012425d83ae81bb0ddc06e44bb83b608ba1baca290a922b1c1658a99094200cc4f5802913ea01341ba807b044219c42608481033e2a4a25ac3ad16250dd601989eb005201340c582d105ca0b745618abf09660dd446d8a430736032c09080790b4616ec02a44a3844201ea24dc60b0bb90eae02182ba87530ba42f34329892e01241604095812a0eaa165c2cb03362b1a165c18b096a27d401989eb06520ea416882dd05962afa1d4c03313d601340c98a93071700ac03d432986520cae0c98a928653062c25a848103422afc0398b13077a2c620d0c2210ce200cc4f582dd16f9062e1c5832b14862b240a08ac7006627ac0d0803313d6062c4f883290ce208841a4438b95920ca40a08ac707162a4c240849b09810e9e32d838d804e013403d438b86522b240a08ac709360e2c1108671071a182455b438d9592050456384fb15860e2c11086710652126c24b804905ee2ed41c785d715990e2e1958a4315920504563803313d60e2c0d0c05100a62a6455f81a109760dd21c5c329006627ac0c589f10693009c03d432b865200cc4f5818b13e2009c027832b1592050456381a10b4613e401989eb009e0ca40c589f1159202fc4fa834909462afc54c83a916550cae320807c86530504563838b14860ca4549848107190ca601989eb0716290c027818b13e20b440a08ac705ca2b0c16e8abf05c62adc01389b51362125c02c804906520cac5da83a7072228a409080791636168c27c83a887170504563803313d60b9456182dd07150e360c589f1006627ac013804f071a19663208078871b00cc4f58141158e0b8c55b82dd157e0b9456182d1031627c401389b5136216942d18b2309f206041d48659071a0e9c1948b1908be119c5b8438d86560e3402e8395092628a40f58acc875305045638ac900e601b41d44659806627ac0a08ac705ba2afc1688b1a87532a6433389f4874f0ea41d383f683170504563803313d6062c16882e505ba0b8c5618abf156e010c196865900b20aec23d845f09262a4c1bb839106ea2b340158a29148607ac09080cb01b7036c0c0418b82822b1c3348a9309022b2424d818b0cba196e1108ba28317196c55f803313d6013c0288a4315320eb40c5465d8cba00cc03d89ea8cd32b240a08ac70cd227d405d81a08cd300cc4f5804d0cba01ec01989eb009a05045638ac90b4613e40c98a990ccf072c19e465d95920504563865b157e00cc4f5802d156e00ac54984970342196617386588cb72b241a4833f13ea02ec5614655833e195455542f989160be432cc0430069141e5e18b5908060db4191856b0a0d182e0f3860a8caf01c458f4651890e2d62251c4a3004e1942305c4850301178e24385e28b730604116c60b0459036e2dc80da8cab00cc4f58653826229c2328c1cb00f62dac0c442eb85d604e2326caab0a9315245674641824a29c22efc54d158d0e2e1c58abe8bbb150c56645b18c861422184c32d1585068627d8ac2806702f44fa803305ea0c0401cc64d157d00ce01981a9155500ce01c8a2914e203044f88151006604b40d0808915261f6c0f2815b04fa202a019c033018a2b0a15ac207020505062a38ace806700e451480bd13ea06b40d481a1158e2aac5498b51006617742d880c114e227c40a8808f06be028201cc0bd13ea00e40a08651157e0aac03382f5018a03040d681990352068456189f1158e2a645558a9300ae1204017864105be2adc1848391159a2d7c15d81e708ca0ad40c085df148519063288abf00ce0bd40d48aab035a2b1c53880c5158613ec56485e1075a290c09386408ca302f44fa80c50c9b0d04561464181f606640d48089011a2a640828aab040e20322efc5d9175916e62dc85de8c6f039413e8635883a0a721f4c48109810cf62508188866f0cdc1f4833c8c6312d458b41038196048c08146298bde0952312c43f096e1982265c3970581024e265809302ed188e2558b2e8c2f0a44132461388220ae2308c5cb0889182623f84c08baf11f426040318062175a2ffc8b1020222422f3c39117690c261cb8ae2812f0c2404b45e3862e2d622d9c5b3150e0b7c53f45e189660ada2ebc31716a516ce16c82d3150506d60da84788147028c01145598ab216ca2eac41304fa05822e9c41302b9171e200843e8adb15442b645c182922b9a2adc5510cf5098e2ad82628b7f09e45794035855200d22dec05f177916be0b78b368b5b15445a345ab86a62d2a0aac14502a915962a88564830305bc0c04157828a055a0acc14502b1054e0a28152858b0a8c162418982e206222bac5530ae915ee2a9857a8aef154c2bb45998aa2) (ReplayFast.packedGroup 6 0x19062098ae88c7b03941cf463181562c1a306c4110862163422a439f85020a72197c281160e0cbc1cf46098156057225dc4bb0d3117b60ee860e8bcf03940ad42cb86c20b2a2f2c4090ac508160d982048bbf183c2f481be8bbb145c0fc45c38a5a0b322dec32307be10ea163c2c7113d16de0d981c28b5f0a045874549881216b20afc28102bd126e0f785690bd90b1e24d88b302d20b1c42d83c1079222c4457842506da09ac2a488b507f6134c2b185a98d3a16862c3857f86b610ea2bec0cf070515261fd8827023a09ac20f8281160e2bac14e80990156033c45684d506c210ec330866b1616085431081c503860e1412681e7052d1326182832289370f34163c2c70fd205ac459849b116a1fa4209828109922c1c055829d10b609ac2a4858d116e0a242554549915a033c04c885b057e2c3c267850b0776145c28a88b1110222bc1b68403070a191432385ef0b42070c12981ee899308ac44081cf8b22073a03fc48d00fd130614484eb085e0b2a24dc2c70fd205ac459885b093622dc144826b09a613042b184a30d25130620283c5115d126e209858f086209ac22a834f06ce22b424d856c8977190c1c244ab852e1864251cad70611126e277886e861310bc184410986ce04221d2c2750a1a158208dc11b07491266276856c89130fbc19c447d852e11ee576856288df13ac165446988220afa1bac563022f045c18e433d860a0c72196cad70af10cae2ca8646861313ac2bc40e981d207ea179c4ed05950b9e34e858708750b2e3508578858f209c44f81650fd10a4e269859905172dfc0df42658c7a0d2a12ac4f10af108be0698154845b03b414e41cf8a2e0afa0e4c643070106e628a82be831714842bb418984e2100c04f814181b2056209bc56b0b9d046e32786aa822f161434e4109858e0fda06ec5cb0b8500e609b8adc8067182c0f3822c804b12242458ab48003050401989eb01ba2a4c00080510371000606e8a9300022afc563818b096600e40368bc1006627ac0128a29005208bc2d184f91626067c0c98aab15322eb40e7402580022afc0c584b3007201b45e0803313d609544f88027004a08841174025958e009455b847f00022afc0c584b3007201b45e080dd152619c426084a10371009601989eb00022afc12a89f1004e009406e8a93008a2b1c0c584b3007201b45e08109136a26c4173807b0b4613e4567819f032613d42be8aab153213245d6811714860ca45a6841d067100960008abf031612cc01c806d16260efc0844001958e00cc4f5849f05ba046c012802d00522adc5148189158e00cc4f582dd0ce208840e48000831303745498497158e175c0c4420380d618c208dc0dd1526046c0dcc1931531046e563803313d60b7406e8a930372168c08d84f90b7a067c555411b80722b1c24f803313d60b7406e8a930372168c5ab82c50736290c27c826515320ec41018069177e046a132c0dd0655072606e8655152506e601989eb0caa01f20d0c481005616942d18b2309f216bc0c0833d04e206cc0e440dd806627ac56380dd157e0b74029802b04aa27c40d08a9916d206e20d0c03313d60b740cb8aab0342194c00041a18902068212ac0b9007108be01c806d031612cc58981cf006627ac027807a839f0eb452140dd8072062c03680dc83732b1c01989eb005616bc0db81b9090206040c58039016213a44d789b300a2072425185e483931284028833d17aa074c145813d894a17dc0e7413b88620b32084c06d02790376259813d077a2c4a049c2210ce21284260403981ba00cc4f589f5009a00e455b802d00f6088433881090126182456340938a9a024a084c09305962a6425085de8127037401989eb13ea013401c8ab7005a01ec2d184f905962a640498203020a2f541d885dc8127024c55580dd006627ac4fa804d00722adc016807b0b4616ec27c82cb1532290c2de820716da2eb455f8499158e042455582cb1532290c103803313d604a43f2409381262aac06e803313d627d40268039156e00b403d85a30b7613e41658a990276290c2de820716da2eb455f8499158e042608e810905e60e6c46d40938126033406e803313d627d40268039156e00b403d85a316ae0b2c54c8111022a01c41cd8abf09520b1209dc13b012503760c5803313d600e455b82e3158e12ac16b8abf05a2236c1cd8b9d14860b2c54c89f5009a03742d185bb14e2049408482070c99037601c8ab7006627ac16b8abf05c62b1c5ce8a43005a27d402686588073024c1658a99006627ac4fa804d135e26cc06e89f1174e0e445638039152600ac0e3807b05a20b941848394838f120401584a1009a16942d18b2309f216bc0c0833d17aa074c13881c70392081630785e9038500e60498047072203744f889f5092e0ca41d4832d00710376049804701ba062c1c88bb503e3117c5d740dd806627ac06e8ac713ea0b441c682210ce207c20f9c46908dd07c61658a990942024c02384c108f6120423e8a9303132b340fa818281bb2e9c049c2cb153200cc4f589f5009a28a40148375155604bc03c82b51486179c01989eb06ea2aac514802913ea0134097807901262b1c2d28b230346126c549409386ea2aac01989eb13ea01345148029025e01e42d4860d0b4a2c8c5a88a930a922adc0248497012608bc0ed8182812700cc4f589f51452))) (q (q (ReplayFast.packedGroup 6 0x9c1bb80cb0242263424281eb01b500c601f898f0d4200cc4cd8029009600944d3803512ce018c038895313460b744d482f9174e256401381a30a9a00c201ac033133600a40048025134e013401d89530056009c4c68959092e00d2026c025134e030c014804b010a254c4bf812500f2168c2dd803f01f602c403a898f0066266c0048959011e02cc0e589ab0966236c27a839b08c2015406583a912c900fe350802900e601944d1895305ba066c4d440338d4200a400480170076254c17182d7005a26a44d1803f00e2263c4b381a3131a15342a18993135a04a410380328077009406289a6805300ec4ac8029135200944d3814b029a031405f895312fe256c0fa82c7011e013416e82e31346266c594898d090218ac02389650256054403c85a50a4e2c8c0508181061a07ac4d6849300b900ee01280c3134d00a601289a705e203144d189530052066c4c78025134e0bc44d1897f00760b1a02cc0bf12b500ee01289a7007603144a9403b80be052c0a681f505ae266c5d3854d165200c64c68965132604bc03c85a50b462c8c27c860b010226b429b89b080530be44cd82d70d41009601d895b044200c40128959008600a417680670c5500a601289590062010c154803b12b600a44c6894d0286254c015804d00b200fc4c7806b1326024403d85a50b46071c59184f91352182c04089ad0a6a26c2048c06b132600c4154802512b2010c02c803f131e254c01d895b009a00a44c6802b05ca16d44d4896709160ea40948965056a01e2035c95301220b94035409180620aa401289590086016401f898f12a600ec4ad804d00522634015894d028601ec0e3806b835626a201fc14b029a05d40398022806300a44c6899b090e00dc150834f07da0fd4199803b12b605bc0128959129a050c0a4814d0182254c170804d00f600c42d285a7161a2c8c29c80af0ca22f0c0c0803f06260c3c138896506f2035c06c80d10b2e02444bf81c30bd205b421c85028063121c01b8b6902fd00a60128959069e0fd40a5814907da05340208029165200c2014c02900b3268c02c803b804a02e44ac4031866602ba014c07100ce254c0258967005200c44c781a3135212845b6819f132500a6018898f0076012c035895305ca0b842da89a91336259c5d389650052069434b82b5132501ae01d806713460b640d389a8807700944ac804102e6052c0a68b29016e008a018c14b029a00c4035895300ca00ec59480b78556266c16989a280d700c40a5814d05b60b844d1899b00e62ca2018c03100d601cc110895a806300944ac804102e6052c0a680230556268c01880598682256a018c02512b20534020834f02962ca40b98023055602dc4bf82c7032a0c0a012c02512b6016401888af131d016607b80bd12a60d3c1fa83ed01320ce416882e100b2266a018c0f70062068c4d44031817a254c013805100f6169458680f7069e0fd41f68099067200c44cd8059078e0ca207bc0bd12a6009c012894d0286263407b89a905ca041c4c7805109f6068403d4107804a22bc4ad40f7931a03dc4cd810709160aa405e8953069e0fd41f6809906720fc413083f305a20b6c0b8813906fa268c1318009001e12bc256838f0369041e17d86a081ef02f44a9802705c2178c313819b0b02263c028807a817b009405e895a8077052c0a6803a804b00944a98343068226ac4d184b300ce041a012c18705d6264c01280270132052c0a481710326066c1c6898d135216942408b0d164606042f1860b16a2076c4cd89ad12ca011c1cb80f685d7065c01242218682268a0c3c3431355009604c8343135605c41c68b6b004905c61a783f507da0ce416882db05ca0b844d189a91336122c175837d00120edc2f04025811e01344c784b512ce05c4013838d0b4a168c1108b0d164602cc33883411346061c5ea8b8108b6129c4d485970002032c29e8965132600940d1898c804b0d3c1fa83ed01320ce42f1860b1336009402382ea830f0d3c1fa83ed01320ce41038187041e264c000853d135200c44cd88b107d22632458c2e900b116d616d82e513462e744d444b5868626ac1a089a300e212cc25a40b38b6a02ca315c62b163122be0a680b580d602d237dc40d04f6158a372c8af0dca1abc0b586fa915f1c54448c1650d652036406871890df17bc30e45318472043c298821c901b059435b456581ae15923ffc58b057d00ee0b9803b004507d60a5814d03ea2ca43ff405d85ee0172405c32715a11ffe013802d12ad07d6015802712a9011602281f48fb7169403c405d871e0172162c05305891f5e0a58149008a03c2351c4c716dd119e23384e08c57052c0a6862a8d430b1c4bf4697809e048403c465b80a6127c23f865b00f51a4604f8156826f0d4c1fe809f02ae04dc341468f880208ba346cb07007e0e7a343c4290aa6051420084b683eb07d424a468585520ab4199468387fa1322122c425085224ea0e2c28f09e217aa0e0c1c5048a070233ec429115519ee55889e505ae2aea33ac4190b2214543394565880a14342b28b6115f119ce14082be8b5f107c2d7439f883e0e7a337c0e503f919b613585b6892b12540c1463d883e18f2334c50b0709199e29584330599197607384828bcf09f42f345ad87fa0b9c2d646598132031a32ac4d30981194e26a84c08c9f1354326c3550981) (ReplayFast.packedGroup 6 0xd43f88955914e059441740cd819a0edc07a495386c2134401943e981aa0fa41c6494d84f2134c01941cf84fe10440e745db8bb6182a4a3c5cb127719845684937882a0cea495c217087902ce13484d3016524062c880ae894f074c25340e983ae08cc07448f984de134c23d83ec9093145c42448f58a02167433248e1864e110a3c6c225052d1a9e2a981b30d4e041a25dc0630a1a12ea3abc26d0ead0956147825481a309cc068403387fe00ca3a5c6df02ce1ada313c77d0f1a189c3a5432d88520cb421f48db85120a1c14289008dff0ffc20086fe8eaf09dc3ab46818d021c5245acb3110f50986137826091631c640b486de866310a421288ce83470cc40d148af93ae0b544ec484d953a0b5c550484984fe084a196c32d0cbd20ee19382408fff107c109406f851201ba3abc27b11c1068613e81a08d47152443c43a984de0ea2075c0eb05751a861ff83fb126d0e9614483a48d2f10041fe83fb10911a461fe83fb0f41017e214805e81d709f4075804302b51a3e450885901762092054c0a900451a0e1ff840107fa2132340c1690db519ce21288608ce322840b48828806b00d43f38167104900d60b580348347123c0d1465184da09ac137883a8c2f155c0eb86168c570ffc1fe88be8c5309ac13787588c4f0d742d6461595da09021d2c26f074a0be2026c0ab0099181639187070a921cea2f2c28716620fb443245e387fe0ff41fd89468bc3161c22143a1884a0e822e8c0bb15fe0fb225cc5b70972041a2e3c28911a5170e12b82cc8103027c26a808080ff02bc03f85ae8b771234270449181b2124424f45b5820e2c0c0c145a789a603da237c89908de1fc202ec4cf00b905061398407028116960a2882e81c70f3c16340ad883a038c056458395c201ca265c3c1119512d60a284b509960562250c271036e079c0ee84a082bb026458340ad815a05722c0c8fd044a23fa2bdc6190aeb2b5c245456984de158a2b2c0d715f1094e2bd851f04a5157e0d98271094914f61cf868d01e9078e58584a503c606fa29cc4d304f22b64299853587b6158a299c1b304f2154458584a503ba098a0e3c1c71292135447a41c789a2071a0dac22b036a032a108c2270421062e144818a89e711b423984f28a5f127c5828062895f08ac0c880ca8373105c0dc425384a6074425744a78202129a294c1d90439149e14282891255141e11b821a89f3106c26d851305710bce14882f2899707940ef8629037912d613884b4810316dc116808087d30fa42e641e984f607a225ac5c90b9e183c2f784ac895f086c0c281cc895b094c0ee81bc894f0a34290860500e5128630a869f0abd07a62e58ad915de07a4100449f84e6101c06c8154892f0a1414c44918b9a15a40f6448b85120c22244c26b037d121e13581c288ff09fc28d8417042511be08088ca8317062c2bc446196fe157a1fbc41b07eb09fc28b87fe87e7145c2c580ae86e70dcc1fb43f18ba20fb6135829a8443146c11043e98b8a04ca1f2c7a70f56008a1d7c2910b8504d609a856280cb0a3c2fa806487530a2414d43a7836606f21d2caed053504d61e9857881bb037409a438d880e0e321cbc40704da0e3606a815486fb11ac23884f2868f004401080f0868b09ec5774343949a0824528434185aa278a0d0c41903410c6620483190ac50ca6142822905310c4e1368ad4861f1a0428742f984de1582179c5330b110bc60c2810485db09b4135883885d710b408342cf89ee29d208cc58b0a5a046415f4255885e09520c5c18b0d590b165828052856b0f9c244429384de2b52032c0650399098e26981b3037d098656c8562845f19b4116c5ef0b9d088613e8b74841b0a1c43b4207813219b20fac7550eae11e20e5c1330b06187a0e3c4d311d1069614381a4836b2bfc12041a5850a23fa0d1c043058106860768162832b0a14580418b8c420a620c3c5ef0cd902e613e80b8830713442f2417f845229420b8c5290a5e11e20abc32302a316142f8414d84fa0a720a1c28f05e504e613d829280df154c037413784ee04da083c28f04a903de13a856481b70d4c34140d182ce1a3a065c273045d02f601785e2817709dc0404073851a01ca02ac27f00a9014e13d805280c710141d2403980c600e205cc419045902de15582ce81672bf45aa404b8922012a01dc493007502be20f8672809301241d7409187fa023e1b084408103102c348407988520d6c2374075880a035413d815480e710b40c5406d88620a44166406b81561972034c52d0439019e21285c680c30d6c030406595ae15e42ba83e1041a183a030c16b0885017e21f8b3b0aed017614482f280b30c1420183e480ab145c15e4053881a055a026c41d02c1012e0208182807f1234351403b808e132a01ac1690fa500ce58485628053151401440318e321b7c0b487348053152c15f402781e207fa012c027004a269c01482ff135100a60138025134e00a418089528053009c01289a700520bbc4d14029893e00a44cd847f004e0b4401883a7004a01644d34031804a269c4ac80310176256a018c0291336009c1688025129a050c029802d00f616942d18347068a2c345ab8507058900a6013802505ee269a013c025134e00a4004803313361a84018895b00da018403489a312a6259c16e89a905f2122c5d38ba112b22ed44b289ad0346)) (q (ReplayFast.packedGroup 6 0x13762c7845486f311c423184dd081e0de214fc37d053e176402a46058e760ffc21d866115b218122ecc31b0bb10c6618c8a728d6f0f2c163431986321d6c26a87b08d630ab415489368c2f02bc1c9839e8bb30f34235c80d0dbd119e02a837c853f0df400b829f0e690ece47a8442862b11c4231828109c2084c2a08b0e82ff119c2aa874e810309dc040417788521d0209bc4d5026d044620e85d880ab005c39a402584de0f5a00bc01704c21be435b870f0e320076115883b00c1005e130847108d6008400b801d04ae0094296823500d2044c21984f50b11009613086f9003a09fc13e80250042005c088817f062a0eca012c6d3004a1ac200ec2610df201542c586cf08e2008400b801d046a01a40eb8113076e15040fd81f90fae05dc30b43158b16098437c86ce80ab098402a82350d6e005c1308021022205fc18a801704c2008408886f914590ece18a8a2c82ff0aac15783b280ab098437c805505221adc0bf8718876710cc29583b282ff098437c817f0e251be637c86b680ab098402a8021002e199c08980690d9d0156238846307ea015420d84e08df305ac38c4315862a1c4a367c35b084e1cec1ff84410cd6188435b871306521c62233c3f90d9e052457d42c58cbe110a130c46704c21be41e783c9078210dc162858b06b60dac53443e585520f9452d44678df211c4231855d09ba09841e783c90782119c137872d0e4610944a9446785521de43c1877d0566134452c42618df20f3c1e483c1058e22c4391846704c21cea233c47108c6162c233426186c60ff4268872d0e521c64212826116851be621b853b006214ec1ad86f88a7702ac583853a8df30f2437a83c1084e10f433085cb0f561ed437c849f0eda00941fb87c88f570f2437a8427087a19842e5865f0c92109c1e783c905561ca438e86df05860db43d5849f07460e8438780fb047a01a4389820b15491bd620083fb0de91eae2c580250e751e6e16e89e081bb0e3406a80dc858b0aac15487c90f360b0c1628a528c7718ec21d4327864e0a623d0c16b02d21ac23a7c3ff07fa1ec2099c0d302651b3e20083fd0de11a1627088488c130134233432b893e0cac1c2445188a221344ee45d981560cd22cfc435089113261aa84c88a7711c423182ad0552107405584df067511d605581a0836b05940da4139836604e2233c4e10b5d058e140816288bf107430443218306134434d856b0641114e13f81fa80d3075c148806888a322bc16e82e31535113e16b89cc889b14ec0d8444b84ea2bf403144498aaa052420f8afa865309bc1944423884e10861a985ac87cb0aac531803705aa29b21e1c7a101aa1b221d8c28f06590dee1ad892a86f311c423182ad05520cce26f83328687187c2c3834186b6110219bcb3b08750c6e0a4841308a50c6626884d30e9d085e10b8382862b0404396431185a20daa162c7bd05661ec2130c2610cc108061e5871c834f103c342419d8556067410081a712ea0b4c14f4201855625dc16a803712f9069e20a8201053d0676154897114b625bc20a4025833a0aa41558a53004a0b1401b8a5705ba27240628a54833b00941628037033a0b5416b89cd018a29920cec02505560b1452e803714be0b8c06289ca806f0aac01b854714c500de18882d70a8e274429d85430a9a29e453b8a51034e06745258a4d068600dc1d885d90c150c46154854714b50b1601282010a8e09ee15582a904f6294c16c8a5684f70b4c16f8a5e84030aac1548a5b05a6298a08bc2e3068101d64b2834480a7103408b86fa804b08040298311058a1c740a7802500ea28241e7834680eb1ee406a83cf0d9d0096029831104021ee403a871d04f610340a781450aba154423884630042005c008801d06ca0f9421084dd060a060c26886930d3a00944c0859f15f60d1421183790a050c46162829f889a25e44bd841514d108061e3871c80a70b14206829f0622080438e82a90cc2172c56c80530df602642678365066d0c4603a83110cc2172c56c805306361bea188c2c5081a0a7a100c2c5088601d438e866112b60f0a03ac71d078e080403a82c5062a112c3dc420188920d9438e407588921c741b282c50e3a10340a285510632109c220865f0cc2172c56c834500a6080437d837b0a060c4403a444b88961e8218cc71d04f6103418c444b84f610344a9818309a20f7c08b4315862a117c154844b08a225c44b78afa88930b1418ac2a914a90b1638e827b081a0b1418a8319877a0f2c1e783c70f861b3c3dc836d06311056227844915f50c661c680d5062f17343218382862b103418b831512750c5e206893b069e0aa42e5805301322b6437d84cf066e0f0c03ac075079e1b22162c71d058a0d3c18b8319082a1034568866115b21bec15485cb00a60264267833707870f1c3d04319869e0f0c18c87a0882b1ee43d5841508cd0c5e38e827b081a11c4235846308ea256c33083cb079e2b44367831707190c662078466862f165434f859903e90c5613d85cb15b20c6402942c5862e0c541624965960a1bea4adc5cb15b20d141bf820080b3165402c44538aae10c457d444d88a6260c2298447089a261457d4467855a0aa43428335099e0264162c2c50df5117e1548a5a80fb117c233404f809e00ac094807c81d3146c074495984f2134c1ff85628b630db42d88af892af) (ReplayFast.packedGroup 6 0x5400f811285a7087c16983c5043e014408487ba85a70f34007801f078a03d422f80510f5a1dcc1e686d108ca003c16087bb01ae28141e582b30f31087e028821f05a60b5c39b8413001e007c1e683c501ea0a7413385c101320f2c1dd82d90e861d441bc875285b3117c26982d904560c8403181830f390c8634d869f0bde1884243824d052d0b663b587650ece0d7c159832085af087c02887610f121d2426983c507761dfc07b878485a7087c36d81650e290ade3c481650df9087e1e686b280ef0f3403b86ca835f1cdc269870282531484094410980a21b6c385852f0e6d01de02886bd0da214bc357405188da005400f8477079a0f141dd83cb043e0adc21a805100ee1b3435e800f003e03d420885550a7a1abc06c82c312c6006c1ac8a2080ef0f341e283bb079610d4028801508da0adc232800f176a11dc00f821f01ea10442aa810900ee14f40d782e105ae258c00d410980a211940078bb508ee007c10f80f50822155429e8109035f035406b86e28213005423682b7003e111c1698963137a286c00d8a2105be044c51189fb035e049c50a401b88e6006c08442d3802a11b415b844708e6006c16989611376042400a801f143a0b640898a1f13f206bc0938a1285a7005423682b7003e0acc16982d508920d9c1708a25022606bc4fe8127142d112616187a2888f11cc00d8a05140e257c1698a090213111c0844051801e007c07a81730eca1b043cb80d706da14f402886eb04e60b1c1958a0103ce0372028c79706da1b043b2801508da0adc007801f01ea14f437582c704e6035c0ba8173065628045018a0703ce05dc02884a90c5a0fa216bc2dd05ae281450f81310a9a284a170c44908c628841708a1a88c70b5c16d8a1c889326f44dd82d3137d10d61e28724821f043c5dc44178d560c2220ac27302ca12ba0fbc00f003e05e40b981f903ee1464078421189a61b42097c7670a1a1e72094c1d30421048609089c5146a04bc4fe4121824226fc0948a168243048c09089da87c70c7c1f18382869b0b0c1a643e7886213721f2c42506810f0e137847b05350e2e2678b40868b033c2e5834486ff0acc18e42c98b5e16ec05740f98862104416680f905910cae20380d9065502f617080bc869310c427b40f989622c3c26380f880db14b40364347898e12cc199434187f610fa19fc36d084a0e8a052c40f06ce1152021c10b021a029201fc04303460b0424982128023004401f4171802205c219bc01116dd03e600880f88667004423c40238022008a185c4330a560c2a18cc23516650c562a081f885570db413dc405097509861128496817b02f45b38348834f134c44d417780a20e2a054c55f0c35005e00b8862800716cc00140a58022029405440a38022029c051400d801a2e0a018ca5906fe29ba00bc81d02d22162008c2ab0e6a00441308011079e09ec32f803105561cd40bb801700220c5437683c90f2a0fec220853b034d0c5613d86190e321d04144801704da0a6a14fc5170cdd09ee38c85750e8100c601882ab078500c638c82ab0e6a1d0413d80178556005c39683c10021005e39a80310a76109400b8605006214ec14f40178e6a005c1cd859f00610b162d086aa80630aac01842af8afa0e7a156c6430c650aae1e6801085531a742c38ad084f715d41624025851210a41ff802484030a240cec42902ff09b420083d680ab1844330403784d208ac14c401180aa05fc39a80170022164c37c83e480430cdc0834011802200dc0108b070a7a107c0558684806f05fc39a801700aa0edc19f847108c6004401b861707ca067405584df0d6106760ce816b0c4d00de008841902fe1cd400b8036833b1b241ae85d8806f164c58380ab06290046008817f0e6a005c02a874b0dd21c041f282890a8e09ec22184a30cbd00460bf8735002e015415482af029e10043a58011076e0cfc1f2843f0a82197c3308ad70b9600dc22280cf0732105c2c940378f0e1e3c175875c802305fc39a814f0e960154155802100220aa4078819d0d7e1e0c06a8a05140e0b5401b8a0a833b05fc02a8735029e1d2c00b83e50a8e09ec221865f0cc22b5c2e5844509161b6406a87c082ff01541e2847108c6008400882a902fe11ac0a484130b8202ac18c84e50e761ca439187070566135c4ce8415157105fe0ce805580aa080439a411188620c2a02ac7190d6e1c7402a83c702220ef400b8437086a1124199874080ab05fc1f3805482ff005c21b817f05590cce1ad84eb068d0c6601086850a790ab6238846309ca164c18c417f88e2118c15682a906ca0cca088c69102221bd202ac01700aa197c3358ad70c4205fc245875e82ff095459887d080ab005c213843702fe044437f84410b2601520bfc17f06811ade35b86f90e691a1623884630d0904461b281108d4f10a408345d98d921aec2d686d288cf0a3c353433f885210943e5405580aa0aac531833f14e90f0e1ab873486fb13540a14379880a0db406b84ba868f1e84037431b8b0e2d0a0d3c353034d0a7e1a98722834f0d5c3c8405586fa069c02a4111855a0aa408841a7853e0d3c1be831b034e0d1c1aa86f0834f069c3068378868f0f2c1be829f08ce0f3418d82ab055217641af83c507860d1c50282d3140d176614f83550f21119e14f837d08ce0d3c3068379069e069c391835f0d6d)))) (q (q (q (ReplayFast.packedGroup 6 0xa04197842507f60dec189432f80a61cca187c6310e4107de0fb878a85af0a9c1528553085a140a156c31f055a0e0a029c0530e2d065615382a303290866306858d065d014e1e68219068e0b5c029840f06ce0f9c39f405380a61bbc1e2830f0f3d0b5e1e582d70e350d1e02986c706ce103c1e586c307ce0d1a16bc35905ad0d1e1ac82d70dad08661e2834707760f2c1c487930f661efc216835904310e2602987210c62013439c827d06eb101414e870c868f014c218858f014a1c8216bc42f04330a8c1528218853b0a8415380630a1a2d8a0fec31d055a0e020b1c2a1054a0b5a078c0650bd1014e1e582a1054a1c6c1af805305ae1ce2029c0530dba03c433a872681e3014c36e828108260a74067816101320f2c38d835f05420a9c1528403063e18bc3198ad70c86122c1c3873f0a16058a029c05302ca03c2029c0530816051439f82890aa60a9c152842f03f9087e144841480a70d5402940f1879a1ad2029c26d08160a84152805301e2095c141873908221634587821f053503c6029840b05420a9439c80f100da09fc1a38639063e027c382434784da18842ca80bb0e8e09843a2405385420a94029421f8c36133c10f4333830615d4349431784de0d5418b432589d6062a18bc4ef0ad90c4e2be829c85af09bc20482d6861f0a8415382f9880e035418b839685af13441ba4195832a192c1d142b78a92135c34d856b06490aa6325821507050996267844884831e9431886f6843f159c18e4219891613ac1324211881213441e141ff8116031a029c4d100a507f625f841683ef1dec31886e68393072428441f584fe145c08c41af83ae114a0cac2a5054e12da0c0c06304f61a741ee8587068104ee2c684110a8a14fc15f8257027505e6137819505f105ce135829682e318c403e85ae8293163c08841358cee19e456b8ad90269010e1878180801f003c02140f9801e0d1a078c00f01f1028e00780a281df003c0b84051801e0cca011c00f004500c614785ea803f09f4026400f801e1c5200ac4d30035003e00f8051002a00c400787370e6209bc1ff849708f501e6140831480ef0aa44ac405189421cc400f8015092e0b5c14d861b15b21cdc4ac8702803f00c400a858b02f21c2200ac015094200c400f80510b16086200fc01505ae06bc39b870909de1cc400dc35b07fe2b6a00ac6b302d61cc40188077001f00542c78413029210c42ab800f003e1154061801b0ba60e242e040778b1a086407840318e7a07d438a8289062603bc35c803100ee01e426a82110c621b12018c6b903ee00c4108827d009a07f2077c7150e7a122c356862109e607d40b984eb06260a242398465001e007c0b5807703ee00c420984df0c5202e413e85c1052e0134060813101de27a20b9c73d09d60c4c38a873d09e607fc0fb803104fa05cc53a41ff89162b5435586ad04d609bc13485870c42090411182b715a20fec3a88629043e14540ff42b78f9a0adc3b7431383ea1c5423686e506261cf2236c1f700290c4e18986da83eb1c540fa86db04da128439e805115a907d625084a300ef1cf4279847308da119423b81f509d601dc318864f0f4d01de239846509be164c03b8aca89471cf4144870300f213540d786310e3d12860fb80310c820052117c09f045e02ea10cc2810431125e1438708851709e42a484d70515124e1ff82e700c511ee21383d688f30ffc1e142138836084a238c5910c2511ae2eb8b270c15013e2ed804e88c7101c06c838488930a043ff444784f218542b1443582ce019a08bc2df022d0e9611384a6856f09fc15b410f8472043a1cbc165072d01a611a806881d309fc074406d8b1e01b20f1c27103c50d160dd84a0864f09dc25a40658aa60192121c2430959098e13c826281d702e4075432186ae110a18ac58b03710b66193843e81f3163407c42d78c520b5c31e821e82f311cc23684f509de29d20b9c5930062152c0b9817906290b5e135826d0dc10ade0bc81730bb903c60788714843311cc232860883fb1b5432686c483ef073c018401587760052078c8910db5009e0d984ef0d2a166200ac0150062163c21883cd01e2170c01340f1801e007c0b983cd078a03c40fe402783ee003c00f817902e60f142a2802683fb14fc29b81fc82eb0db4195401580620b641e6801502ea1f143688759085a0adc114877505ae147c14483f10aed05d600a803105b2088c1e686db02e6224420683a50752142c30d834503f9005601882d904460f340fb825702ea005400f81790daa08a410c877685b31cdc36d826d0e7a0a243818afd0b310866089821885af05d411a82d702090b4e4058240832309b40c8839683ff09f40bc817301da07fa10fc26904d61d0a0f5c553036613b403241638b1a02ba097c41f02c5042613c895281df03bc3ac84d10e9903be26984d50f5901de3e684d30ea9014634087308063087c1e6805108e61194007801f08ee05cc169807700620f1428e80f508be13940778109025e135c35c80d70ea104be36280d70f39042652481eb14dd03be5068a0f0a1a04bc26b8750806301dc169821f079a01441e2874308e61194007801f08ee147407a876b08be1d9c16084e509ae00c4506407785a6087c1e6805108ca003c00f847701de0f1428e807705b204243b542d985b2035c06986f285b3283c286872485af) (ReplayFast.packedGroup 6 0x9540d986a51616135424342f584d62d720a5c14b048f22a443684ef002a21620a5c0950cfa21b445088ab06fa216204ac5550b1610cc1858035083e2c1c1cf868d012a052c12342f389da0ec2174c43305e50b5e1ff83fd10350b561ad85e0858313bc00842b78866162c1d742af914621fc24f8824855310041fd8846854f10041fd882a854b0a9415382d5089d0a9e52f82e313950a965298a5705ba27220a5c14b06e50a8e26885688543188c0d8429d84d213ac115818a822f19ec08b879b1559060606b818084c309a4130425f87f60ff445c406980d2036a009c4290d4e0d8c59d8b428013004c00480f480971254025844884a309ac1eb424987161402123c28107e60c5407a424189de2dea116c40107fa212a10bc3fd00cd082e27681b300ca1a4a104c50b070d07ee2cc8b7f0b7d07de58180628393122c46740078512233a002c005000d068e002859683430a1c43a419595b215442b4819516b502ce1378287052a186c2a888f909a606cc059819587b6078a0b1c26f02c5005613c801482f31664576817282a3027c33641238456039e14480e6821b174426a809f01760934116848682070a24569810681930a1c5a2406f89e201ba033c35b09d601ba019c4d304f20d6c019404782f61222008c26f0ad900160088123065e10040a282a7054a001439580c90e7215440d1400580221c5c0a88123065e100422e8005054e116c151842500ce011c32f86610c92172c1d183a1088a082c086810281930edc0a8873f0b16048c39380c90e1a09fc1978179084e0d020bcc71702a21cfc02d8711050a048c064870d002209b4197840105420a9c330866b0b960854310844507020a64067850b044607ec12f866682c7109c4a94151865e00442008123054e0a94343893a8247004419781690e2d03261978011093e03642e686430191047e0a885b681cf15ec0b9403f81462c1a01ec4d3088d00a61128178802300fc36e8011065e00a4395803d07821ad201ec37b007a048c1bb855307fe10a415382a50c4a065406780250ec609f415082a3009a25b44b9815b05d20eaa01ec37b0e2e0ffc15382a50aa610a43128247087e198456c85610cd61884127805f08ba116c22c811f065219fc2874029807e1b74008832f007a1f1c120828108520a8415283fd06c200a421d81c90f6500f639c80e700220cbc36e8163034218c401e40c985420a9c1fd8382807b0a24067842905420a940fb803d07fa10ec3308567019100f6363816b032a110c3cf866b007a188401b876883ef0d4c39041a180220cbc36e81a10ef60ff4140842905420a941b0802908761e040e4c6610ace0e2c18e41a1861a07da0b1c39f0db9039e008832f0dba058c073839f0e71039e21480cf01ce1c9c0cac2a1054e0fec10b834082c70cbc36e803f02c61f1c0af82410f660d4c01441638e72057c31887270e4200a41ae83bf058d014e1348324807b0dbc20c83b50a3611fc07681a1007a0e62008c6dd007e004439f87170e72014c399819506c2058a0cac3ff0e561c840ca825700990656213852b08661624274835b0c7606520d1c4270c490046008858b0e7d03e6067863480231cfc39580af0b5e0a040dc841f0022068c583402987fa0a8415280290193057418f402985420a9c3198643055d0046288848d08ba0a84002845b054614ac18580f900222abc54a852300521a2c54d80c904122f520cac2a3054a0d6c1a5403f807e1b72086c56f0d121492034c567178d00fe0ca803f00a601a40af865d039204343d783fd0f9d043602983ff08121ea2085c10b021a028a0e4c2490e7101a601f819500d207241978727073e2c1c067809905420a9c1c186450ad616ac39041c980a607243db84030f5101a6029825107f20f4c1ed85e315d201a43e742518e4e1ce412485e706e9092604c82a1054a1c1415b872083930fec1fe879e80d3014c3db80690ee1065601f841d00d602ac5748b0708be033c39c82a70e4e09ec3864123880a0a72034c55105420a9c15284050a1a072201fc6b5007e1b72023c2a7054a10fc034865f0492091c281403f87360cbc2128047007e1c5c0918727032a05ac212811f07fa0c3c39c419581721c32091c16b05420a9c152855107fe09bc3128069071225b4091839112b9047e134822b00d30a9c15282d9049e09443124047865e0dec197842505460a9c1d1859b0cc60d6c221403f80a601a4399403b8502107c01f812f008e00ec160848f089101a603483770736014c15082a3023e06544cb83d105ea0aa44a7419586ee0e6c029819507a10aa61548388832b01a408f831307f60ba40ca42a987f60a8415382a3024a04ac154833e832b0a8c0ca824f05f6268427d89a5065a152c0988990832b0ba417e8950823f0fec216855305420a9c15282d7032a18fc1c1811f0c490c4e1fd8069085a154c15082a7081e0d1c16b81950c7e0c4a1a3c3770736014c15082a3068e26644cb82ef07a10d1e1bb839b00a60a8c20b8347133d105e17b83770736014c1e8440f80d20fec2168377073610f432f838905ad06be11a81ae8713014c15082a312e60d1c4b6406980a601a4399837b82d61c5a189c11f070501a636e83130e721cfc2028053054e0a8c3998425053a0f94386865f0c920e8c07d810100d21c421a3c2e907a10c4e15082a7083e)) (q (ReplayFast.packedGroup 6 0x104c1f3880682930c5c3f3411b8fe21fac08d87e70c9e1f7a08dc7f50fe601f62c7843100fa095c12e82cd096214dc597847080fb10442c78b0f057e01f429b8b2f029101660a2818906da0162070c59d0095032e286832a814709f40a680e101460582054c287044a074c05482c8811f1fc404787eb0fbe046c06580810fa5032e26a87d501960bf208dc591120216bc28984e1098e046c29b811082cf0acc40140cb8b9e102c04f80ca823713dc1308a7481db1f6440880d91011032e2b584c8811f1fcc3f8808f0fce1fac03682110fc9023e3fa87f30fce1fac02ac26f0665014e01280cb00a60fcc02a805380a6024402e82ef117610944508389112608a404788be80ab014c02e8115004a0244192858b117628b4080889280a7024417780cb00a600941f980548197024417780911106007445040558c56017404888bb0212198456c88bf12b22172029c091064a015401281f5012220a4048805d0802014a02ac09110521a0c02e8091117604243308ad9117e1bec269885c80a722ec08486610b96032a012c0911182024402e8429004a0154029816b02ce24c44928845074a046c1cf891906da03b449740538122017410f805f124a0804421805300ce0fec110405388520e1c029891480bf10a4146852102360f5402f4221817224a210fc931165a239a02ac09105de009402a809111420a2410f822104be0cb42768870843f024444184290539015611680250122087c0d780cf05ee20a408480551141087e10f82f7880220a210fc8291142087c441422d81220174498822d00cd0096048802505df05ac45042c5858a041a012c091117e0094450411b80e6040408d42c984d60a1c14a4133845604ca132c00d16ed08c6080888e82bb181c57b40bb820a086c0ec8112812308c40b5834b00ba057411880bb02d60ff404881090cc2085456c8265083e0a041f9858b062a2c3c057850b0592131c27382ef050a21f42b2889485df00dc1b74265863e05ac132409182d60ff4048866115b20a8c177426590ca0c3c13242ef834200dc17783f311b20c3c47d42ef91e20c3c4884109884a10fa05dc15d046202ec2c5816b086e0bba05dc23102d60ff402e80bb0212109421f866115b20df2084c16b106e042442740bb8462017417b816b07fa10d433085cb0ca202ec56c8353061205ac21283fd01910bde0b583fd012219842e58ad901760a8c47842ef86c229a41b5830105ee0bfc17782d113a2296c5368a63005a196a18fc3fd054508c6118803506522c1c04c805d114a109442c83fd06b61354034423182ba0e6418f83f3071508860eb823104410e2e1fe805d071622921ccc3fd00ba2294212843f0cc22b641d8438b884a0e62084c42702110c7e1fe815d063e0e74212843f0cc2085419482810b1606e4057850b07150ca6194839c876322a42a48858865310941ad8328873b0174452431f87fa017418f88a486fb20742a48830863f109421f86610b960c7a122c095006d0576122815d00ba05ac1fe837d084a10fc335862107390df60b583fd11e6001c213826b06f90e76433830f10f50df61b08b448697187c2c3809086130a8c46b424586fa057207acb770a5203d20d7c517035d046e290811a82bb01741d88309048a0ff41b0843b0cc2159c47184d50b5a036c0ae89408613017421483fd06c20c24452424f86b6093a184c43b0cbe198456b8603049f154c18284eb0ae60c241a5839d049e12da1d8c05d06620ff401a8399904a0d6c22086610b9602ec42c438b90fe1594451438784560e1a1c4c28511250e1e1148914870309ac1368834819720a4065888284230a14108437d87fa05ac033437b87fa0dde1b082e705450dd614483ec86e71614300436f87da21521a3c361068b109c21d432f84d62072194c8a90b5a216200ac4ef00290c963f5816710510c7626a836105b217c42db42d987fa161c2c285bc856f134426a87fc853f134426a886484cb1a8c429426189d613bc4034091884e0242128c4eb10f508f6135826f11d5052e1b188ac80970d540a540418082012a019c4270065013e015804e82530a340944217847a0a7a0c8c551068904a6080812882c70fec1284095850e0a2443d408f87fe09bc16c406f850e0a24485405d86b60ca402e8163012a21c410b887a80bb058c192806f0c56023c1fe840107a6097c414851500ba1122047c3fd118101be192809500de023c1928163012a0a1c46a833f1181023e1928163012a01bc4608427011e13bc064866504d209b42ce888d1066140428b826482c70ca404a816310e20644315831d117d06463f582b711262384266416386520254197819102c621e20c8c7e1056e162c4358667050a08a412b831510e60644221881f0cd60fcc310826110d10cbe1948095065e0d1a189c28706250d1e14383fd067e2b44432866b0c420c3a19fc4d108f10cbe1948095056e0ff41978427011e19ac310830f099a215a197c427088219ac31086650b3a1f9413084ef01921f8c280826d099e1f4c20f8848865321b4192c0951142109c1fe84410cca16740a58858863f2094065887e863b109c13780c88627135c23c430f850e0fb217ec7f701761f520a5c4ef02950b0606a891a829713542804095829605ac01a87eb0fc2025416087f2812b05ac3f58095160e1fd404c87df05f7) (ReplayFast.packedGroup 6 0x4ac0928a19146e0ef41e382648007054400781c7007e03c4001804f010e0064005405b817e022c48e400b85a2002c52782bb12aa0e44241404f801e071c01f80190019012644481310456047c4f34019911208ac453400d95522a9c17289de80172aa455382df153d000e0078119011a0ef4078800f038e00fc0a88003001a14b4148811d0a820f1c0228193031a031c0058113003202d2005c52d0522047410e8259009225540ad80f5001602d2024ca4f139e28ac537804f149101160d88105043601240ec830300e2044a006c8b3011a0ef408e846f022a28dc4e381311455000e0a8803f023a03c40078143000602140cc800d052214b402d80ba801b0b440e3811d027a199c29582570a9e2e44006895502b62c540aa8aa7024e28fa006ca6714d60b7c52c400382860b440a8803f023a03c4022852d00b6153c1e8838f0726000c0c98495001a0412001c1b1027e000c228811705c20d440f2891e808b0b4400781c7007e04740a9830b0a56153c0bb81b1092a01145c28155024105de10180c68287054400781c7007e0474078814302bb14b4273854f03e604641e381f10a39050e0a188b282a303c40cb819f0352054411b800f038e00fc0ae836a82e729ac4e782dd14c1057608e82d1077a024e2378115146628c44e38a4102ee1204049415591660d7c45e41518a9608dc0d48197001e071c01f811d01e2054408c81530a56000444c88bd06a22a5c4f38ac1041e0b7451f83ad1579054e2378115147e290417289c682a308dc0a1c3bd027b11bc08a8a448253241449e81b30515047e499835f125904664a2890712860c5c49640f1801e138a06cc26d020502fe114822b122d01662158058815310b409485210202057204ec1b3107d00c60d980310162050c25c834f0cb1003e00788a68117089c493407f850a09ac14a807f0c35003e007886280ff051406981d302a1003e007811f00fe027404580a907ee22f2054c1a50b4a2554444882f10ee226420a83d9015102764aa80f0811707d400788890456047c007882f05da16944aa82910312222430c861b036a17d41ec8877050e06cc2af84ef03a207340c280658a5a141a023c08b06ca031a007c00f007e047c20d80470a4e0bb43f885a511a621dc44c855309da01940d981eb04fe17a430c867700aa088c42485170112133c33684890a0202640bd834f03f2031c0e880b10279015e1ac834c80ab0a5c5ae82891225011e3f8800f007e106c08f887700aa222411981d7099609fc0d988d305d61a94585804680ab21dc46985c70e5e20bc2d282ed099606cc276842d05d6119c01886a50d521ab40ea8b0b0bf218840e6829700ae07740f081df0486026c04e8089034613dc4f689d5008a270a007c7f1078200fc20d83f5001e21dc44c888903a608940d98287023e16943f882ed02e61864307858b047e2652007c03f08360fd44448291119621dc143811f105e1fc401f82ed02320a5c111858b0a5a139c1e4808909f20ebc27481f3118a0fbc203836d01b2003c0588b7b0bee015410a8099017e106c19a81530672012419b82a0801f088c0d98287083605542fb8679039a061410d810504b2003c58780c7099e0d3c280415581b20db420385cb161608540a0809907060e1415881e70676133c244411991120a44465887703660a1c08f882f0fe2186430d85f5042a13bc0e681850a5a08e41e4821b118a0964203836d01b219a408c40479092145c267804703f1054e20d84d9060e0ae4158820882a317f42e5815502a607b40f783d9037606dc0f1411f8502013403f88bc821f06cc187886f091101fe03f8862808308a4020410b86be0dfa032c065113101fe03f84d5021d01fe186803f00fe0c3408f8151021501fe186803f023e05442c5811d07e60a04057807f0372142c185811508de25ac4b488891196231421583050806035c2d841518b16139c03f882e823f0594086410f8c9a234a085c955034a0802078cb2d11a501560d985f70bf2172c585861d02b206f40f282f4807f22f4453811f007e0154468403f807e229a020c2890b0500fe08f808f007e0104176887710c620bc44c84ed01e10106176828910ee218c41784ed09aa06cc04f8041097217a421685f5119607340c2810e81e306cc078804189aa054201fcb07073e18f406f803f0082042c58380990c7a0844032c28910ee218c44484ed04d606cc11280650c320a5a108c8dd05f623fa085c23f0112042c0c6844d0209080643185d1105d047e08f88a6838b020c011411f823e21dc18b88d082af0f3c1b5411f811e0d5418281c5122623dc13584d502ae2144205809f023e0c8a0abc4d5160e057c04c894b0b6e100c0ab41c5838a218c136840b013e1354264863910ee17cc2db41c590c609ac26a858b040220bc20f8b07073e2ba40e280af0132033c44488990a1619b411281d30935080641f841f160e0e7c574815f038a02bc04c80cf11fa243447f85810a16100c0e981ef06e613220d1c1a30fb507160b885af165e139a0c4c20d0531061e0d981c48293135c0a4854882cf135c2a4809f0293061c34d411b8bda1a4a047c7eb0fce046c2ae82b708120a8c34d856b011e1f7c3e9809f0991023e08d840905461a4c56b808f0fe2122c2ae82b702921024151869b0ad606241a78369058e0cf41e281668313))) (q (q (ReplayFast.packedGroup 6 0x22aa040c82b02d2228a033c169106501264548169106100fe04688a480730acc0618ab2801b009401c83f9001a0fd401f400d80720fec20081db00de10940338025001a00fe315863701010036024800d01ca04bc10b83c9013205ec01f88a2801b2094006883280930f2442f40398126076c033804900de109421f86610cd62b64310830f0071024e049804903b601bc212806707ee0fcc21f86610cd6172c310830f0d1d024e0ed804900de1094033843f0cd61884187809c8093076c42c804910ca09bc033828700de10941eb404983b6019c0498859050e01bc21283f30091024e43381db05e6019a01fc30f10de00fa048c3c110c101c61e7885a80bf10dc0ab405b822a28b2012c1db0049015605f87de80a301bc045802500a2109421b808700aa0b5c3f387f306ee1faa02ac437010e00d41f9805b050e1fac3fa80550fbd01460b58437010e0244450402580de022c012805f0102014202fc051017202ea028c1090cc219ac56c86210bca216401cc95911510096037808b01c200941cd851704fe109406c805300be084c0eb8235035e133c26c84db01de03341b883c700a2130c0c7810506320e4456e8039050601c425e82a509d2024c44f40cd854e0334143804881b31f4c3fa80d90fcd017e21280f5050e05fc419805f1045016e407805b102d02ce1758938804b107c07085171092133c13f806f011602e401281d7046a07e40bd80cd021e217c0598866819b228c05988aa804b022c066802501f203a2066c425019903a621280f101ea03a411481cb099903d6447805f115503c6080823101d3215c006889c81c309fc04583f307ee145c2c58053057a133c3f587e70fbe08bc3e940cd8fce1f7c3f6828702c5004e46a8013118d031600a8866817f00cc3f940b581320522046c169105902061ff8401106101261eb8049065d01be037808b011a229445d828707fa02d404088cd09a20cfc15181690d3620b42f785e7040e2182040c63d105a05a40408860816b014c3f7408d80de023404540b387f60bca046c8a5003e00f4416406f8116023405a80b300de0edc05d880b0bc902ee1ff83fb118d01be13f85170426133c037408d8116023405980b587820172059c4370782021a046c08d1152109c053c35b129a2162046c08d104a029c450808110b1029e046882508020fdc04ec2f3115502361e0808c81270ecc1b18827116e10a4024408d803e0172045c86900e70234033809310da05a440f863710a6108c438406781160234033887904fe0c541dc80e910da214c43d887510d6236c1f8807280cf029c04e886d10f2207c429810d10e20fdc033887a814f023431e887881430ffc4ac836305cd024e436887902d2024a04ec40107f620f2049c63d103d023643487e10126027401a808c813b014c1fb803510da207c43d80950339024e02984370126021c23a886d10f621cc42980950852058a049c053086e021c1fb808d90f2022e0198852810f007c4ab406f86b613bc1d9405b8ff20a3c02ac42909da1354165404f8802251a024c16902fd011621d80e10cc900fe13583a6807b09b40b484010057109c1ad80c8801b09ac081400b87fe202c5984001914e222400788d10002002c006804d08be096412b80cf00560894115803d11ba1fec035853111da0aac477403d8456000422f80cf009a095c12c814f041a09a418684d3007a018c34d85ef007e000c131866d028e05f40b68559014100fe1158581100a14c4155890e807b08ac462806b0fe1000e0d984d30aa2000a015c20d04d20a5c30d887710c6134c0d98194801b002c1068269002e0034269802a8007000c0ee8191040900ae2d2855110ee20bc0d9840d064e0644001400d841a09a414b861b09a605e404e819480170834134829b0c362b64031800b10c600341158539121a01ac402400d90c602cc43b400b84d2083414d861b0b4a002c0f488390a6620fa005c20d10c605e4059883e800715442ef81e108c206fa000c001001e000c48f891d1246003432640038002003c2c9803f09c6071c4dc89b7001608ac46f8933120a24fc49e800304e215240d9828f0235002e00781c7001623a44a48933047a24240378055036600660ca861a8017003c0e388d104ea10242b1869f0c420154453400391be04a44994001807e000c06080c3001e138c0e380010356066c262805b0a5a00640824001801e071c271803f023a000c06080c30002067c0c9805b052214b40278119077a0112000c00f038e138c01f811d00060304061803d0362016c148852d031a063c000800b0092013c08c8541078e00ac4aa8131025a029c07a89c08057273c5248a6b14de00ac24e846a8093016c0ae82d1163201240b9400b838e002a02dc05b0116293a01ec00f09c6071c01f811d000603040618197046e021c11181c7077a00f40aa83b71582279c1d582e31565021e0a98092800700fc04388bd001e2344268800301e206ac26281ad058e0d7c1b58049154d022e08e805b13be04ac0928a19146e2e140668114810f000c01f80f1001e06ac0cd84c5035a071c043852d020a0dac00cc1190cae00644ef8aa705b62a8a043c00f038e00fc02d8a4e801b1344490400b801a002c01ec94511ca0b1c4a1892d081200f2001c15101e2000c0628311001e071c01f81190032002e08e89df149e) (ReplayFast.packedGroup 6 0xc44544021801a0084032807900ce012c1e382c701422162033c0670042029a034c00d0fcd019e032807911510196012800d0062019422f80cf0096229415588a28097012c40a406580621a84010843f0cc22b644548063114500f63e9803d0fc1017600687de80ab003402a405381da0b04028c0d301ae211a026c36d0195012e0b588a8806318c4012c00d00621f84006804b004a00c43f187e704d201743f784250fd60ff41b080c8809700d4006805d0062012c3f587ef0fce1f842128269009900d60068034809b0dec3f98b0701320c743ef404b808a1f8a024c2730921010e0b28132807f09a40264031823a014a015c4850085004e2768030801b00340098858804310944524013878200344528425001a004c0108421115100860098021001a0e7c5838099019e057c451803f079e227a009c00d00262282006c0210056004c42e80490122003442a8269084a012c4a988648097057c1cf8b0710be033c04c803f00e10126015804910ca003442a8269002621741fe818300ce1a72024c0210056004c42e815f073e2c1c42f80cf0132038c01fc3fd06ba0acc01f866108760f7c1ee82ac807f159c10a83e280570f040154039850e21e2015c3c90026097c01580210072014401f8049119a0c4c43a403f8026097c01f8353084a012a028c8bb11720f943358621061e21c201cc01304be00ac01080390092014421c806e80a3109c0098039004200ac12f8049119a16b445d40499176162c58385af01320d4c18284cf064618e42f9866d10e900e60158049002600e4212825f06c2012e2d6843b0cca16740258878809b0a143c64049807200fe0098021160e02642c585af099e109412f835300d100e6212801304be0084006888311720db401c88bf09260f3c0a54039873e162c06780af0a160e1410a803880570f24009802b04be00fc34e8587009100fe4ac803f06b6194c45f402b8026008412f802b00930cc42bf402b84be0cc432f866115ae180c01588b91192093c461402b8cca167433082151616197c56b839f160e0264067825f06b607241b683850a161124267866d04a21402014c9590d3a161c1ff804880270084318824700260084026825704b218c4035800d017600ac42a886510be143403180290d3a215c2c3853107ca2182015c02100d618c405d8013009a099c03b802b10f1004e010863100d60034009885510ca217c213801586b6124a009c021002601ac31880bb009a096c12b825908be037c06780ad01560144058806512b2020434c8643002a143403983dd070901ce010806b0c6202ec2d48958802b00540454065918e21e4213835b050e090418d85fa80a30034028834f00ca256434e858700e6020600a887280cb222c4638879084e0a1c27781b31686197c33585f50c42073417a8185044a019444d4073884e2d0a009c04d04b6117c06f80ad0c6202ac035801280a3025c0e280c680270034009885510ce219442f802383ee122a009c427002602c404a802312b21a4c56b80510af2015e277825080a3031443d402391aa061c43c4013884e011c04b82c70046020c063834f00262564349869d15ae161c5a188c90d4e21ca009c01310f100fe4ac88d480430144213802100e61004006835b088219842e583c9055d0086028842706b6008405880e310da13bc1e488a31686197c30183c100ae00fa039c82500a3014402f816907920202033c587068d0146039805100cd01ce21b8017001a0d6c03983c9011a20aa010c3c90041020615380e500cf0364568405f807a022a010c05f00ce00844128859026e2282033c05f00421a5c070800d01662154086888280bf10dc00b80210ce20d8434b83450ce2135404086970cc2159c02f830501b6042c04c81ff058d008601080bf001a0aa443f80670b9619840244021817e0aa40108049884e15fa010c00d00e602fc4128081086e005c01086610cca172c10a8ad90b3a02744ac80990092011c20d82c706c621b42778501099e0f042c5803f05720db42858462817f02fc06682a701c30384072cad10cc219ac2e58621093e217c187887281c320ac06c83e5064220b41df882681b320743358621061e207a066c00d110a215406683e50642221c1df8880819b19ac310830f011502fe040835b086e005c0068073011b09c40b483c1079e00fc163842506da2d0c32f866b0bea1924310881f05862d7427781b3050e0e8c1d08223044a073407d851f05e20232010c35b004102ce0068820813b20940a0808080cf209424f88a280430f0421380210886197c330866b15ae172c3108067013a209424f8903016624d204ec0950139019e05f802180ce0aa4455802110d902fe066808a80cf05a415380670042207a039c07310fd0276134829a80e705a441040398cc215fa006c03908020fec1fe8073013a007c00680730069027602987dd01722062039c03907f22ba4028c3fb08020f244154039807201160ed80508073011400680b90bce18dc31e84e3079e0f0416380eb00e600e445f88bb01271094050403981320d7401c854909ae0b6434e4039918e135401c40738ce62164432837710b901be45288bb06ee2332022c00d0126076c037842500e610dc00b83cf058e0d8c0508049008a0fdc3384093801a019c0ed807300de1094162408d911e05a4411406780ce)) (q (ReplayFast.packedGroup 6 0x27da00ec87f10b200040a7801300320474079800d0736154c00e805909d601941b383cb00a602045108457144d0076009887f001a02a4447842d10b209dc0a780010b22051415781750b92142c23482570aa6216411b886d051e06cc2768082800b006c0068027029e004c00c800104da05941cb805b0b96186c002885510fa0dd4036888c800b00042c8840700260e5c2e6864315f2142c23485c50b9e16742f7836d05f209b40b28023099e08ac20a804301ba0934125828701fa03fc016804902de214c0e1809b017a00142d1807b003a13fc274825d0129009e0098025072e165434f80271116166442a4027802605942038415009a00e2012c01310b221fc2d388a88047101c0a78013000210442c88471161e142c1338af90c8e16541cb838d02b2216404c809f00ca0d9c15a80a480370f14000401380020f34011800100360d9c1e283cb00260094013807f00a203cc40084ed00aa0d240408a26804f008c4548023004a1f64009800107961fe427580810ab5009601180010776204c1e2881106da006c02e845f0c622024067827b1151008e00987df0002122c3528ad9004a1f8c02e87d30b32008a012c48b0d4a2b6427585710002006c1b383c507961fb404084f700c62b142c887f2804701fc3f9401b80e2000200cc00d01aa035c41040178aa22b6429a84a480271fd401e84310b1e029401f400390e2000400988c109da228442e88290702000c45f8073004a00fc03282ce800706cc276828f02f204d4001840d027207ec03584fd00de00bc24085b880272304000841311422174217826b09da0a3c2bc80130d5a02240428621007e028c17a822b11050046202802f0a0a00aa007c3bb00010036451885f00222324073800d110a00dc115800e8007134c14481b30032065400186a507c2041a008c87309de217c451803700da22542c78431001a22141e580a5117201a400888c700fa0f3441580790fd90036451800d10e5005605284e2801b217c03f88c7006e0054464800d1056104c00f827d02c202d445c4015806e163c218885f00fe231c05280151172059c4154015806e00544648431082609f40b080c308a9005642f80151056007c32788b8802b01fc006c00d0526231a007c3cd0fd900360b287ed079a00da005c069093100060068067001e006c00680150002002c20282870052134c47c8957002a0a1c000800b080a0f0c01180168003007c000400b806e003c00d800d000202e4014800b12ae008e01380228017002c00080b900ed020e56b85f504a6183a03ec21900f901ee168807a803b0b8c00e408186b2007202dc16500b5014602880ec80f3059403c407f839e003a001c279000501e6114807e80ef09bc14d861b15b2008c2cc802880e71644007406986be0072029c2c30039014608e805080670c0c019801c808f0acc00e403589a60062013c0150366003c00d800b00d20c5c013855b03f600d405883590132011c00ec89f00e622dc00e82c7079a014c3f4407390b60b1c5964071879a00fa02dc10104520fa2029c58f079a01b41dd85ff00b501460298051108101be269820b0ac501ae206816511f1006614381b300320bd2034c4ef0029019e033800f0035019e00a8317006901964148165114101860938131138d00960e7802480bf02dc22b811080bb190400f803e80af134c13c8285045211f202ac4110b221152022c3050089013e14f885d09a622fa025c26f08f9011620181fc8017002c106400f8016003a01fc00b011d00f600587f0806f002c4624035801622f2019c359022d00c6209814c8053002c4314025879a0002011c00b105d000600580008043069c42b401d801622ca00dc00b11a100560058876801b229c005c015003605a40b5800d0fa600940068015003605ac00f87e3002a006c0b5800d003a008400587ef0fbe008c3f683b5058e0d5c32a402380360084011800a80430054018800d003605ac3f9400b801a005400d816b00150076012800d002a006c0b5843712ae007c018845f0fc6033c01987de803721640148065006a0052005c00b0fe90056005801510f610a400687e1011621b4134822b0316002c02b40158036005412a401b8016006c06288d48037002c006801d1066100400d401d8016109c00e88c9001a011444687f5050222ac02b824506b618742ce8248803b0034022800b111a1fd41a0866b0c420914455401b808a002c3fa888d1156025420a401585aa1aaa005c00b002a10dc0068087004900560068015003605ac3f1401b802a21fa005c0150116006c0068045003a002c445401d802a022c00d800d008a0a1c42a835b00be09ac2138821168a01e41fd888480370054006804510fd005600d811d002a10dc4ab801b003a013c068401d8036007400a882480370054006803d00d1005600a802102d6009402e800d00621fcc22f80cf04d2134c4ac869f0c4200fc3f280330fde0ba4274801a806700343f982ab01261fb41e382c68043005402a804b00660edc010842707fe06841a180368043012c00a802100a900ce0258055030200cc42f40558096157402a404b802a019c03c804b00c219ac3108039006d019e00a804b045600c405d82d28097003401887f280430ffc115883b0211005601083b7001a019c018804b084e0054451406780ca01a40c088a280cb) (ReplayFast.packedGroup 5 0x6c001800f114a00140078003000200341e58009119a1014003800f000600244668861002600040368057112d001e007800310c209ac0098007119e00441158887003e21d400588ba8023003c001886104d60a5c30d8ad908961524443801f1175001600a8011000a003c0018013000200344308887080e01e420a889700da001a00ac005001e000c0d08011002601fc430806b11990046001800f10590026007807f00110016001800f1149000e1cd80050022000c00a800911520e6c004888b10ca005c091801280130004009811d0b2219d43188b0712020e7c0b8803b018603040048b130a8600ca00bc01700020e6c009811d11aa10c42c7806d0796029408a889b00be013c271810100a628f200bc0010b2219d4318807d120216bc00688c10a16133c1b683cb008e01a402240158736004c08e8001104a20c4410822b002a20cc036801b022a208c07980190202008a00ac8250026208411580e71039000e00880050026000c40e882109a603dc01040038aba0044009801507d6005c027801d0ae20a242168003081216d4025822b10d1007600880150026007442a83790043006c006401d8026000400d800d080a0de402b888d00da21f200bc0150002104c009836707ce005c4468867045600d443d4017802a0a242ae83eb0026005c42a822b0955005e00083cb09a6005404084c0802b00042ae8025078a0032008c005000201fc0088859104a22a4209801f0baa09e445080c307ce22ac21685b510d9004603f81db000a000411d801503ae01b400e826f0042207441984d3051210b440f81b3020e12e43528b0b15b2005c131856300222d6a010c07f0002007c05c803104fa1754027800d019e02641b684050ad21a6434d86430bde0e141c1850b03f205ec0e0885d0796011a00ec83110ca235400f864f117d005611d807f0736004c08e8115002a20c444d801f0452040402784e3146d00561cd8013023a045411d807f00020054209801f0172175402784e3001a030c060840507ce236c1e1806100950056137839b023a045441182290202010451c858f10650016002807f002a004c0b2875700020f1400680d5071a016c2e5861b003a219444d837500da235200ec3a900ea008403688b4802b01fc42c88a9002a22ac21685990d262b5c083886c802b0e6c009811d0002163c036801b022a08c400680d5002a0f2c00680010862216445484d3014a138c4508395008e28ea00ac0010b1e10c442c88a909a600544ff4005829e0e6c009811d0002006c00680f30032009c002887f003a22ac03681150462223c11380238276)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18782 : (runProg 6 (evenMask 217) (s18782,get4 s18782 0) p18782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h56 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4968 u87 87) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1359,(R Z7188 u80 80),Z1359,Z1359⟩,(R u45 Z2333 45),Z3569⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5237 u15 15) u79 79),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1536 93),Z7523,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2526 49),Z3847⟩,⟨⟨Z522,(R Z5531 u87 87),Z522,Z522⟩,(R u108 Z1862 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4188⟩,⟨⟨(R Z907 u20 20),(R Z6332 u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,(R Z2157 u44 44),Z3258,(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5060 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1411,Z7257,Z1411,Z1411⟩,Z2381,Z3619⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5259 u15 15) u79 79) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7699,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2579 49),Z3880⟩,⟨⟨Z567,Z5645,Z567,Z567⟩,Z1947,Z3018,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6577,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R Z2210 u44 44),Z3339,Z4596⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5116 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1468 29),Z7383,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2459 u64 64),Z3708⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5284 u15 15) u79 79),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1763,Z7803,Z1763,Z1763⟩,(R (R Z2652 u20 20) u60 60),Z4082⟩,⟨⟨(R u108 Z606 108),(R Z5752 u96 96),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u39 Z1984 39),(R u124 (R u108 Z3090 108) 124),(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R Z1118 u24 24),Z6759,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u124 (R u108 Z2278 108) 124),Z3430,Z4672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5216 u15 15) u79 79) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1494 93),(R Z7456 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2507 113),Z3759⟩,⟨⟨Z491,(R (R Z5462 u86 86) u96 96),Z491,Z491⟩,Z1831,(R (R Z2783 u86 86) u120 120),(R Z4130 u86 86)⟩,⟨⟨(R Z721 u80 80),Z6194,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u56 Z2044 56),(R Z3181 u64 64),(R Z4426 u96 96)⟩,⟨⟨Z1311,Z6840,Z1311,Z1311⟩,(R u45 Z2305 45),Z3498,(R (R (R Z4923 u15 15) u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4980 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1369,(R Z7194 u80 80),Z1369,Z1369⟩,(R u45 Z2337 45),Z3581⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R Z5242 u15 15) u79 79),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u29 Z1557 29),Z7540,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2550 113),Z3856⟩,⟨⟨(R Z537 u15 15),(R Z5554 u87 87),(R Z537 u15 15),(R Z537 u15 15)⟩,(R u109 Z1906 109),Z2942,(R (R (R Z4198 u15 15) u79 79) u87 87)⟩,⟨⟨(R Z959 u20 20),Z6370,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u108 Z2166 108),Z3263,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5064 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1419,Z7285,Z1419,Z1419⟩,(R u45 Z2385 45),Z3642⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49),Z3884⟩,⟨⟨Z573,Z5673,Z573,Z573⟩,Z1951,(R u124 Z3029 124),(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z6654,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R u108 Z2220 108),Z3355,Z4603⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5158,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1472 29),(R Z7406 u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u108 Z2467 108),Z3716⟩,⟨⟨Z406,(R (R Z5297 u15 15) u79 79),Z406,Z406⟩,⟨(R Z1813 u103 103),Z7844,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2719 113),Z4088⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5809,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u39 Z1996 39),(R u124 Z3096 124),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z1165,(R Z6783 u80 80),Z1165,Z1165⟩,(R u124 (R u108 Z2284 108) 124),Z3451,Z4688⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5222 u15 15) u79 79) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1501 29),(R (R Z7467 u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2512 113),Z3763⟩,⟨⟨Z501,(R Z5476 u86 86),Z501,Z501⟩,(R u108 Z1846 108),Z2787,(R Z4148 u96 96)⟩,⟨⟨Z793,(R Z6289 u64 64),Z793,Z793⟩,(R u72 Z2074 72),Z3206,Z4435⟩,⟨⟨Z1323,Z6874,Z1323,Z1323⟩,(R u109 Z2315 109),Z3527,(R (R Z4927 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5005 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1383,Z7207,Z1383,Z1383⟩,(R u109 Z2358 109),Z3591⟩,⟨⟨(R u1 Z206 1),(R (R Z5248 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1592 93),(R Z7545 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2555 113),Z3868⟩,⟨⟨(R Z559 u79 79),(R Z5575 u87 87),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1934,(R u124 Z2973 124),(R (R Z4207 u15 15) u79 79)⟩,⟨⟨(R Z988 u87 87),Z6497,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u108 Z2177 108),(R u124 Z3302 124),Z4556⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5071 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1441 84),Z7315,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2411 109),Z3672⟩,⟨⟨Z300,(R (R Z5271 u15 15) u79 79),Z300,Z300⟩,⟨Z1712,Z7742,Z1712,Z1712⟩,(R u113 Z2612 113),Z4052⟩,⟨⟨Z582,(R Z5719 u96 96),Z582,Z582⟩,Z1969,(R u124 Z3035 124),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨(R u84 Z1039 84),Z6682,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2235,Z3375,Z4616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5186,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1476 29),(R (R Z7443 u64 64) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2475,Z3733⟩,⟨⟨Z469,(R (R Z5305 u15 15) u79 79),Z469,Z469⟩,Z1818,(R u56 Z2748 56),Z4114⟩,⟨⟨Z682,Z5993,Z682,Z682⟩,(R u39 Z2031 39),(R u45 (R u29 Z3115 29) 45),(R Z4342 u86 86)⟩,⟨⟨Z1254,(R (R Z6792 u64 64) u80 80),Z1254,Z1254⟩,(R u108 Z2290 108),Z3456,Z4732⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5226 u15 15) u79 79) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1505 29),(R Z7481 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2516 113),Z3799⟩,⟨⟨Z507,(R Z5497 u86 86),Z507,Z507⟩,Z1850,(R u39 Z2807 39),Z4156⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6312 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2115 109),Z3211,Z4451⟩,⟨⟨Z1342,Z7029,Z1342,Z1342⟩,(R u109 Z2321 109),Z3533,(R (R Z4932 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1407,Z7243,Z1407,Z1407⟩,(R u109 Z2362 109),Z3614⟩,⟨⟨Z247,(R (R Z5253 u15 15) u79 79),Z247,Z247⟩,⟨(R Z1629 u64 64),Z7625,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2575,Z3876⟩,⟨⟨(R Z563 u79 79),(R Z5599 u96 96),(R Z563 u79 79),(R Z563 u79 79)⟩,Z1940,(R u124 Z2988 124),(R (R (R Z4212 u15 15) u79 79) u96 96)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6537,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z2187,Z3320,Z4582⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5097 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u124 Z1449 124),(R Z7352 u64 64),(R u124 Z1449 124),(R u124 Z1449 124)⟩,Z2444,Z3679⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5278 u15 15) u79 79),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1759,(R Z7762 u64 64),Z1759,Z1759⟩,(R u113 Z2616 113),(R Z4062 u86 86)⟩,⟨⟨Z594,(R Z5737 u96 96),Z594,Z594⟩,Z1974,(R u124 (R u108 Z3084 108) 124),(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z1112,(R Z6687 u64 64),Z1112,Z1112⟩,(R u108 Z2272 108),Z3417,Z4656⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z5211 u15 15) u79 79) u86 86) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1485 93),(R Z7448 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2493 49),Z3739⟩,⟨⟨Z478,(R Z5437 u86 86),Z478,Z478⟩,Z1824,Z2768,Z4120⟩,⟨⟨Z696,Z6082,Z696,Z696⟩,(R u56 (R u39 Z2036 39) 56),(R u109 (R u93 Z3150 93) 109),(R Z4362 u86 86)⟩,⟨⟨(R u93 Z1292 93),Z6830,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2300 45),Z3488,(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z5233 u15 15) u79 79) u87 87),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1509 29),(R (R Z7488 u64 64) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2521 113),Z3827⟩,⟨⟨Z511,(R Z5508 u86 86),Z511,Z511⟩,Z1856,(R (R (R Z2838 u87 87) u103 103) u120 120),Z4168⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6318 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2145,(R Z3235 u64 64),(R Z4516 u96 96)⟩,⟨⟨Z1355,Z7178,Z1355,Z1355⟩,Z2329,Z3540,(R (R Z4955 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4972 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1360,(R Z7189 u80 80),Z1360,Z1360⟩,(R u45 Z2334 45),Z3570⟩,⟨⟨(R u72 Z172 72),(R (R Z5238 u15 15) u79 79),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1553,Z7525,Z1553,Z1553⟩,(R u49 Z2530 49),Z3850⟩,⟨⟨(R Z533 u15 15),(R (R Z5535 u87 87) u96 96),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1867,(R u49 Z2895 49),(R (R (R Z4194 u15 15) u79 79) u86 86)⟩,⟨⟨(R Z934 u86 86),(R (R Z6346 u64 64) u80 80),(R Z934 u86 86),(R Z934 u86 86)⟩,(R Z2158 u44 44),Z3259,(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5061 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1413,Z7259,Z1413,Z1413⟩,Z2382,Z3620⟩,⟨⟨(R u72 Z275 72),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2588 49),Z3881⟩,⟨⟨Z568,Z5646,Z568,Z568⟩,Z1948,(R Z3020 u60 60),(R (R Z4220 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z6582,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,(R Z2211 u44 44),Z3351,Z4598⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5129,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1469 29),Z7390,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5292 u15 15) u79 79),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u39 Z1770 39),Z7810,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u124 (R u84 Z2663 84) 124),Z4083⟩,⟨⟨Z618,Z5756,Z618,Z618⟩,(R u39 Z1987 39),(R u124 (R u108 Z3092 108) 124),(R Z4318 u86 86)⟩,⟨⟨(R Z1119 u24 24),Z6760,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u108 Z2279 108),Z3433,Z4676⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5217 u15 15) u79 79) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1496 93),(R (R Z7460 u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2509 113),Z3760⟩,⟨⟨Z496,(R (R Z5463 u86 86) u96 96),Z496,Z496⟩,Z1834,(R (R Z2784 u86 86) u120 120),Z4138⟩,⟨⟨Z722,Z6198,Z722,Z722⟩,(R u56 Z2047 56),(R Z3182 u64 64),(R Z4427 u96 96)⟩,⟨⟨Z1316,Z6848,Z1316,Z1316⟩,(R u45 Z2306 45),Z3503,(R (R Z4924 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4981,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1370,(R Z7196 u80 80),Z1370,Z1370⟩,(R u45 Z2338 45),Z3582⟩,⟨⟨(R u72 Z185 72),(R (R Z5245 u15 15) u79 79),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 Z1564 29),Z7542,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2551 113),Z3857⟩,⟨⟨Z541,(R Z5558 u87 87),Z541,Z541⟩,(R Z1920 u103 103),Z2946,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R Z960 u20 20),Z6371,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2171,(R u124 Z3291 124),(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5066 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1425,(R Z7302 u80 80),Z1425,Z1425⟩,(R u45 (R u39 Z2393 39) 45),Z3649⟩,⟨⟨(R u72 Z288 72),(R (R (R Z5267 u15 15) u79 79) u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7725,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2602 113),Z3885⟩,⟨⟨Z576,Z5701,Z576,Z576⟩,Z1961,(R u124 Z3031 124),(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z6674,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,(R u108 Z2223 108),Z3357,Z4604⟩⟩,⟨⟨⟨Z88,Z5159,Z88,Z88⟩,⟨(R u29 Z1473 29),(R (R Z7410 u64 64) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2469,Z3718⟩,⟨⟨(R u1 Z408 1),(R (R Z5298 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1814 u103 103),(R Z7845 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2720 113),Z4094⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5846,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u39 Z1998 39),(R u124 (R u108 Z3097 108) 124),(R (R Z4328 u86 86) u96 96)⟩,⟨⟨Z1167,(R Z6784 u80 80),Z1167,Z1167⟩,(R u124 (R u108 Z2285 108) 124),Z3452,Z4692⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5223 u15 15) u79 79) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1502 29),(R Z7474 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2513 113),Z3764⟩,⟨⟨Z502,(R Z5479 u86 86),Z502,Z502⟩,Z1847,(R u56 (R u39 Z2795 39) 56),Z4150⟩,⟨⟨Z796,(R Z6291 u64 64),Z796,Z796⟩,(R (R Z2077 u103 103) u120 120),Z3207,Z4442⟩,⟨⟨Z1327,Z6876,Z1327,Z1327⟩,(R u109 Z2316 109),Z3528,(R (R Z4928 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5006 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1394,Z7238,Z1394,Z1394⟩,(R u109 Z2359 109),Z3594⟩,⟨⟨(R u65 Z226 65),(R (R Z5249 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1618,Z7559,Z1618,Z1618⟩,(R u113 Z2556 113),Z3873⟩,⟨⟨(R Z560 u79 79),(R Z5580 u87 87),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1935,(R u124 Z2983 124),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6514,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u108 Z2178 108),(R (R Z3314 u96 96) u120 120),Z4563⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5072 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1442,Z7327,Z1442,Z1442⟩,(R u109 Z2420 109),Z3674⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5272 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1723,Z7743,Z1723,Z1723⟩,(R u113 Z2613 113),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R Z588 u44 44),(R Z5720 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1971,Z3044,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨(R u29 Z1044 29),Z6683,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2241,Z3376,Z4651⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5208 u15 15) u79 79) u86 86) u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1477 29),(R Z7444 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u108 Z2478 108),Z3735⟩,⟨⟨Z471,(R (R Z5306 u15 15) u79 79),Z471,Z471⟩,Z1819,(R u56 Z2749 56),Z4116⟩,⟨⟨Z692,Z6010,Z692,Z692⟩,(R u39 Z2032 39),(R u45 (R u29 Z3121 29) 45),(R Z4346 u86 86)⟩,⟨⟨(R u29 Z1255 29),Z6798,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2297 45),Z3458,(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5228 u15 15) u79 79) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1506 29),(R (R Z7482 u64 64) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2517 113),Z3800⟩,⟨⟨Z508,(R Z5498 u86 86),Z508,Z508⟩,(R u108 Z1852 108),(R (R Z2834 u103 103) u120 120),Z4162⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6313 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2122 109),(R Z3232 u64 64),Z4462⟩,⟨⟨Z1351,Z7087,Z1351,Z1351⟩,(R u109 Z2324 109),Z3534,(R (R Z4935 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5027,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1408,Z7248,Z1408,Z1408⟩,(R u109 Z2363 109),Z3615⟩,⟨⟨Z255,(R (R Z5256 u15 15) u79 79),Z255,Z255⟩,⟨(R (R Z1630 u24 24) u64 64),Z7688,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u49 Z2576 49),Z3877⟩,⟨⟨(R Z564 u79 79),(R Z5601 u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1943,Z2991,(R (R Z4215 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6550,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2189,Z3333,Z4584⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5100 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z7357,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R (R Z2456 u44 44) u64 64),Z3680⟩,⟨⟨(R u72 Z383 72),(R (R Z5279 u15 15) u79 79),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1760,Z7770,Z1760,Z1760⟩,(R u113 Z2617 113),(R Z4064 u86 86)⟩,⟨⟨(R u108 Z595 108),(R Z5742 u96 96),(R u108 Z595 108),(R u108 Z595 108)⟩,Z1975,(R u124 (R u108 Z3086 108) 124),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨Z1114,Z6754,Z1114,Z1114⟩,(R u124 (R u108 Z2274 108) 124),Z3422,Z4666⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5212 u15 15) u79 79) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1486 93),(R (R Z7452 u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2497 49),Z3741⟩,⟨⟨Z483,(R Z5441 u86 86),Z483,Z483⟩,Z1825,Z2777,(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R Z718 u80 80),Z6150,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u56 (R u39 Z2038 39) 56),(R u109 (R u93 Z3151 93) 109),(R Z4364 u86 86)⟩,⟨⟨Z1307,Z6831,Z1307,Z1307⟩,(R u45 Z2301 45),Z3489,Z4911⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z5234 u15 15) u79 79) u87 87),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1510 29),Z7493,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2522,Z3829⟩,⟨⟨Z512,(R Z5515 u87 87),Z512,Z512⟩,(R u108 Z1858 108),(R u56 Z2846 56),Z4170⟩,⟨⟨Z883,(R Z6320 u80 80),Z883,Z883⟩,Z2146,Z3237,(R Z4519 u96 96)⟩,⟨⟨Z1356,Z7179,Z1356,Z1356⟩,(R u45 Z2330 45),Z3542,(R Z4961 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4974 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1362,(R Z7192 u80 80),Z1362,Z1362⟩,(R u45 Z2335 45),Z3575⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z5240 u15 15) u79 79),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u29 Z1554 29),Z7531,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2531 49),Z3854⟩,⟨⟨(R Z534 u15 15),(R (R Z5537 u87 87) u96 96),(R Z534 u15 15),(R Z534 u15 15)⟩,(R u45 (R u39 Z1873 39) 45),(R u49 Z2902 49),(R (R (R Z4195 u15 15) u79 79) u86 86)⟩,⟨⟨Z936,(R (R Z6348 u64 64) u80 80),Z936,Z936⟩,(R Z2159 u44 44),Z3260,(R Z4530 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5062 u15 15) u79 79) u96 96),Z35,Z35⟩,⟨Z1414,Z7266,Z1414,Z1414⟩,(R u45 Z2383 45),Z3633⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7704 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2589 49),Z3882⟩,⟨⟨Z570,(R Z5654 u96 96),Z570,Z570⟩,Z1949,(R Z3021 u60 60),(R (R Z4226 u15 15) u79 79)⟩,⟨⟨(R u84 Z1030 84),(R Z6597 u64 64),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R Z2212 u44 44),Z3352,Z4599⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5139 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1470 29),(R Z7391 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2461 u44 44) u64 64),Z3712⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5293 u15 15) u79 79),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1789,(R Z7814 u64 64),Z1789,Z1789⟩,(R u124 (R u84 Z2674 84) 124),Z4086⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5781,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u39 Z1990 39),(R u124 (R u108 Z3094 108) 124),(R Z4319 u86 86)⟩,⟨⟨(R Z1121 u24 24),Z6771,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u124 (R u108 Z2280 108) 124),Z3434,Z4686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5220 u15 15) u79 79) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1499 93),(R Z7462 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2510 113),Z3761⟩,⟨⟨Z497,(R Z5468 u86 86),Z497,Z497⟩,Z1837,(R Z2785 u86 86),(R Z4146 u96 96)⟩,⟨⟨Z789,Z6214,Z789,Z789⟩,(R u72 Z2069 72),Z3183,Z4430⟩,⟨⟨Z1321,Z6857,Z1321,Z1321⟩,(R u45 Z2312 45),Z3505,(R (R Z4925 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,(R Z7197 u80 80),Z1375,Z1375⟩,(R u45 Z2339 45),Z3585⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R Z5246 u15 15) u79 79),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u29 Z1566 29),Z7543,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2553 113),Z3861⟩,⟨⟨Z546,(R Z5567 u87 87),Z546,Z546⟩,Z1924,Z2965,(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R u84 Z970 84),Z6382,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u108 Z2173 108),Z3293,(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5067 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7306 u64 64) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u45 Z2394 45),Z3651⟩,⟨⟨Z291,(R (R Z5268 u15 15) u79 79),Z291,Z291⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2603 113),Z3886⟩,⟨⟨Z577,(R Z5712 u96 96),Z577,Z577⟩,Z1963,(R u124 Z3032 124),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z6678,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u108 Z2224 108),Z3359,Z4614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5163,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1474 29),(R (R Z7422 u64 64) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u108 Z2472 108),Z3719⟩,⟨⟨(R u65 Z434 65),(R (R Z5301 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1815,Z7846,Z1815,Z1815⟩,Z2731,Z4098⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5935,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u39 Z2002 39),(R u124 (R u108 Z3098 108) 124),(R Z4334 u86 86)⟩,⟨⟨(R Z1170 u24 24),(R Z6787 u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u124 (R u108 Z2287 108) 124),Z3454,Z4702⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5224 u15 15) u79 79) u87 87) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1503 29),(R (R Z7478 u64 64) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2514 113),Z3793⟩,⟨⟨Z504,(R Z5489 u86 86),Z504,Z504⟩,Z1848,(R u56 Z2796 56),Z4152⟩,⟨⟨(R (R Z799 u8 8) u15 15),(R Z6309 u80 80),(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,(R u45 Z2084 45),Z3208,Z4448⟩,⟨⟨Z1328,Z6878,Z1328,Z1328⟩,(R u109 Z2317 109),Z3530,(R (R Z4930 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5010 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1396,Z7239,Z1396,Z1396⟩,(R u109 Z2360 109),Z3596⟩,⟨⟨(R u65 Z227 65),(R (R Z5251 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1627 u24 24),Z7588,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u113 Z2557 113),Z3874⟩,⟨⟨(R Z561 u79 79),Z5589,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1936,(R u124 Z2984 124),(R (R (R Z4210 u15 15) u79 79) u96 96)⟩,⟨⟨(R u84 Z1019 84),(R Z6531 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2180,Z3317,Z4564⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5093 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u124 Z1443 124),Z7345,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R Z2433 u79 79) u103 103),Z3675⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R (R Z5275 u15 15) u79 79),(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨Z1735,Z7760,Z1735,Z1735⟩,(R u113 Z2614 113),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨(R Z591 u44 44),(R Z5732 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1972,(R u124 Z3080 124),(R (R Z4236 u15 15) u79 79)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6684,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u108 Z2270 108),Z3382,Z4652⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5209 u15 15) u79 79) u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1483 29),(R Z7445 u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2485 u80 80),Z3737⟩,⟨⟨Z472,(R (R Z5312 u15 15) u79 79),Z472,Z472⟩,Z1821,(R u56 Z2750 56),Z4118⟩,⟨⟨Z694,Z6046,Z694,Z694⟩,(R u56 (R u39 Z2033 39) 56),(R u109 (R u93 Z3141 93) 109),(R Z4350 u86 86)⟩,⟨⟨(R u29 Z1260 29),Z6802,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u45 Z2298 45),Z3471,(R Z4907 u87 87)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5229 u15 15) u79 79) u87 87),Z139,Z139⟩,⟨(R u29 Z1507 29),(R (R Z7485 u64 64) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨Z509,(R Z5501 u86 86),Z509,Z509⟩,(R u108 Z1853 108),(R (R (R Z2836 u87 87) u103 103) u120 120),Z4164⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6314 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2133,(R Z3233 u64 64),Z4506⟩,⟨⟨Z1353,Z7165,Z1353,Z1353⟩,(R u109 Z2326 109),Z3536,(R (R Z4936 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5058 u15 15) u79 79) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1409,Z7249,Z1409,Z1409⟩,(R u109 Z2364 109),Z3617⟩,⟨⟨Z264,(R (R Z5257 u15 15) u79 79),Z264,Z264⟩,⟨(R (R Z1631 u24 24) u64 64),Z7691,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u49 Z2577 49),Z3878⟩,⟨⟨Z565,(R Z5603 u96 96),Z565,Z565⟩,Z1945,Z2997,(R (R Z4216 u15 15) u79 79)⟩,⟨⟨(R u84 Z1025 84),Z6552,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2203,Z3335,Z4594⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5108 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u124 Z1455 124),Z7365,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R Z2457 u44 44),Z3684⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5280 u15 15) u79 79),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1761,Z7771,Z1761,Z1761⟩,Z2626,Z4070⟩,⟨⟨(R u108 Z600 108),(R Z5745 u96 96),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1976,(R u124 Z3087 124),(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R Z1116 u24 24),Z6755,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u124 (R u108 Z2276 108) 124),Z3427,Z4668⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5213 u15 15) u79 79) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1488 93),(R Z7453 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2502 49),Z3756⟩,⟨⟨Z485,(R Z5449 u86 86),Z485,Z485⟩,Z1828,(R Z2781 u120 120),(R (R Z4123 u15 15) u79 79)⟩,⟨⟨(R Z719 u80 80),(R Z6173 u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z2041,Z3158,(R (R Z4380 u87 87) u96 96)⟩,⟨⟨Z1309,Z6833,Z1309,Z1309⟩,(R u45 Z2302 45),Z3491,Z4912⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5235 u15 15) u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1532 93),Z7514,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2524 49),Z3830⟩,⟨⟨Z516,(R Z5516 u87 87),Z516,Z516⟩,(R u108 Z1859 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4182⟩,⟨⟨Z900,(R Z6328 u80 80),Z900,Z900⟩,Z2154,Z3245,(R Z4520 u96 96)⟩,⟨⟨Z1357,Z7180,Z1357,Z1357⟩,(R u45 Z2331 45),Z3564,(R Z4964 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4978 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1368,(R Z7193 u80 80),Z1368,Z1368⟩,(R u45 Z2336 45),Z3578⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z5241 u15 15) u79 79),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u29 Z1555 29),Z7533,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2532 49),Z3855⟩,⟨⟨Z536,(R Z5546 u87 87),Z536,Z536⟩,(R u109 Z1905 109),(R u113 Z2921 113),(R (R (R Z4196 u15 15) u79 79) u86 86)⟩,⟨⟨Z954,Z6369,Z954,Z954⟩,Z2161,Z3261,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5063 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1416,Z7268,Z1416,Z1416⟩,(R u45 (R u39 Z2384 39) 45),Z3641⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5263 u15 15) u79 79) u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7707,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2590 49),Z3883⟩,⟨⟨Z571,(R Z5658 u96 96),Z571,Z571⟩,Z1950,(R Z3023 u60 60),(R (R Z4227 u15 15) u79 79)⟩,⟨⟨(R u84 Z1031 84),Z6610,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u108 Z2217 108),Z3353,Z4602⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5141 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1471 29),(R Z7403 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u108 Z2466 108),Z3715⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5296 u15 15) u79 79),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1812 u103 103),Z7835,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2708 113),Z4087⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5800,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u39 Z1995 39),(R u124 (R u108 Z3095 108) 124),(R Z4323 u86 86)⟩,⟨⟨Z1160,Z6774,Z1160,Z1160⟩,(R u124 (R u108 Z2282 108) 124),Z3437,Z4687⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5221 u15 15) u79 79) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1500,(R Z7463 u80 80),Z1500,Z1500⟩,(R u113 Z2511 113),Z3762⟩,⟨⟨Z498,(R Z5475 u86 86),Z498,Z498⟩,Z1845,(R (R Z2786 u86 86) u120 120),(R Z4147 u96 96)⟩,⟨⟨Z790,Z6274,Z790,Z790⟩,(R u72 Z2071 72),Z3205,Z4434⟩,⟨⟨Z1322,Z6858,Z1322,Z1322⟩,(R u109 Z2313 109),Z3506,(R (R (R Z4926 u15 15) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5003 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1380,(R Z7199 u80 80),Z1380,Z1380⟩,(R u109 Z2357 109),Z3589⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1568 29),Z7544,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2554 113),Z3866⟩,⟨⟨Z548,(R Z5572 u87 87),Z548,Z548⟩,Z1925,(R Z2970 u60 60),(R (R Z4204 u15 15) u79 79)⟩,⟨⟨(R u84 Z971 84),Z6430,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u108 Z2176 108),(R u124 Z3296 124),(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5068 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1439 u20 20) u60 60),Z7312,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u45 (R u39 Z2396 39) 45),Z3671⟩,⟨⟨(R Z298 u86 86),(R (R Z5270 u15 15) u79 79),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2604 113),Z4050⟩,⟨⟨Z579,(R Z5718 u96 96),Z579,Z579⟩,Z1966,(R u124 Z3034 124),(R (R Z4233 u15 15) u79 79)⟩,⟨⟨(R u84 Z1035 84),Z6681,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u108 Z2225 108),Z3373,Z4615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5181,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1475 29),(R Z7439 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u108 Z2473 108),Z3722⟩,⟨⟨Z459,(R (R Z5302 u15 15) u79 79),Z459,Z459⟩,⟨(R Z1817 u103 103),(R Z7848 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2734,Z4104⟩,⟨⟨Z671,Z5989,Z671,Z671⟩,Z2030,(R u124 Z3100 124),(R Z4336 u86 86)⟩,⟨⟨(R Z1172 u24 24),(R Z6788 u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u124 (R u108 Z2288 108) 124),Z3455,Z4703⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5225 u15 15) u79 79) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1504 29),(R Z7480 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2515 113),Z3794⟩,⟨⟨Z506,(R Z5494 u86 86),Z506,Z506⟩,(R u108 Z1849 108),(R u56 (R u39 Z2797 39) 56),Z4155⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6310 u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2110 109),Z3209,Z4450⟩,⟨⟨Z1330,Z6951,Z1330,Z1330⟩,(R u109 Z2319 109),Z3531,(R (R Z4931 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5011 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1406,Z7240,Z1406,Z1406⟩,(R u109 Z2361 109),Z3613⟩,⟨⟨Z244,(R (R Z5252 u15 15) u79 79),Z244,Z244⟩,⟨(R (R Z1628 u24 24) u64 64),Z7607,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2558 113),Z3875⟩,⟨⟨Z562,Z5593,Z562,Z562⟩,Z1937,(R u124 Z2985 124),(R (R (R Z4211 u15 15) u79 79) u96 96)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6533,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2182,Z3319,Z4566⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5096 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z7348,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,Z2435,Z3677⟩,⟨⟨(R u72 Z380 72),(R (R Z5276 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1736,Z7761,Z1736,Z1736⟩,(R u113 Z2615 113),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z593,(R Z5736 u96 96),Z593,Z593⟩,Z1973,(R u124 (R u108 Z3081 108) 124),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z1101,(R Z6685 u64 64),Z1101,Z1101⟩,(R u124 (R u108 Z2271 108) 124),Z3413,Z4655⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5210 u15 15) u79 79) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1484 93),(R Z7447 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2492 49),Z3738⟩,⟨⟨Z475,(R (R Z5429 u86 86) u87 87),Z475,Z475⟩,Z1822,Z2754,Z4119⟩,⟨⟨Z695,Z6062,Z695,Z695⟩,(R u39 Z2035 39),(R u109 (R u93 Z3147 93) 109),(R Z4352 u86 86)⟩,⟨⟨(R u93 Z1281 93),Z6829,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2299 45),Z3472,Z4908⟩⟩,⟨⟨⟨Z141,(R (R (R Z5230 u15 15) u79 79) u87 87),Z141,Z141⟩,⟨(R u29 Z1508 29),(R (R Z7487 u64 64) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2519 113),Z3826⟩,⟨⟨Z510,(R Z5502 u86 86),Z510,Z510⟩,(R u108 Z1855 108),(R (R (R Z2837 u87 87) u103 103) u120 120),Z4167⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6316 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2136,(R Z3234 u64 64),Z4510⟩,⟨⟨Z1354,Z7177,Z1354,Z1354⟩,(R u109 Z2328 109),Z3538,(R (R Z4952 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5059 u15 15) u79 79) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1410,Z7251,Z1410,Z1410⟩,(R u109 Z2365 109),Z3618⟩,⟨⟨Z267,(R (R (R Z5258 u15 15) u79 79) u96 96),Z267,Z267⟩,⟨(R (R Z1632 u24 24) u64 64),Z7692,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u49 Z2578 49),Z3879⟩,⟨⟨Z566,Z5620,Z566,Z566⟩,Z1946,Z2999,(R (R Z4218 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z6569,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2209,Z3337,Z4595⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5110 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z7372,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R (R Z2458 u44 44) u64 64),Z3707⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5283 u15 15) u79 79),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1762,Z7789,Z1762,Z1762⟩,Z2628,(R Z4080 u96 96)⟩,⟨⟨(R u108 Z601 108),(R Z5746 u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u39 Z1983 39),(R u124 (R u108 Z3088 108) 124),(R (R Z4251 u15 15) u79 79)⟩,⟨⟨(R Z1117 u24 24),Z6756,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u108 Z2277 108),Z3428,Z4671⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5215 u15 15) u79 79) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1489 93),(R Z7455 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2506 113),Z3758⟩,⟨⟨Z486,(R (R Z5459 u86 86) u96 96),Z486,Z486⟩,Z1830,(R (R Z2782 u86 86) u120 120),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R Z720 u80 80),(R Z6174 u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u56 Z2042 56),(R Z3180 u64 64),(R Z4420 u87 87)⟩,⟨⟨Z1310,Z6834,Z1310,Z1310⟩,(R u45 Z2303 45),Z3493,(R (R (R Z4922 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z5236 u15 15) u79 79) u96 96),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1533 93),Z7522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2525 49),Z3842⟩,⟨⟨Z521,(R Z5527 u87 87),Z521,Z521⟩,(R u108 Z1861 108),(R u56 (R Z2863 u24 24) 56),Z4184⟩,⟨⟨(R Z906 u20 20),(R Z6330 u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2156,Z3246,(R Z4526 u96 96)⟩,⟨⟨Z1358,Z7183,Z1358,Z1358⟩,(R u45 Z2332 45),Z3566,(R Z4967 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18782 ok18782)
