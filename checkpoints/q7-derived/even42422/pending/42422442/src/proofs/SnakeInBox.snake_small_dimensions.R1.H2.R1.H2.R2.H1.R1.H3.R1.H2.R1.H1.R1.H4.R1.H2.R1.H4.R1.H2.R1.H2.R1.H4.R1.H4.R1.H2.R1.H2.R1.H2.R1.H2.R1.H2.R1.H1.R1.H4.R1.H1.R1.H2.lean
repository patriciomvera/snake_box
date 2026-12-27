import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s30795 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 8707908129171172032550) (lf 57349)) (node (lf 352291) (lf 9297870661063897497616) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 9298122895628379537484) (lf 15369543813) (lf 15369543813)) (node (lf 1843423) (lf 107761535320076) (lf 1843423) (lf 1843423))) (node (node (lf 13356032135) (lf 3539287) (lf 9076770976141740277840) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 8264925054926368129048) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12175328511995280900106) (lf 1130538756467507222) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944167) (lf 8560262105793049591822) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 963877532305375248) (lf 10671497359) (lf 10671497359)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 936856485035114564) (lf 15101206733) (lf 15101206733)) (node (lf 7449960495) (lf 101166076067876) (lf 7449960495) (lf 7449960495))) (node (node (lf 118208171548823) (lf 900827139401121836) (lf 118208171548823) (lf 118208171548823)) (node (lf 1400987) (lf 783720900679024684) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 130857722298476) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3457327) (lf 9003074058645175894072) (lf 1335435)) (node (lf 12148056197) (lf 810727105280507920) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 1130531058946473992) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345474265) (lf 9076536751577721241612) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13490004101) (lf 3228003) (lf 1153052360986968152) (lf 13490004101)) (node (lf 11745419407) (lf 7896071238244798824472) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323595) (lf 15570526312) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 17181081620) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080250851340) (lf 13087637548) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653869361651925158) (lf 138551351017536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 972891879123910736) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 129753513033766) (lf 7986896947) (lf 7986896947))) (node (node (lf 1253401) (lf 864791194952532022) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 8707610875103090622472) (lf 123709622509769) (lf 123709622509769)) (node (lf 9335178535360133824700) (lf 9002758795676143108132) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 9076734940747651481668) (lf 78582687194285503361908741)) (node (lf 1368229) (lf 1134986279256981520) (lf 1368229) (lf 1368229)) (node (lf 57730333810761) (lf 1130522263121756172) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876163) (lf 9076770938758344933388) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 105564794618000) (lf 95668115193886) (lf 105564794618000) (lf 105564794618000)) (node (lf 14027415751) (lf 1130504672546062372) (lf 14027415751) (lf 14027415751)) (node (lf 16040943819) (lf 8707908119275567382548) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 11511056563710617616408) (lf 6420241643651337650206) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 990910679371776148) (lf 1130538761970434152) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139104664461493) (lf 118760409858116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462601) (lf 1135019267223158860) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226783) (lf 1135002771931398190) (lf 12819226783) (lf 12819226783)) (node (lf 1810643) (lf 8707754990291166740488) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 7969885242734605287460) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 8781587036667273412678) (lf 4764803079)) (node (lf 11745468587) (lf 7379409281792660979736) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1130522263658627092) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 17181032462) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987412501) (lf 117659287601196) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978771065159822) (lf 1130538757541249062) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68726792233005) (lf 7305649325995941199894) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 819742001116659742) (lf 516139) (lf 516139)) (node (lf 119311441748119) (lf 8707493781512778776584) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805122822326) (lf 129756331606096) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1269907) (lf 95667175669776) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 7896107283534492270646) (lf 614467) (lf 614467)) (node (lf 8389402717) (lf 1153049057083326472) (lf 8389402717) (lf 8389402717)) (node (lf 3293455) (lf 9076861023945032040484) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7674737348549831868472) (lf 155659)) (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 1135030259722092640) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1826975) (lf 127552744914956) (lf 1826975) (lf 1826975))) (node (node (lf 9739988966106397196292) (lf 3440987) (lf 1153049061915164752) (lf 9739988966106397196292)) (node (lf 15906218149) (lf 7084360455804573614104) (lf 15906218149) (lf 15906218149)) (node (lf 1925323) (lf 16845684774) (lf 1925323) (lf 1925323)) (node (lf 7449927751) (lf 8707908115977032499214) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 13087473688) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 105565330604086) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206673) (lf 1130531062973005892) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 118758262374436) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 1008913530458210348) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 810742498443296812) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348761) (lf 127552476479496) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436585663037532) (lf 134156391448686) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1153055657374416952) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 7379562399781945344016) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 1130538755527983112) (lf 48933703852103) (lf 48933703852103)) (node (lf 1013431976714764496) (lf 7674674273965792755724) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13490135177) (lf 3424615) (lf 8781713156148537688168) (lf 13490135177)) (node (lf 131403384938639) (lf 7896107267041817853976) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 15972810779) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266164902) (lf 8560036929110215540756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956873) (lf 12080930868) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 13422690376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443400389) (lf 1130538760359821392) (lf 16443400389) (lf 16443400389)) (node (lf 9224480056519836713138) (lf 107764488110136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301641) (lf 900827140743299136) (lf 31337759301641) (lf 31337759301641)) (node (lf 532543) (lf 7896026214343152943150) (lf 532543) (lf 532543)) (node (lf 15101272217) (lf 1153022668803866632) (lf 15101272217) (lf 15101272217)) (node (lf 210014103650366) (lf 7969822192339821985828) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 9002983993249698086980) (lf 13221568645)) (node (lf 12416508041) (lf 98966247473176) (lf 12416508041) (lf 12416508041)) (node (lf 99135754527527676485877828) (lf 1130484879860072462) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892547) (lf 1153003977508569102) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3408249) (lf 95117487743115) (lf 95117487743115)) (node (lf 7717937171) (lf 109961766567966) (lf 7717937171) (lf 7717937171)) (node (lf 14027382927) (lf 1130522264732368932) (lf 14027382927) (lf 14027382927)) (node (lf 68727060930667) (lf 101165136543766) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 774706004842872862) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269854576788) (lf 1130537662727225452) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 134153572876356) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 83572547584016) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827027) (lf 8560226073697495678984) (lf 1827027) (lf 1827027)) (node (lf 3375365) (lf 9076689887159191650340) (lf 3375365) (lf 3375365)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 8560262136579375169606) (lf 2617434119)) (node (lf 15772016811) (lf 711652311524687896) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 1130537656821645332) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 7305649321597894688782) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1130522266074546232) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 9076536757075279380502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447000599) (lf 878300893987373086) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 9298023791147809767454) (lf 1564861) (lf 1564861)) (node (lf 119311441649815) (lf 81372987424776) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913337) (lf 17181573200) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551960982613777399830) (lf 109960827043856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 7896107289032050409536) (lf 1663171) (lf 1663171)) (node (lf 16980386013) (lf 1153052355618258952) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 7674674288259443916838) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 9076734934150581715000) (lf 1204357)) (node (lf 55528894341157) (lf 6715398548333900709904) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430052551) (lf 16845438984) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457348696) (lf 135249326424076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205143287027277830) (lf 3375457) (lf 1153056758496673872) (lf 9740205143287027277830)) (node (lf 1433647) (lf 8264952076524132401176) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 13154607172) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 8559964871516177481748) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 963853888912908312) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 123157516910646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085524113) (lf 1130517868967493702) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913489) (lf 134151425392676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 864786796906020910) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 8264961094718503436332) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 135249057988616) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719085) (lf 17181868148) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 8560181070686570725444) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 7896107262643771342864) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166964745) (lf 16845471756) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214430691536) (lf 8560172032700990390284) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9597722763) (lf 3342697) (lf 1153055660595642472) (lf 9597722763)) (node (lf 11745468561) (lf 9298077831044803428376) (lf 11745468561) (lf 11745468561)) (node (lf 130306960629957) (lf 16846323828) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584161865) (lf 8560172037099036901396) (lf 7584161865) (lf 7584161865))) (node (node (lf 14026940557) (lf 12214362166) (lf 14026940557) (lf 14026940557)) (node (lf 3825655861) (lf 13691125836) (lf 3825655861) (lf 3825655861)) (node (lf 14832836757) (lf 1130533263338471512) (lf 14832836757) (lf 14832836757)) (node (lf 8389566517) (lf 127555697705016) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945329673) (lf 918844288233209928) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 864786793483468846) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 8560172030501967134728) (lf 778333) (lf 778333)) (node (lf 17249042624) (lf 9002839860469435924516) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 1153049061109858372) (lf 11074183301)) (node (lf 1908901) (lf 112160387203096) (lf 1908901) (lf 1908901)) (node (lf 119310502125765) (lf 1130512367651176462) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 107761669537806) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3219847) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 10604118046) (lf 16308936883) (lf 16308936883)) (node (lf 16040681671) (lf 1130537657895387172) (lf 16040681671) (lf 16040681671)) (node (lf 68727060930661) (lf 127553416003606) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516071190675) (lf 15033720928) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 7895990176750040891422) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106488855) (lf 1130538762373087342) (lf 48934106488855) (lf 48934106488855)) (node (lf 974903) (lf 118760544075846) (lf 974903) (lf 974903))) (node (node (lf 972861642219094152) (lf 6641512492847125954576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223011896) (lf 8265105214304626065460) (lf 175926223011896) (lf 175926223011896)) (node (lf 1728715) (lf 1153035862943596552) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 9002983975657512042532) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 1153040265150922822) (lf 10134560903)) (node (lf 59926403964965) (lf 7527046284777389129752) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 1130494776001740822) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 9076536752677232869390) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879765196810) (lf 878285499884830736) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702859460757) (lf 112161863598126) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395921) (lf 1071957873766367259) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413930598572) (lf 7674737329858134196246) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47832447049751) (lf 918841536971112478) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 9298077834343338311710) (lf 2056381) (lf 2056381)) (node (lf 135804116164759) (lf 6124994647185017716744) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597337) (lf 134154915053656) (lf 7852597337) (lf 7852597337))) (node (node (lf 855771350710796430) (lf 9664593936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 1008911877164236864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 81373255860236) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 7674737338654227218470) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 9002983986652628320312) (lf 1204359)) (node (lf 10773348927598900822020) (lf 783705507516235792) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430036103) (lf 1130512367248523272) (lf 14430036103) (lf 14430036103)) (node (lf 123710025179345) (lf 7305649320498383061004) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13490004103) (lf 3490145) (lf 1153049062452035672) (lf 13490004103)) (node (lf 11142112669538808283150) (lf 7896026202248525037592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827885064449117683724) (lf 13959913552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257863) (lf 114359142055956) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 10603749406) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669463) (lf 112163071557696) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761491) (lf 1130533262130511942) (lf 1761491) (lf 1761491)) (node (lf 1657386792662138960) (lf 107763280150566) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551489900690) (lf 864790095440904244) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16980123837) (lf 9298077842039919706156) (lf 16980123837) (lf 16980123837)) (node (lf 12691792317210438467608) (lf 9002749773083725561864) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104664527037) (lf 7305658340891777351716) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 7969930296323065118788) (lf 4630618117)) (node (lf 12282355879) (lf 9298077826646756917264) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1130504670935449612) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 9002947933666353479692) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3285391) (lf 1153056760912593012) (lf 13624270987)) (node (lf 1581229) (lf 1008889886931681304) (lf 1581229) (lf 1581229)) (node (lf 8117504253868195217548) (lf 2097179) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 8707800032884510294036) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 138552827412566) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443482309) (lf 1130533264412213352) (lf 16443482309) (lf 16443482309)) (node (lf 16980549875) (lf 135252279214136) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330573028832560988168) (lf 1135017068199903304) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575599) (lf 918829989012013102) (lf 12953575599) (lf 12953575599)) (node (lf 778315) (lf 1153029265873731592) (lf 778315) (lf 778315)) (node (lf 141304157438144) (lf 7969876235535350530084) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1153056757691367492) (lf 1105927)) (node (lf 1908873) (lf 138548666662936) (lf 1908873) (lf 1908873)) (node (lf 128107132035271) (lf 1130494775867523092) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 127552879132686) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3441021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 16040845455) (lf 1130512369261789222) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930605) (lf 135249997512726) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876933) (lf 1335408) (lf 10268876933) (lf 10268876933)) (node (lf 516157) (lf 8264952079822667284510) (lf 516157) (lf 516157)) (node (lf 103366625961301253300994070) (lf 140754334695542) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259798) (lf 134153707094086) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1269787) (lf 8264825971336519286800) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 7379562420672666271798) (lf 17248559289) (lf 17248559289)) (node (lf 1663131) (lf 9076770936559321677832) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 8781695104366632828964) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 1153055658313941062) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 7084333434206809341976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 1130512368188047382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 9076626824669780443150) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 878288798419763216) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 138550143057966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843385361) (lf 1130538758749208632) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 1153040261929697302) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 1135014319085289502) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 9298167906335885885470) (lf 2056383) (lf 2056383)) (node (lf 8191327264458147414166) (lf 1153003977105915912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862825528) (lf 130857453863016) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 8191210140077751713934) (lf 6715326490739862650896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 8265105225299742343240) (lf 112713432342661) (lf 112713432342661)) (node (lf 778327) (lf 8707538819708075819020) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 9076734924254977064998) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 7674728341350577111096) (lf 90117)) (node (lf 417827) (lf 6420241635954756255760) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 1008918474234003532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321375) (lf 108861046964236) (lf 15101321375) (lf 15101321375))) (node (node (lf 7305658333200028598407) (lf 3211609) (lf 1153040265822011472) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 783709905562746904) (lf 15906218155) (lf 15906218155)) (node (lf 1679563) (lf 11007123492) (lf 1679563) (lf 1679563)) (node (lf 7047274567) (lf 8707836058382994440206) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745239183) (lf 107212048302096) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 123157382692916) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 1130517868833275972) (lf 14027432081) (lf 14027432081)) (node (lf 7449927727) (lf 107763145932836) (lf 7449927727) (lf 7449927727))) (node (node (lf 100615582834823) (lf 918828892922937388) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056363) (lf 7084360466799689891884) (lf 2056363) (lf 2056363)) (node (lf 1777753) (lf 108860778528776) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 134156257230956) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3506479) (lf 1153051259327840312) (lf 1597579)) (node (lf 15369412773) (lf 7084369458605781860368) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 1130533257969762312) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345474257) (lf 7674593209172499939340) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10268844169) (lf 3260771) (lf 9076897081329353392216) (lf 10268844169)) (node (lf 12819226767) (lf 8265006119719660945432) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082829) (lf 16846225512) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 6789140490831622602772) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023080250834952) (lf 11678277678) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564352197) (lf 1130531063778312272) (lf 14564352197) (lf 14564352197)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 900819991971561526) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 8264952088618760306734) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 1153012773199069192) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014640652382) (lf 9076545771971115532324) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 1153035866970128452) (lf 9463472261)) (node (lf 1515687) (lf 86871619387416) (lf 1515687) (lf 1515687)) (node (lf 48933703852041) (lf 1130531059214909452) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876131) (lf 1153040261258608652) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 98966650126366) (lf 1466419) (lf 1466419)) (node (lf 14027415695) (lf 1130511269615927332) (lf 14027415695) (lf 14027415695)) (node (lf 15772246187) (lf 9003056024455457079316) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 13691543628) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269854691476) (lf 140753058881640) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549813) (lf 127556503011396) (lf 16980549813) (lf 16980549813))) (node (node (lf 119307280507017) (lf 123156241973344) (lf 119307280507017) (lf 119307280507017)) (node (lf 864796144030826654) (lf 7084369478396991160372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810635) (lf 9002902895471056437256) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 8560181053094384680996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3424585) (lf 9002947965552190685254) (lf 1543626759)) (node (lf 11611234443) (lf 7526983234382605828120) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 1130531059751780372) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 6125057700878335901710) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065127054) (lf 1130511270958104632) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 110016382146554406048989228) (lf 7969732112650693017622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044108140563) (lf 16913031292) (lf 17044108140563) (lf 17044108140563)) (node (lf 516123) (lf 7896071241543333707806) (lf 516123) (lf 516123)) (node (lf 122610110881991) (lf 78074452492296) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 130855843250256) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 98965710602256) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 8389369933) (lf 8781713103371979554824) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 9076870031144286797860) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1153030368606601272) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 1130484879457419272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297))) (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 8781713142954398154832) (lf 79791760533807327459983364)) (node (lf 15906349229) (lf 7379508360984463310872) (lf 15906349229) (lf 15906349229)) (node (lf 1663115) (lf 12348489755) (lf 1663115) (lf 1663115)) (node (lf 7449927719) (lf 9076842997451894620174) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 810737553325326360) (lf 96217938911367) (lf 96217938911367)) (node (lf 30239992635415) (lf 109963377180726) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556937) (lf 1130533261996294212) (lf 123709085556937) (lf 123709085556937)) (node (lf 131407344877742) (lf 127554355527716) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 94568939651116) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 9297969755648862617644) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 129751499767816) (lf 5973401673) (lf 5973401673)) (node (lf 1711436585663037500) (lf 135255903092846) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1153056756886061112) (lf 1089541)) (node (lf 8412526040113556504708) (lf 7527136352371890192400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 140747891343368) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153045214564942040) (lf 8707691942095406694412) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 9003074085033454960744) (lf 7379382255801213173892)) (node (lf 8781505959233624260750) (lf 900803495874592792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 15973179502) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908841) (lf 8560117993903508357140) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 12080144436) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (node (lf 14161584277) (lf 140751448268880) (lf 14161584277) (lf 14161584277)) (node (lf 2007157) (lf 108863999754296) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346057) (lf 918839888039215168) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 7305793433487435923464) (lf 14564270233) (lf 14564270233)) (node (lf 1720439936224313406) (lf 8560118002699601379364) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 1153040265016705092) (lf 10000375941)) (node (lf 15637880999) (lf 100065759117336) (lf 15637880999) (lf 15637880999)) (node (lf 99135164195684672269221896) (lf 10403037198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892515) (lf 90169483231246) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3424633) (lf 112709673787531) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 112160789856286) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040845521) (lf 1044925283906158628) (lf 16040845521) (lf 16040845521)) (node (lf 62129722712141) (lf 108861718052886) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1243022086067363858) (lf 14362632278) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 106115288719513) (lf 9297933719155262193694) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 140753326931995) (lf 1761367) (lf 1761367)) (node (lf 974963) (lf 135253084520516) (lf 974963) (lf 974963))) (node (node (lf 119309428007061) (lf 5829855753602429288464) (lf 119309428007061) (lf 119309428007061)) (node (lf 1441187619047702584) (lf 8265060178308352278580) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 8707800026287440527368) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 8560262117887677497380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3342667) (lf 8707836089169320017990) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 9297870665461944008728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1130538756333289492) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 7969732108252646506510) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3506559) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418185) (lf 1130531062167699512) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 7305658333195195957270) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371475) (lf 878307491057238046) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548467) (lf 7896107270340352737310) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 8707529810309797806088) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 127557845188696) (lf 7986815065) (lf 7986815065))) (node (node (lf 10551960982613777399822) (lf 112159850332176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 7896125303430559924288) (lf 1728707) (lf 1728707)) (node (lf 1810637) (lf 1153055654153191432) (lf 1810637) (lf 1810637)) (node (lf 3162391) (lf 1153022670817132582) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1153035866164822072) (lf 1335429)) (node (lf 10773132750418740527108) (lf 7084333429808762830864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503794375) (lf 1130494775062216712) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457348688) (lf 17181016076) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9740205143287027277828) (lf 3408225) (lf 8707908156658962727000) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 810731503327019032) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 16845930564) (lf 59928820162573) (lf 59928820162573)) (node (lf 108203214782563847118569510) (lf 1153003977911222292) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 6420178585566483398790) (lf 89620399128600) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 12214730806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229187940496) (lf 972886381565771846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129722695761) (lf 135250937036836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 918829992434565166) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 8265006130714777223212) (lf 8389107757) (lf 8389107757)) (node (lf 53332287234073) (lf 17180983304) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224719037) (lf 17181884534) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 900799097828081680) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 738675560435449868) (lf 57729259986953) (lf 57729259986953)) (node (lf 843877) (lf 7969885229540465754124) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3244397) (lf 1153056760107286632) (lf 11476770955)) (node (lf 1581231) (lf 8265105198911463276568) (lf 1581231) (lf 1581231)) (node (lf 121509793800333) (lf 16509747227) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160193960349040712) (lf 8560181044298291658772) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14026940553) (lf 12885426211) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558553) (lf 138552156323916) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443449541) (lf 1130537661385048152) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 129754720993336) (lf 7852564533) (lf 7852564533))) (node (node (lf 48932092846101) (lf 963880277192015939) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 9298023799943902789678) (lf 516143) (lf 516143)) (node (lf 761939) (lf 8707745983091911983112) (lf 761939) (lf 761939)) (node (lf 141304157438144) (lf 9076626836764408348708) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 1153051260133146692) (lf 13221666949)) (node (lf 15637880997) (lf 117657945423896) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 1130531059349127182) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 108861181181966) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 1130538757407031332) (lf 13624729743) (lf 13624729743)) (node (lf 62129722662989) (lf 129752439291926) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268876947) (lf 15033172035) (lf 10268876947) (lf 10268876947)) (node (lf 12416622745) (lf 8264925058224903012382) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254295) (lf 1130538762775740532) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 127556637229126) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667668) (lf 7084234350616960499728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575609) (lf 1008905280094470196) (lf 12953575609) (lf 12953575609)) (node (lf 2056403) (lf 8560262102494514708488) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 9076770951952484466724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 8707908146763358076998) (lf 11208302727)) (node (lf 33538124849165) (lf 7895981166252251250712) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 828744798566572054) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 1153011674090078222) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196806) (lf 10939924496) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418129) (lf 1130534360702631992) (lf 62127843418129) (lf 62127843418129)) (node (lf 1067481769849749676) (lf 1153030366324899862) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84022336846697872777953286) (lf 963877533244899358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 135804653068487) (lf 7305586267904576503816) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597305) (lf 135254426697816) (lf 7852597305) (lf 7852597305))) (node (node (lf 999886538786652302) (lf 138548129792016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940559313576148996) (lf 9298167925027583557696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338135) (lf 7231790286609372577804) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 1153030367398641702) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 9076770962947600744504) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 9297942718657935556624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503777927) (lf 1130517864806744072) (lf 15503777927) (lf 15503777927)) (node (lf 141302345490649) (lf 7969732107153134878732) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 84122371432581) (lf 3514795) (lf 8781713147352444665944) (lf 84122371432581)) (node (lf 11142328850567594852390) (lf 8264961083723387158552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947084) (lf 16846028880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 118757188632596) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 13087522846) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617327796375) (lf 117660629778496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 1130534361642156102) (lf 1990867) (lf 1990867)) (node (lf 1657386792527921232) (lf 108862791794726) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026202252887867526) (lf 918833290969448500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 8265105209906579554348) (lf 12685058221) (lf 12685058221)) (node (lf 15101272279) (lf 1153011673687425032) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131228) (lf 7969741127546529169444) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 8560226106682844512324) (lf 2483200005)) (node (lf 12282290311) (lf 8265105194513416765456) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745221) (lf 882790748511567884) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892581) (lf 1153035863212032012) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417361) (lf 9298167903037351002136) (lf 1417361) (lf 1417361)) (node (lf 8707854109071898132620) (lf 2097307) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1153035863748902932) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 13422362659) (lf 3422740499) (lf 3422740499)) (node (lf 4362543157) (lf 15033303136) (lf 4362543157) (lf 4362543157)) (node (lf 14832672917) (lf 1071984265065775208) (lf 14832672917) (lf 14832672917)) (node (lf 139104664576181) (lf 17181376568) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 1135017070347386952) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 9298077843139431333934) (lf 12953575583) (lf 12953575583)) (node (lf 778267) (lf 7674737322161552801800) (lf 778267) (lf 778267)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 7969930297422576746566) (lf 1006706695)) (node (lf 15637880969) (lf 6420178589958019465240) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614601) (lf 1130504671472320532) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 129751902421006) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638579237) (lf 105564659515436) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978771065159878) (lf 1130522264866586662) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129722466349) (lf 17181098006) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147957909) (lf 917571) (lf 12147957909) (lf 12147957909)) (node (lf 499763) (lf 810734801861902366) (lf 499763) (lf 499763)) (node (lf 103367511432038939215151126) (lf 76974940848136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 135253218738246) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 253979) (lf 684626315713904656) (lf 253979) (lf 253979)) (node (lf 1153027620231151800) (lf 7896071254737473241142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224371956932425629850) (lf 1153040260990173192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 9003056033251550101540) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 1153056757825585222) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 7379481339386699038744) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769480) (lf 1130531059885998102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 1153022669206519822) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 878297594512916496) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192721) (lf 140754334187576) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929839) (lf 1153049058022850582) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118207768879251) (lf 783720904101576748) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 1134993975838375966) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 90169080578056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 134155988795496) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1335331) (lf 7084261372214724771856) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 963880278936961096) (lf 15369576645) (lf 15369576645)) (node (lf 6376054815) (lf 90169349013516) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 1153035864956862502) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 8707746009480191049784) (lf 155653)) (node (lf 1351843) (lf 6715389541134645952528) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9298167931624653324364) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 114358605185036) (lf 1827031) (lf 1827031))) (node (node (lf 1122313) (lf 3359067) (lf 8707908152260916215888) (lf 1122313)) (node (lf 130303739125901) (lf 9297942723055982067736) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 16845668388) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 9076770939857856561166) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911371) (lf 10939990040) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 12080513076) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 972885282054144068) (lf 15101206729) (lf 15101206729)) (node (lf 13503521126143666995246) (lf 108862657576996) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879239) (lf 963864889196724268) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 7527082324569524437036) (lf 2056347) (lf 2056347)) (node (lf 53332287348809) (lf 114358336749576) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 135255768875116) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3195187) (lf 1153052358839484472) (lf 1335443)) (node (lf 99517413499013) (lf 7379517363785671557136) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1130534357481406472) (lf 57729259987013) (lf 57729259987013)) (node (lf 141302345441489) (lf 7969741114352389636108) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110511187435657) (lf 3309923) (lf 1153055659521900632) (lf 110511187435657)) (node (lf 16040583343) (lf 864774698855563288) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871749) (lf 15838961772) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 7305649324896429572116) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 11677491246) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449555) (lf 1130533262801600592) (lf 16443449555) (lf 16443449555)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 918834390481076278) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 810743597954924590) (lf 4362592303) (lf 4362592303)) (node (lf 119311441666201) (lf 7674674271766769500168) (lf 119311441666201) (lf 119311441666201)) (node (lf 210014640652350) (lf 7231952429390097743908) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 8560262135479863541828) (lf 10000343173)) (node (lf 1368201) (lf 94568200896536) (lf 1368201) (lf 1368201)) (node (lf 57729796874249) (lf 1130533258238197772) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 1153052355886694412) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270329483274) (lf 3252619) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 14966988999) (lf 891802896575283236) (lf 14966988999) (lf 14966988999)) (node (lf 9224444023324234301610) (lf 1153049057888632852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 13690830915) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 7527046288075924013086) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070428668052) (lf 140754334580840) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 129755526299716) (lf 16443547829) (lf 16443547829))) (node (node (lf 119309428007063) (lf 1135030262339436640) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 1153030365385375752) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 8781541981979301953572) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 9076734941847163109446) (lf 2617368583)) (node (lf 15772000427) (lf 7895918115857467949080) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1130533258775068692) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 6789140487533087719438) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204107) (lf 3408255) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864357) (lf 11543642156) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 1130512370469748792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127639757) (lf 8560027923010472411158) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 30238650343447) (lf 30238650343447)) (node (lf 417835) (lf 8265006123018195828766) (lf 417835) (lf 417835)) (node (lf 122610110881943) (lf 8707502788712033533960) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913385) (lf 134154378182736) (lf 7986913385) (lf 7986913385))) (node (node (lf 1302559) (lf 100065222246416) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 963870383332311094) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 9003074032256896827400) (lf 1843421) (lf 1843421)) (node (lf 3522833) (lf 9076897052742051069988) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 7969930289725995352120) (lf 1106053)) (node (lf 1351717) (lf 774698308261478416) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1130485978969063432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555800657) (lf 130851279847436) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9740205138888510980100) (lf 3539291) (lf 9003074071839315427408) (lf 9740205138888510980100)) (node (lf 15906218125) (lf 7527082313574408159256) (lf 15906218125) (lf 15906218125)) (node (lf 1679437) (lf 12349300792) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 1153052356020912142) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 819744752580083736) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258023) (lf 112162400469046) (lf 65424633258023) (lf 65424633258023)) (node (lf 114912724066449) (lf 1130537660042870852) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946281) (lf 129753378816036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 1135001675037114412) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 7084369473998944649260) (lf 8389140541) (lf 8389140541)) (node (lf 48934106505241) (lf 130851011411976) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711436585662906428) (lf 17181818990) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 872488965) (lf 3408183) (lf 7674737355146901635140) (lf 872488965)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1130484879725854732) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153045214564942032) (lf 7305793435686459179020) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3211625) (lf 1153051262549065832) (lf 1006739467)) (node (lf 1433773) (lf 7896125281440327368728) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 16846274670) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161895) (lf 9076626827968315326484) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 117661435084876) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443400341) (lf 1044953871208480856) (lf 16443400341) (lf 16443400341)) (node (lf 7852679221) (lf 114361557975096) (lf 7852679221) (lf 7852679221))) (node (node (lf 48932092846103) (lf 105564055928896) (lf 48932092846103) (lf 48932092846103)) (node (lf 4228309023) (lf 7527136368864564609070) (lf 4228309023) (lf 4228309023)) (node (lf 123709622395033) (lf 7674728314962298044424) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224555201) (lf 8707691955289546227748) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 8707908145663846449220) (lf 11074117765)) (node (lf 1515685) (lf 105563317338136) (lf 1515685) (lf 1515685)) (node (lf 99135754527527676485877768) (lf 16845488142) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 91268994875406) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 14966988943) (lf 1130531060825522212) (lf 14966988943) (lf 14966988943)) (node (lf 62129722712109) (lf 114359276273686) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10182836929063844724740) (lf 14362001475) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639129) (lf 6715398556030482104350) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 140754334613612) (lf 48934106587159) (lf 48934106587159)) (node (lf 974951) (lf 17181474884) (lf 974951) (lf 974951))) (node (node (lf 119309428007049) (lf 6346364587667236257808) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028284) (lf 918833287546896436) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056415) (lf 9002947931467330224136) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 8707836070477622345764) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 9002983994349209714758) (lf 4765048839)) (node (lf 1417261) (lf 6420241640352802766872) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 10066550806) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 8560027918612425900046) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3539327) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 1062950674377408539) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 7674674279463350894614) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832446984211) (lf 900827138461597726) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548459) (lf 8265060166213724373022) (lf 1548459) (lf 1548459)) (node (lf 135804116164807) (lf 1153002877594271752) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 129756868477016) (lf 7986815033) (lf 7986815033))) (node (node (lf 105014031999119) (lf 117657408552976) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 8265060184905422045248) (lf 1613893) (lf 1613893)) (node (lf 2072797) (lf 1153056753664835592) (lf 2072797) (lf 2072797)) (node (lf 3277079) (lf 7674728331454972461094) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 8560262128882793775160) (lf 1597573)) (node (lf 10773348927599370608674) (lf 7527055287578597376016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13490512007) (lf 1130504670667014152) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401457315920) (lf 6125057699778824273932) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10268778631) (lf 3440993) (lf 9003056061838852423768) (lf 10268778631)) (node (lf 61026049810471) (lf 7084369463003828371480) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 13288824902) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 90169885884436) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 1134996726496591896) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 1130522267014070342) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 17181212708) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 6715326495144419672198) (lf 95668451278894) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 7527172396562072010796) (lf 12953559221) (lf 12953559221)) (node (lf 6510288921) (lf 7969732104954111623176) (lf 6510288921) (lf 6510288921)) (node (lf 141304224653501) (lf 6789149506826970382372) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 9002902928456405270596) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 8265060158517142978576) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852101) (lf 1130494775330652172) (lf 48933703852101) (lf 48933703852101)) (node (lf 876645) (lf 8560181039900245147660) (lf 876645) (lf 876645))) (node (node (lf 13624254603) (lf 3211631) (lf 1153052362329145452) (lf 13624254603)) (node (lf 1433745) (lf 963853890657894424) (lf 1433745) (lf 1433745)) (node (lf 130305886822541) (lf 16510050422) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 1153030366190682132) (lf 15638241481) (lf 15638241481))) (node (node (lf 936828446616682632) (lf 12886237248) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543159) (lf 123159664394326) (lf 4362543159) (lf 4362543159)) (node (lf 14564237461) (lf 1130538760896692312) (lf 14564237461) (lf 14564237461)) (node (lf 68727329300533) (lf 130854232637496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 48932092846089) (lf 109962102440008) (lf 48932092846089) (lf 48932092846089)) (node (lf 516127) (lf 7896125293534955274286) (lf 516127) (lf 516127)) (node (lf 761931) (lf 9002893888271801679880) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 1153022670682914852) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 1153052359644790852) (lf 13221798021)) (node (lf 1515657) (lf 123155503644696) (lf 1515657) (lf 1515657)) (node (lf 110514274869385) (lf 16845537300) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 114358739402766) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 95669054717996) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 1130504672680280102) (lf 14966907023) (lf 14966907023)) (node (lf 62129722662957) (lf 130851950936086) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12147925139) (lf 15033983072) (lf 12147925139) (lf 12147925139)) (node (lf 12953526425) (lf 783713204097630238) (lf 12953526425) (lf 12953526425)) (node (lf 65426780905495) (lf 140754334679156) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 129755660517446) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667656) (lf 7379382255796850196496) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17248559295) (lf 9298167918430513791028) (lf 17248559295) (lf 17248559295)) (node (lf 1728667) (lf 8707836055084459556872) (lf 1728667) (lf 1728667)) (node (lf 3227913) (lf 1153040262869221412) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3539277) (lf 1153049061244076102) (lf 13355786375)) (node (lf 59927477723173) (lf 8264916047727113371672) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 1130504671606538262) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 7969822180245194080270) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 9664225296) (lf 87420906365067) (lf 87420906365067)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192777) (lf 1130537659237564472) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135037413930401964) (lf 8707800033984021921814) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84023517546404981246148614) (lf 89620801781790) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 963857189192777758) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 7674521149379438624776) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852466233) (lf 17181638744) (lf 7852466233) (lf 7852466233))) (node (node (lf 999903581552459926) (lf 6346391609265000529936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940561512599404548) (lf 1135012667536048192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 794719) (lf 8559955859918876213260) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 8707800042780114944038) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 9003056044246666379320) (lf 1597575)) (node (lf 12148121765) (lf 7527082309176361648144) (lf 12148121765) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 972862740790706184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490641) (lf 8560027917512914272268) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10268778629) (lf 3539297) (lf 9003074076237361938520) (lf 10268778629)) (node (lf 11142328850567594852366) (lf 819738702581776408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114897932) (lf 14496784472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577847527) (lf 129752305074196) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361882121) (lf 11543085091) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728659) (lf 1130537660177088582) (lf 1728659) (lf 1728659)) (node (lf 7986913395) (lf 114360350015526) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900678) (lf 1008905283517022260) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16980091061) (lf 963864885774172204) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 7305658325498614562824) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 8560036937906308562980) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 8707800059272789360708) (lf 4630683653)) (node (lf 100617059360903) (lf 1008885488885170192) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 1130512367516958732) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925349) (lf 8560262104693537964044) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 12953428113) (lf 1134990677303492632) (lf 12953428113) (lf 12953428113)) (node (lf 8707854107422429315212) (lf 2097403) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 8560262109091584475156) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 13423108168) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 138553498501216) (lf 3825639449) (lf 3825639449)) (node (lf 16443285653) (lf 1130534363923857512) (lf 16443285653) (lf 16443285653)) (node (lf 16443662517) (lf 108864805060676) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462613) (lf 112161125695564) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 8265105211006091182126) (lf 12819292335) (lf 12819292335)) (node (lf 12765570287955020955674) (lf 7969885227341442498568) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3187075) (lf 9076680879959936892964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 8560226107782356140102) (lf 1543577607)) (node (lf 1044936279761125512) (lf 6641539518842936737816) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107668906183) (lf 1130512368053829652) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852597349) (lf 130851414065166) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 3506557) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 999913480043151502) (lf 1130531060959739942) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68726792429645) (lf 6125057705276382412822) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12147925125) (lf 1597552) (lf 12147925125) (lf 12147925125)) (node (lf 499755) (lf 7084369466302363254814) (lf 499755) (lf 499755)) (node (lf 103367511432038389123694614) (lf 7674476113383164837896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928128694) (lf 17181491270) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 221203) (lf 86871082516496) (lf 221203) (lf 221203)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 9076843009546522525732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8560262142076933308496) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 7527055291976643887128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560262142083443753096) (lf 1130537656955863062) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 8707800029585975410702) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 9731956871) (lf 9731956871)) (node (lf 9002857884217955877012) (lf 109963242962996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226405969936) (lf 891820483057057819) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856897071) (lf 1153056754604359702) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 87421443301511) (lf 810742501865848876) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 7084333445201925619756) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 91268592222216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338057388088) (lf 135255500439656) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 303139) (lf 7895918111459421437968) (lf 303139) (lf 303139)) (node (lf 13490495621) (lf 8265105227498765598796) (lf 13490495621) (lf 13490495621)) (node (lf 778271) (lf 91268860657676) (lf 778271) (lf 778271)) (node (lf 3178789) (lf 8707836071577133973542) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 1153029269094957112) (lf 90119)) (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 12027736550504451858498) (lf 1008923971792142422) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 14967038111) (lf 118756651761676) (lf 14967038111) (lf 14967038111))) (node (node (lf 40133852274697) (lf 3391835) (lf 9076843033735778336848) (lf 40133852274697)) (node (lf 11611185293) (lf 6715425574329711493144) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 11141341222) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 1153040261392826382) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480971) (lf 10201096216) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 138550545711156) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 1130522266879852612) (lf 14027399313) (lf 14027399313)) (node (lf 16040943791) (lf 114360215797796) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782161559) (lf 1008900885470511148) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288983) (lf 118756383326216) (lf 6510288983) (lf 6510288983)) (node (lf 2072701) (lf 17181802604) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3277107) (lf 9076897063737167347768) (lf 1597587)) (node (lf 125906229502117) (lf 8264961079325340647440) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 1130537656016338952) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005191888) (lf 7231952416195958210572) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13490069641) (lf 3342691) (lf 1153056759033544792) (lf 13490069641)) (node (lf 16040452239) (lf 9298023787849274884120) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 16846258284) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 8560027921910960783380) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956877) (lf 13087653934) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352149) (lf 1130537660848177232) (lf 14564352149) (lf 14564352149)) (node (lf 16577880243) (lf 17181229094) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346069) (lf 900825489529700416) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592287) (lf 7084369475098456277038) (lf 4362592287) (lf 4362592287)) (node (lf 15101272265) (lf 7969822176946659196936) (lf 15101272265) (lf 15101272265)) (node (lf 210014640521278) (lf 7305739405685070168100) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 8707836088069808390212) (lf 11074084997)) (node (lf 1908903) (lf 95667712540696) (lf 1908903) (lf 1908903)) (node (lf 57730333745161) (lf 1130538755796418572) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990887) (lf 82472901722126) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270329483268) (lf 3375481) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3557187603) (lf 105563719991326) (lf 3557187603) (lf 3557187603)) (node (lf 16040730823) (lf 1130512369127571492) (lf 16040730823) (lf 16040730823)) (node (lf 1941613) (lf 90170020102166) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 7895981169550786134046) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269451923604) (lf 1130534364192292972) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1135041812513980596) (lf 130855037943876) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094446217) (lf 138549404860528) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 7527136372163099492404) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810587) (lf 7969930263337716285448) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3539273) (lf 1153035867104346182) (lf 4764852231)) (node (lf 11745452171) (lf 8264852997332330070040) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 1130534358286712852) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 7231862345302922264590) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204103) (lf 3441023) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 1130517868027969592) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 8781388851895389683734) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455200006170) (lf 864777997390446622) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804250415303) (lf 1152999579059339272) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913369) (lf 135253889826896) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960965571011592206) (lf 105562780467216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 9298167919530025418806) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 1153051256106614792) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 1153056755543883812) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 8707800052675719594040) (lf 1138821)) (node (lf 29140078338053) (lf 9297933711458680799248) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504384708614) (lf 10402988040) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944728738600517712) (lf 134149814779916) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 1153051260938453072) (lf 9740205143286557491204)) (node (lf 8707709974640019669132) (lf 7896017195049270280216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 16845832248) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 82473304375316) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 864780748853870616) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 117659958689846) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556881) (lf 1130538759554515012) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946257) (lf 130852890460196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532423) (lf 819750800632234030) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 7896026213243641315372) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 134149546344456) (lf 5973401625) (lf 5973401625)) (node (lf 1711436585126035516) (lf 135256305746036) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 7969885260326791331908) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 7527172381168909221904) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745223) (lf 10403020812) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214564909264) (lf 7969876222341210996748) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 2885787659) (lf 3309929) (lf 9076897090125446414440) (lf 2885787659)) (node (lf 12953444525) (lf 918817894384107544) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323533) (lf 16375832692) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161893) (lf 7305793440084505690132) (lf 7584161893) (lf 7584161893))) (node (node (lf 114908697043081) (lf 12215148598) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772813337) (lf 123158993305676) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832836805) (lf 1130531064315183192) (lf 14832836805) (lf 14832836805)) (node (lf 68727329415221) (lf 118759604551736) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759285257) (lf 918844286085726280) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 1008925627905540248) (lf 7969876220142187741192) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249042656) (lf 8781478931584518651940) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 9076843027138708570180) (lf 13221601413)) (node (lf 1351817) (lf 109961363914776) (lf 1351817) (lf 1351817)) (node (lf 114912455614661) (lf 1130493675953225742) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925315) (lf 101164599672846) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 16040730767) (lf 1130534359360454692) (lf 16040730767) (lf 16040730767)) (node (lf 68726792478797) (lf 118757322850326) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243022086067363844) (lf 14362894422) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12953526453) (lf 7084333437505344225310) (lf 12953526453) (lf 12953526453)) (node (lf 65426915254343) (lf 1130537662861443182) (lf 65426915254343) (lf 65426915254343)) (node (lf 974935) (lf 114362497499206) (lf 974935) (lf 974935))) (node (node (lf 828746454143238280) (lf 6420151563962208682000) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028280) (lf 9298077846437966217268) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826971) (lf 9076734907762302648328) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 8781623046772594769956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9076770970644182138950) (lf 9597689991)) (node (lf 24741897609229) (lf 7084324427007554584600) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 16845553686) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 9002749776382260445198) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448974183116652550) (lf 10939662403) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 109962840309806) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 1130533261190987832) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135037413930598604) (lf 7674728322658879438870) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47830836371463) (lf 918823944785068062) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548443) (lf 918821192918990878) (lf 1548443) (lf 1548443)) (node (lf 118211661586583) (lf 82472499068936) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 130856380121176) (lf 7986683961) (lf 7986683961))) (node (node (lf 122606218043535) (lf 123154966773776) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940561512800755778) (lf 8265105220901695832128) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16980353229) (lf 78074720927756) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 1153029267886997542) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 8707836081472738623544) (lf 1138823)) (node (lf 10773348923200854310916) (lf 8264925050528321617936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909063) (lf 1130511267736879112) (lf 15503909063) (lf 15503909063)) (node (lf 1585320401323098192) (lf 6789140486433576091660) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110511187370119) (lf 3473761) (lf 9076843038133824847960) (lf 110511187370119)) (node (lf 61026049777679) (lf 7527091320773662916632) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 16845946950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 101165002326036) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 10940039198) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091735) (lf 109964048269376) (lf 105015777091735) (lf 105015777091735)) (node (lf 12470512451469747699730) (lf 1130531063107223622) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657386792662171728) (lf 101166210285606) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7895918115861830975622) (lf 819754099167117364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 5973286937) (lf 8707601867903835865096) (lf 5973286937) (lf 5973286937)) (node (lf 141304224522429) (lf 7231871364596804927524) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 1153030369411907652) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 918813496337596432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 828739301008433164) (lf 57729796874309) (lf 57729796874309)) (node (lf 843843) (lf 8707800028486463782924) (lf 843843) (lf 843843))) (node (node (lf 11476787339) (lf 3244399) (lf 1153056760509939822) (lf 11476787339)) (node (lf 12953444497) (lf 9298122867041077215256) (lf 12953444497) (lf 12953444497)) (node (lf 8707854109071898132676) (lf 16846340214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 8560226080294565445652) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 14362214486) (lf 3825655833) (lf 3825655833)) (node (lf 16443449493) (lf 140751985139800) (lf 16443449493) (lf 16443449493)) (node (lf 13724936101522781798452) (lf 134152767569976) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10330573011789929414664) (lf 109964249923656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575607) (lf 8265060175009817395246) (lf 12953575607) (lf 12953575607)) (node (lf 761883) (lf 9076680864566774104072) (lf 761883) (lf 761883)) (node (lf 17248813248) (lf 7305793448880598712356) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 1153055658179723332) (lf 7231862348606289805445)) (node (lf 1908921) (lf 10201464856) (lf 1908921) (lf 1908921)) (node (lf 119311039013063) (lf 1130493676355878932) (lf 119311039013063) (lf 119311039013063)) (node (lf 8929278100447367282850) (lf 118756785979406) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 3416479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 98967589650476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040648847) (lf 1130511269750145062) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930637) (lf 134150485868566) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 917539) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495992472) (lf 9297942726354516951070) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 103367511432038939215151174) (lf 140753998405750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805995245751) (lf 130855172161606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 972878684850651272) (lf 7526956208386795044880) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17248559293) (lf 1135006070466281524) (lf 17248559293) (lf 17248559293)) (node (lf 2056395) (lf 9002983960264349253640) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 8707908128071660404772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3244369) (lf 1153051260267364422) (lf 10134610055)) (node (lf 59926403915789) (lf 9297933715856727310360) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1130511268676403222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 8560117990604973473806) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 13087408144) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759972) (lf 11677859886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750363153) (lf 1107986673805738040) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135037413527748780) (lf 1153035863883120662) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421443301523) (lf 107212987826206) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 9298122870339612098590) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571270) (lf 7969669054559328321544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7047159865) (lf 129757942218856) (lf 7047159865) (lf 7047159865))) (node (node (lf 999903581552459918) (lf 6420178585559972954128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13758963909) (lf 918844282663174216) (lf 13758963909) (lf 13758963909)) (node (lf 6510338079) (lf 8707529812508821061644) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 9002947947960004640806) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3408175) (lf 9076843020541638803512) (lf 1204363)) (node (lf 15369347237) (lf 8264952072126085890064) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1130522262853320712) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 8781388846397831544844) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 110511187370117) (lf 3195235) (lf 1153051261475323992) (lf 110511187370117)) (node (lf 11745452175) (lf 7527136356769936703512) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 16846094424) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 135249863294996) (lf 16040911047) (lf 16040911047))) (node (node (lf 1224988445433233416) (lf 11544059948) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 12885819456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1130538759688732742) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 118758396592166) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026205551422750854) (lf 98966986162228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 1008900882047959084) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 7674593206973476683784) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 8781397866791225835556) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 9002947964452679057476) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9298167898639304491024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 936833944040112140) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 8707836057283482812428) (lf 1990885) (lf 1990885))) (node (node (lf 24740152582149) (lf 3457393) (lf 24740152582149) (lf 24740152582149)) (node (lf 1581201) (lf 94568603549726) (lf 1581201) (lf 1581201)) (node (lf 8707854109071898083468) (lf 1130494776941264932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 1153040261795479572) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 13422362691) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 16912449648) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269854691524) (lf 1130537662458789992) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549861) (lf 114362363281476) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307280507029) (lf 112163273179212) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292319) (lf 9298167915131978907694) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 8560181037701221892104) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 1153029267752779812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 8707800060372300988486) (lf 2617319431)) (node (lf 3154485291) (lf 7084261376612771282968) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 1130517865612050452) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258181) (lf 135249460641806) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3539325) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 112161729380396) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071971074081079438) (lf 1130537658029604902) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68726792429613) (lf 6789140491931134230550) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810731505810817156) (lf 16912769148) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499739) (lf 7896026205547059920926) (lf 499739) (lf 499739)) (node (lf 119311441748167) (lf 7969624018563054534664) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 127557308317776) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302683) (lf 94567664025616) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 864791191529979958) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 9076842994153359736840) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 1153049058962374692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 8707836094666878156880) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 7895990173451506008088) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 1107970730551590934) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1153035863346249742) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 1130512371275055172) (lf 14027432137) (lf 14027432137)) (node (lf 7584210991) (lf 91270471270436) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615985504407) (lf 864785697394393132) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056371) (lf 8264925065921484406828) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061472918) (lf 101164197019656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693417238545760312) (lf 17181769832) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 319523) (lf 8264852992934283558928) (lf 319523) (lf 319523)) (node (lf 13758931077) (lf 963882477960216652) (lf 13758931077) (lf 13758931077)) (node (lf 15101321431) (lf 101164465455116) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 1153040263003439142) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p30795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ee44788108f7b1ef442751f98d3a444c8fbc64d0e15159614684b501b515862b285610bb519968bc88aa8aff0f7433283f28afb15f42e4857ea3eb167c8ac417580ba05d4002808ea3cb0c3c8f251f38d1a155420651f1811e1f5e44787d6864f1a8c03a841c864b0c941b98326a2c707f48b151e583fe47928f7c19b0332004408080aaa3db20343efc8c50fbd47ae2b4841ca3d300340cb51e783fe08cc8c8808ea3cb1a140348234a3c707fc09c81a5060a08d40ba91e1901e1fb645c87eca3bf14248b242ff8442057417dc2ff06d60bea8eec1db0bea0ed43d390c503d1476e30284110aed47662f291d78bfe18a28eac6010c593a5e28586f4833b067474b81b11e5d06760d781b51d3506660ce80190331474e1d385f72199474624184dc8def04f40af46f58bca169c314463d8dee18f437a51cf8bc603048ae86e104fe473646d88199182206240dc84d1035472e33e822aa39314ac2ed51c78162035a8e2c7230e8d470e0838028a38317943144e37818238da8dfc3bd063d46f609e8196a37718ec31e870aa1bb437414e51b981822cba458c83f116146de33a9122a36b1ef4455421783fa00dc13b8216a3671c8c88951b18162044a8d7c6050bb546b605880da8ec31e043d9475d8eba191c3b050ff83be43fc2ed423f8d4a08fa8d5c5bf0b86136a318c5e522c907d630481f48c5f18c42df862ea35323b441ec367109a20f28d3c31311ce20be466882e83ef0f040fb51a587721c2a131c20904c600a28c3c061230d216618382348f7b1ef442c919ca347146c39451a18036195a8cfc691233b0f7c20542a5854a1c2a851d0a30ee61dc480d50a3a04e1ddc851519b87be01b420651998cce086c8cbc7371006230e45c88c2a32b0b341c351938ed21d9c80a5191a1ca1f428c7c08d0fff1ffc8c6c8d10fa5462e87288aaa313148c2ed518787be102c046918590b2233c3e85183888a10ac60c518199ea0b8c63451718cae1e0c39285daa2cf19cc3c886ef22e212c42999166a2ff07f4895821aa2fb0e941e448cb91b21dec3e5c7cb119545ee1c6878a87e30f741f84df3806e00fc6f9440787be101a8bcc8cf10b145de2e385d9097145d60fe8216a2e701c405551718ce61e4437886ef0f221ebc8b7c28d227d45b61ee865f086e0fc23edc7db100145ae24184b8a2d314a42ed51678f5e45963008628a2c70b8c330803b043103863a1879c81bb037400780e0a1d30efc87450cda19a18428b0c5eb07ee12e20b2c1db075a05940f44e77874a39da8afc73f0e72195a8aec3930dc21e3a8adc613219b0f342dac8991136212224ec1df03e9126624c85b509393c6e2f186d721991f062ad87bfa25a1fd23cfc5ef0f3d128e00587c10f7d02d605a84a301b5394e3098e478f521fbe8618890854323343f7405980ba017c030805b00b2391c7298ecb1e360a841238f5322b61a947ad876d04863caa8adc2471ea6081c121823f1e560c743b68f5aa2af198410b4e47823a017402d91571d9a13247235157823a017c02d805922ae395478e82a1048e44d41218f5f063a3cb43b68f66a2af017c02d805922ae1a9c8a482430992091c72c8e570eee393a8a4c3e72291456628c857a9d17159c20e4e858a5214e42ed4e818bd612ea73cc2cd064139de1c683cc9ceb39d47458e850eee39e273ace771d021db473a4e778ede1dac73b4831917220c28abc4c91c9945561f2820500aa00a28a9c5190bb545462f585da8fcf23443f344c5898213142b785daa29f19f402a840290ab223c42a514d91a21ffa8a5c7230ebd45262b484570839201e2b3875e8f8f1f1c40340bb83c602ea8a3c0c115c944fe2f384830a0212e23e7c7fb0c261f3c44e47f1a27e1fc28a2c207047d450e09e8194a283142c314513f91c6224289ec15302b200a289dc5eb0a8144e626784d71e9d44de897861283ef18240ef811103ed44d610386a7047d1f6e46287da8fd322e43f448b3918a22ca899c7810f3d44c6468885090f7238c43d481791ae205a897c8d5112521fe44d887ea25b1f2c43e512b90aa223c40251298bde12f2893c85111a222b2892c73107221e32891c6bb0de1448645f8716a23f239c0b087cb105e0c4a88ec6970d6d446e33687470c8e1ada88cc63b0eb5445e88b87710ee63cba88bcf310eea3daa88acf371ee21ddc7bd51138d3a1d6a470c719117f238447188ba8f9b1f3445f5111a186234a887c329221b0dec155510b8412082c1c35109830e0742404c809119e213a883c781073e1bb43d051058ece1d947b551038f9a1f8c0905101a1e20f2287fc14503e920a646b8828a1fb0fa41f585daa1f71b6413f50f9859a43d287bc38d165543d6130839b070d43ce19d873107921e2c878c8d5108543be1b28312a1db0d340ea50eb82b6075a874c1df02fe07d2873c7fd21cb233c40450e387a20f3a870c8ed21bf0f24425c7cf1095437686b87a8a1b70d3404a818303a9436614e90d791d220864608820a1ab0a7445d881d91c62072869c13d005143460ef81f6a19f14642a150cd8e2e1e3c45e88d591ae2352865c1db074e0f340f590c99082431e47187f0a18b23ac3fcc89b0ff1430e47188e0a1830f341e8c8e111c621021e7c3d106b20f3a85fc1db0bee0e9c0f446178152075a30ac6170b62185285ec33307460f3a85dc48909b5) (ReplayFast.packedGroup 6 0x3c3a93ec305060e3ba293dc49107e12336466807124f6235c93e52838f76213a940c4911bf549ee93d88cd80e223340089116a4f749ec93ec8cd009201140e1927ca4ff392c08c8dfaa4fb49345d28540a4f723340088071222e15d40e081c324c747cc9314fbb888210d47dd5279a4e6197c01e88ad24ef44c41f952758c0216ba554c5870b2a2aa2939c65f0d6549c634f841ca4df3eac2158fa6a4db47b4783526b9e1610dc78148cd919a095478052699e163c243b58f12a4cf3c2c2208f08a4c73ea491ecfb30ed63eaa8fdd1fb241148be248916c919b0964466807123e6070c055922f2479492e33a8402a47b01c4122812d1c96445c7828eff1bf6019c09b813d07be07fc8cf80ad1d2a216c01a84a2a45f15d4902cf0b0eda3c4a901c76f0eee3f728f9cf090eee3c2a8f7c13d222d2e962e485d109b9233678388cd00e2070c5d280aaa3db3c2c2158f04974b070c195807104b2091415a8e4b1e163bfc88b842b086e04f47828f031d2a1074299869f05f63c4478782e70e220a5c5d248cd919a3c1a8f3cf0908523c12466c259048a43ec2ba88cd08823c2a8e7c60321a1466607791ed046543ee87d8fc108563f2a8c9d1931f8210847dc5193886a10a47db5167807a0fca8abc60123a123367358fcb1f363f4c03288cd0125445e0cb819b077e445630490d0919b1a14032881110be23347e0842b233943ee22084291f85238e353841c91af1a6420e48d181d6128a467d1650c02492a466c5750eda3f4a462c69d2409230603b91ee9173017c8f348a983fa4662453c69d24792296344920291470e4c8e748a18d76459a44dc39321f5226688b9114911f0f94931488d80da47ca445c06d245d221e3b29192910b07f48ab40e18f0203820f5c1db03d508560fe8214843707f410d421383fa084a10cc1fd04310fbe1ee83ee87eb0f741fa41e983b607a20f3c1db03cd08de0ff8236845f07fc117440d87be1032119c1ff046508c60ff8230881f0f7c207484d887649523fdc84d0ff51f9642687e49073226c41c48739136226241fc89b10e51f1641f87c48fbb20fc3ee47d9907e1f6242fc88f10bd1f8644787e090e323044384865918221923f1c8c10fc51a4e466869290c72334431483791ae20da3e4c8d70f9121be46b886e9077238c41d482b91c620aa28bc8b90a2d1f0e45c87c2906b231441a4877918a21da165c8d105951eee46787ba8d2722a43494639914e18e243cc8a50c7121ae451863890d3228431c45bd911a16f241dc8850b7920e644585bc906f221c2de451790f2145a240c86b090120d6434848086cf20ec1b34827906e0d9a412c83906cd1f2641a83668597209416547c3904e0b2a020c7c90081002e3e1800a8f771eec00547c58f8a002a8ecc59b23b148260369208864f0f9c19351cb840a472a8d1c7832345085e3318216a33f01b48cf4df3807637ca3cfc7810f3d452603f9148828f07840a347298f061ca2135c20904d508ae102822a8d8b1e14362479d8f021e723cdc7810f3510761f3841c85af082c16b41f383be07ca0fcc1df03f107c60ef81f08f431e043d0440387ca100a2bac6a30ae90a0e1048282a26b020489a514f87ca453a883c5ef220d4996033806d1cc5498e2568402a4c31d444f2525f8a3215da92ec1770051496e3ca87b4a4b3122c2ed52578b861382444c43b1111495601e8888a4a7057c928c01f01ad493e22f83e70ace0c9a926c5bf2497170c26e521f8cea487a87cc3bd21f1204e41f8812a493121c25d5247890612ea922c69d0eb1462e8c586b2a1771aec85d52438d0646d2729c5f51ca5199633286b2a483182491fc48309b548f68fb8758a39314ec8e4522983fe0a5c11943f387ba0fca906c3dd0cbe483211ac1ff046948660ff868524510a0e35f828288170f7c180840b2411480e0ff9219052e480a205c813107e102a91dc1170119102e430840a847f01f4103831d047d48e6341919c8c6b18d43595237805e06c40475235821200a2444c3dd0cbe0fca43ec5570b7a21f44668888a4371af42ed48b18fb222c435951e391621f6245ac851011d15ce2b9921a88bb01fc22e45278a4e176a44fc4d50bb515d61f3807f0aea10722e5c6b90e0a18e445a88d1113d138e03491e289bf137c2e584e2916f231445b52338b3e1d62419c8e310660d9a25fc5eb097d485634c9214a4631c8c3ac440987be1022917c305241147fe0e480450155152603691ff241115162a285c10a91489e0369226a45b01b404991ffa3fe204a915c5d10b9615da3f5c8cf0fd548a61828234a43f0f94027921ea44f47f48fd8092a44b0184900d201011d488e24184e0812707fc04951eb8a961d720fac1f52361117634c83e708ba47aa910c6490c9600a28f9c3df061e47cc90491fba3f6217a90fc4b50805487625984a70bb548563379214a43715b42ed4e8b87ce1a5c22e8e8aa4331a248ce4283853e0a0c05b826aa42f234444f863890b307fc02f80938d1e2162048c6bb0de5000604880010125485622986b6a4271a448c3521187ba48328c6c269070d21468c68850a41f00cc2bf520d80660fca905c1ff0d1e0c3c11a520983fe1a4411a52078602152c3af52058d2207fc1ef91130eba19342a5870b081a0a44901c85f23f608ca900c7d923ff20fc430919ea3fb0f7c346854f0819)) (q (ReplayFast.packedGroup 6 0x1c9639284de8f3717a43cd4237902208da392cf1314623c4218ac315033518d603492188073096401c44698e4a491209bc5e50a8100e60e6841f04aa00e409b8f9d1f56464c7e1845f1f96480c3ba86a324623f6a09bc03904aa073420f81371cc6399418285490c6a39a209bc03904aa073478381371f2a11a43418f9908be1ef2234c2551f2a11a47cb865f00c6107c3bb876d0ee63e6c7d18fa108be1c8c7cc92451f3e19968ce87110cc911a623487bc826f095420f884d026e22847d3888d0a923ecc180875c9143117c7d492030ee21a8c9188fb0826f1a14031841f24320c1440890e510be22ac8cf8777026e117c7db92730eda1c447e4877317f23f1209bc1371f7121360318255083e1154234884d1f4e3ea444688a50a923ecc7d783010d3a1dc48a58fb0909b018c90c881110be467c3bb8fc0807309540e6841f1e0e00e47318e6d1cca1a1431a8e6924ca1db42a48301236a399c388877311411b068bc919e8c6b117c931403984aa073420f8f0700723b9476e8edf00ca1a143608ee10a9218d418088c524f91b0677282551dbe117c3bb8ee2807309540e680990152029c050841f0072385470e84731c3e33346658fc31f3a3eac033919f114a21342a488611fb20c041838813033606647ee8233028a1a743604e1f9e0e387c7cc8f951f2e019c341919d22f222ac93987110eda1dcc7cf8fa314623e8270fcf07109a387c7d38fa5233e197c2a4885b22f20c0489888ab033649cc00f813d0e263a8c7d6803d051a39aa70fc0651c42066c18082351022387c42f919f0ee614dc7e34e2180ca04f470f82350466024c18082971c4139ae1f8848d01b538863b98e21233e45e445588a124e61d747de48a19e0e1c4c3ae8fe71fc63f844508fe49c431d747e44e1f90162044898885f233e3edc92a8ea49c3b385401c8255039a0264054841f08d238746668ccb1f863e747d58fcb00ce489c8cf88a5109a15247ee88611fb20c0434e88130336066411981450d830a4492686090bb61b043854e1d84aa026405480a70142107c7838e1d1f4e3e54341919f0a9245e418088ab0336007c2b28e191f59387623487bd08d2026405480a70142107c783884d0eee3f048cf854922f20c04455819b003e15947e68e198cb61c4c3594e158072073404c80a9014e028422f84551c2a445a70bc5e7096d385600f813d028a15042f580d88f7b1ddc7cd41378eda3f4c34282350ee643947e888ab0e4649cc92287111f9d00e612a81cd013202a420f8f071cd6387470b8ee7026e00e47cc87bd1f2d00e60ff8e6f00720f747db41379c32385403388a50a92387c3b68301118a388201cc0ad00ca21347378fb7007204da773c41f0152387423487771dcd385e7d38f951cde385a773cfc11f3639bc70d4e1d9f863e7470e8e6f80ca02b408c919f0a92217418087df033207940764e6b84aa073404c80a9014e3c1c22f84551cd504de5fd884f21ca1eec11a81370602066a735ce6b23de3a5478081b31e1139ae93f9117027a051478185410bd64a044eb4e678d6649cc32e87771cce39bc2998e6a839b09140e64ec782aa051a5fdc039245d2fe67e38a318e4649120e6c2590399233689383ee839b28c40e688cd04aa48f2518c255064e3eea31acee51dba3b9c03282970e2208cc40690e5116e22ac31a87048017002c07749f98092233e3378402839b09640e6484d8d0a1a447e141cd9e0e47b403a88d724e2107431d884d1e0e49ac0e680490806120c93a84e0909b3c1c8f3807511ae499a0e6c84d1d8e27e44668245039a48f2426cec713f22134466812d1e0e233c518928517f213ec5fd52638eee39aa902c3bf03e1464e18285489d8f01d419388d71d8e07347ddd2051e013b1e03a88d724d127e678389f91f76464c7834a258d2e48c24fcc25924da3c1c03a88d72516499a426cdfb1e0e27e4426927f119a07349318a251e061244783927f249a45ac0518a2e944b01d419388d711c60c947638f01144a3bfa931cfbb23273c142108f029f7701d446b926a80171f7c005484d909a392a774c5d10971213612c884c8f7b1a0c03380390f7a48ba426cf0724fe21344fc8fbb250d21364fc88cd00ea0c9c471884c944b0c140518a249d8f3b9476f876d1dd1213642681c724c521367638f0900c63c2c74a8f031bf63bfc4268139006a0f7405681ff25053eee8c9807511ae3eec7dc84371f9527e612c89f9251707342998f0b1e021dcc7885289880619e42a149fd8c0607ca4fccf0724fe27e44fe928781462334518ca31250b3c1478485511d8d48f677f8f01247a1524782526f9e161ddc780523d860a3b1a4fcc9fd009223347838075064e238c938841d0c76100c24184e10c1249a40e6927f014627e2901d203247949a6193926893f30c944fc8a31144a05c43aa8ee8a21f01d446b49fd812a27f446b866f09be43ee34a86b693fb3c1c4fe807523d933166628cc70bb539c61de910e93fb3c1c4fe840523d9284630481f293fb3c1c12a8a11064e27f47388e6d0eda3992508d0fb1f8649bc29987731f8d27f6783927f0092233420e832724e2192c31d8403090613842e4824504aa028c02483e5250a00a405d8267142127e619289fd13f21d547d9927d1f454a1612a82450146054c0a3837306f60aac508c3251e023bfc93e8a11052e) (ReplayFast.packedGroup 6 0x19d4024846726494c6698c8c90a2ab0f9c26d4c3b83c2078c1f28049005130ce0f081e31866455461d52198bfa486261dc02d006630ea64acc91084e32523edc66b0de6191435b40c38fb6030a619c031005a30ca984c05126114cb63e98088895719d42558090a65719d4992532983c2077c2b48196a64f19d423193258956100a991c7910a7d4c86030931f836a023a910c1e103c6488298ed2091022217c2075315a62a085a98dc049008a150298ccc95084a328298bc495087e0fc298ac8050fae22d2989c3f110a20232988c5f725f134061d383ca987f30fc249848f187530fe61f84951a0103862f6839d01c14c3e33a86730a7d4c360c5818f00514c2e28c859d0a814c2617992e8a60f17d495187ef0c214c161df860703221272981c3bf02fe07c2980c607030207ca97fc6070302127297ec3bf031a07c28b4d169096d4bee3f886148fcb185409087e511394be60f582818fe2184213ec28106ba09f297bd0c3218e0ed496481eb0df2038c27252f58a321814208859d23b615e48eec74902c24772979c3bb0f6d4bc681d8dc9084e4172977c84307914bb61c592b2a5d7140c8b552e98cf608aa973c07b08394b9611c8324a5c70f24970c3d10f4d4b7e2879290a5bb090c15552c18bd24b0296dc81d05314b662f09124a5af097c4514d7387321eb46b952d5873244ca969c8e525914b461ca835107b549fe2f4927ea59f15d44718320a59b14248ec52cb8dfe4b261da85fd0f514b1e16d8832a58b122c05d52c389de4482960c7ad226547de32391f6a57f178c3c751a98ea20b148d487a6a57b17a43d6927ea5771dec8c287a690470a743fc88229fc717947f152b98dfe1e9295bc69d0e154ad636392b384be09fa8aec5e322b94ac624184b68837106c26f52af8bfe18b294dc48b253508f611e91bea55b0ea4946c5f925194aae3a792a987521e9a953c87f0ab5495689087170b72495445e52a5a1864a8e2fa9144a543143c2f386288193033c064529f843a0bd294ec6ff0f5103260648028a53703e405d5299a2021e3294bc74902c20c9211dc23b063d4a562fe9144a52743c43c752918f6218ba947c83f092d477e2f291dea51b1d3c3d3528b91a64492943c21d05ed4a1628c8578a507105c32b52818ea22f8293fc50923a949f62e091dea4f7168c8b2526f82b60be2936c5e50b52477a935c6ff224149a6300862aa4cf13cc78d52658c0214242f2862ca4c72374439860ea24344843d4525590de126a91ec60321d148ee8e6827aa2db1d54162916ca1a70f04869522f8b0e185290cc3b50f4e480e86281eaa3db23948f3c8d5224946d6888878ca3271dec8c2c7cb11cd45b68d487aaa2971d543d35145875e1d443d3510f8b9214fa7f1c5ff1fc5434e07f91ce9fcf16a47f2c5e50c553f8e2cd862a91b31f2c46c487f90fe23aa41fc83f11b93f8646c87cb0efd3f7646d887109353f6e2a1853f1fb3014c9254eeb8ce61d1c32686ee9b3b05843a483229ae70edc1a583da9ae31f8c3fb406b9dd635cc036806b1ae135ce7758d9d00d235ca775c05d00be01847754fd180be10c4348808f230a10327e7c461221d3f2e03b90d29f931a441194fc7827e0b5a154c07905513f1633080310fa61f448a690e5110a086470e838f04be209245ac08f00b20002412c68500be387411a82c507560a7441088248aff00cc0da88b50afd2226017923710a222227e1c115230d3eee0198f1091a320cc40a827e8fd7120c2014637805e3eea142c7d10fd643943e981ff1dc60c1409c8637045e23441424e2188c638827e0c7ff0431387e3348e1e9f7b181c8684fbb887a0fca7dcc033011d3ede016805b247522c60168681023a1c44458808c9f6713047d8c5630abe176a0a6c14d04313ebe14b8e1c9f5b113c4474fab8346023a266c52f0a46130c26685da8ccb1a043324fa98cde1194447c04f111d3e9e3378f0a913f134c44f4fa185ca3e827d2c66d0d6d3e8e33483f09f43199c10c4f9f8cd249ea7cec689005a04748c34f9b859a0c8a7ccc13d09393e5e345805f02360a5c0468f95a32208ca788c08f24ee1f4a785c45308053b9e0e191729dcb0fc489386b2807b00f417182189dc701a418282349dc30b341de83229dbf056c8674edd8a3246ba752c5c90c511f1e42b87c704313a8e01f866924ed1fa636087fc828f14740a3414d90061fa40a64e6f8cd245d489583f29cdb46a43d24e6b8c0a488a734d14d06620862733c6050aed39968a682189cc7182424e4e21895a144a70fc03f07e53876342823285bb1f4c3e8914d21ca08648ba8233046a0e3c16e825f07561f2441683129143182c3db453180be48da154c2a90d424512293c5310a4d0a1609c81a502e502ce14286bf01651c963088837112511c616682f4849314f417b41cd85aa468a079c2690cad03c62e485d109c1001e079800701e100e601c82491142101401c81cd1e0238742388f090eea1dbc3924e1d9e023c2c3b687731e26332c7884e158b9e176426e4ccd880a137a5fcc6450ddd228601c81cd17f2333445082491f4e1db43b98fc91f8e332e3529230816702cc1354bf997f2332c7824ccd999a3f0c2388fc0999b117c2308fca914322840e64ccb839a11847854bf980721aac124926e918b16542c38ab49143117c784484d877644523dec48f22d9))) (q (q (ReplayFast.packedGroup 6 0x501c5f34ab9a5b6087478a88d5075209b416c838d27ca3e4433382150ffa20148a690e50fae22b4a0f825704aa090c7bf8d931e4e00c402f8e1d0d0a2ae4043876525721aca55ccab90d62023aa0fd3dd1e75507698293911669506e54093c3251a299c559d30515652aee9da8abaa833066ca0bc2cf027a0bd2a0ad3dd079d504e1c6878c8ec31d8465e541184820aaa411c6ff10454b6e9fd92daa81f0e2c571540d86224342a05c5ed0f4150263db8f3aa80f1d4495c4295852a1e92a02c60501014b6e96d8b3c8d8b05dc188441b8e1200a487a841a84d309a43625403a68215e2976d33525d950062088474a7ff322c3e453fd868e0b349ca53fb8f6e0382110c22105f54fe6363879104f6083417b53f79e663c0413b8dfea7df17b41ce93eea76f1d0c9db53f58e86441a9f7c7430f414b6e1a992daa7a31d44588414f838a12720a5c41109bd00160a7800502954b6e96d838d07524f4416693ef07994fce9c493f1a18a07a29f7c3bd1082431c86193db159e17f46ced3891b3a07a29e8d3d125b512f62e085d109794f461d4838d079a21048618b1122962cd49e885fd27da2b3a9e8c3a9071a0f3442090c327a1437e1d490dea7db060496053eb997632f487c53e9892a400a9f2c72b0f1a16c49e8d14516214b6e9e893e515ea0ea41c683cd1082431c9e18acf071a0ea41e6884121860b341df937302fe08b419187490f4e17c40fc80e325b54f9657a93e527a109963c28265070d4f961d2838d079a210442190c7218623549f593e527d14fae16683bf02fe0c8c3a487a70b621e347d7c72b1f5d4f0e2fe93c2a7034e0414d53d196221e1c3d993d0a1bf234c46f938b21bd4fa699d8acea4bb05f492e53e78db2097c13d53e5959e03a457a52dba5b62b8a881d1030fed470e0bb8146862304348e1429586ca0a5418853e3876207aa91ac8d50f1d43d608792348217078416790f4820b042c08253e182b60bd29efc72b0f194b6e1d28e7704be4b6c42053dd867e0cd454d53db82fe4b029dcc5eb27714f6686483cca7af0fdc25f53d5874a0e9c5a953d382b60bea9e8c3351e754f3e2ee90fc820b041401453cd893a43fc0cd53cb85a21ca24c4c9871312195a9e4c6d9172d1b1624486c4a78f17ac1fb939f0a7d4f162f584b6a683174426d4485890a121c13544bb8b8e17649a084ba81e7442c0798386a78703a40f548b38c7e18ec3af4801916620029e0c3872216099432b515587d245529dfc01f03354ef68738218a7771b5c7c353b987ee12da05bc0b704d54ede1fb85ab0a894e962f593a4a76b0cfc79d53b38a3614fa880c3a322014ec610c90e704694ebe1d381eaa75b13fc8b053ab89fe491a9d4c38d22ba228c46f836110960f329d3c3bf070d4e961fb92b0a74705c42fd81e8a743212c9c2539f8ba212da95fc6d7257d4e5e36c8f86a71f18142705361882215f2142c069050949ae1d9926aa6bf015406b533d88564d7a99cc06526794c863429338a63f017c98f531588624c8294ec0372629222621d88888ccb10ac3324f0b87664a724fcc9f91e154d1e3339360a50f01849a348b5805a22d27d7c39b250d14c622385309f3f017c7d74e6f806e3e7a18ac03f1cdd050e0a183148acb013c2b24aa98b222aa228bc3e30a2d1f0e10187c28597080c165483587c220d2240c3e109014e262fe9396a2970ebc8a553838c024e3a9b8c60127054d562f39370895f04c42574fa3807e3e8a9a2c69d26a93f260368fc8a65301fc994520f887a483a879c3bb239d428e1c690f2a033428c3b2876d0ed64062960c609271127e61f3934491c70e64960446b88d627e2040c08111c5472e02a91caa7370ed486390c327354e761dd92fea73717f49cb81e90e9205842bd53998bbe13bc3095397876a1e9a9cac39d02b61d0c17c5393847246fa8a5c5f922954e462fc83a90e9e4b849c2538f89061404270538d87160f1a9c5c5fd218e430c0f483090f4d4e261e0811103f14e1e2fa8610a70b0cfc1e75205832248129c1c5e70a02189a3e0c7c103d14e0686187a90f4a16ec1868832a6ff17ec0b381e8a6fb162430a537b8c124de608090d0a6ef18449bac7ef0f4d4dce0bf83bf063d4dc6241850109754dbe376879ea6db1f3c0f544b18bbe184a252c4a50962176a70ec05f1c393c2e33784531e16020446b936b8bd6120c76e536980e204f40dd819aa6cf453410b53658c4a1eba9b1cc2f022e312a9a7cca503c60a349a7536185d208629afc06d0cc94d7612682f8a4ef00fc93b518ba31608ca9adc4ff23a14d6626382aaa3433294025934c87e319a401f83f0914b01b4452512b803a46821f8c3f1225645d2995c465265547c601e81af23e2201201ec66900794d5e32f83f0a6ab1aec3855353889e4caa89bd1370f1d4d461ec87b0a69f013c25a80de895f0a3425780dca69b078c14680d6a69719ac379532f83c2078c997523790a248da0a6c66705d205329a4d0e722e94d1e213919ca68b07840f18207010200a28c7d18f22e94d0e2ec85cf03c6077c08982a709b54d062ec85c703c6037406b804f096d4cfe03a8049187611543218402a67b0a5c3459198a67717f40f553398cb61aca99bd0c9079522c6222866111614cd640c8846a66717f494a90c502c93e762168f9ca66306ac2a88fd0a65f19043218028a64b) (ReplayFast.packedGroup 6 0x2064581838f02e62c44162832d2986210486188330b7607769e892a882e72064581833b02fe0d341df830103420e9412f881916060e3c0f2938d1082210c40e81f101c60a7414c94cd0e060774639806902e6478411a4a91895e2c7457a83a510322c0c52a8339271a210c12f838f15222c44162835727fd2a46a0e8b1c94eb2f2419f8a9091a3430c785479f81c64812257c4af16fe2e7c37f879f07b20d24a1e8b908f3f2dfc5cf86ff10322e1c3cf8b9106621d44a30479f96fe2e7c37f8819170e4c145cd874f0f3e0cf4a388a748f3f536479a44afa8ba2ceca3b8399095e0d241ec93d10f3e3e4c7c38ab91f1a1b9495b44af95ea097c40c8b03071e2ceca3b811529b62c441628331095e46e4468939d191645b459a48d18bde2c44a2e839914aa4f449a288d0895f517457a83b316760e6425786c70db62cbc2f793d111a33cd43d091b31e7112be12f827f11a220546788ced186e207425786bb01ba0a7430484830e16038c34f84dca9b7517440c8b0328e22954982833d166a3cd43a794d9914e3ce23cfc6c70db61e7c59754d787660ebc5d554d587320f6aa3bd4771679533e11c8e70a8ef51dc56794cf28dd534e65e94d199764daaa67cae316761b6440c8b03076a0acc8518b1ca8df51bc57a52358b6248d2a3bcb3d28ee20645818b1d06760f3c42088432186235489294678b62519aa66c25f074a0a643e4822d05864dcaa33cb1d0752451494694671621532e19d83caa4a7012c92954c985a64e4aa63c51d298b146c16b54c387464e328b6c3ab0dfe17e48b654c1845a0a6aa5fc3af0eaa469c8a5547783ee51daa5ec3a7079952ee863933aa9731bfc81254b7830e52d630291f4a9670b1447288e7105220bc3e582eb0626069c3bd53a3875a4e8aa2fc63b0e8d43163368746903343141a28818a5b71dcc65048199032431411c83bd28be07dc56750c5903207dc96d8acf076a17f45888a5527a2431296dd2db05662062a58c38b04f54d769ae82fca95f1394208851280a30be402882f6a95b005c00680daa9571d7481554a98046005406b548d8bfa0ed40f4538b876a4e2a99dc3b526752ae608a80dd291a2ae29eed3dd16394ae61e590c925714b6e96d8b1c98071b8460154a78b66156aa52c3a3078d2aee3028abaa947167428c913b87ee44eaa50c6730de108a611482faa93f43843d452c584ce4b12862d2b9218a1e9aa4ec4891db9526e33b86f0a9331d543d5518d8f0a4632a4bc7070e12195aa4ac5190b3a17ac1fb853ea927191437854918df24b22a47c18d031200a28a9c5eb22a54eb624193aca91b46e45714ab987b2384a40ccab9022a0b041a78818a5db4bb4a45487f90fe155a290c5210bb5503630490fd2819522e1c583cc9a8f1b6437f8d46a507138426f8489250536762fe83b5218e430c6ce54078e9216029dac3bf06414e9e03f819a84770efc11d5255859a4e9a1b3c3672785208e074882327850d9e3fc8366890b12141c34d7181d2486208fcd71023d206655c811505822bd455c8ae304be4ed41ce878110322ceca1383b30dfe2b3c0ef83bb0c1249543d090d101c60a0c14e838710420b344749407162149562ee85ef165e030436d9254a68b1d4419b8f39268a3cd2a3cc8eb0ff24dfa9dad479276952261168320a8f32ae4a3bcaf515c62cf459d86d90726097ca3783b30dfe0eeca3c829d103e208446a88e928ee1e3aa3cc6ff0726097c071947921864e04a0a8b1128ea2cd2a3cc6d9102a22eca3c5381876620749c0422182ae0882a43c3a90799065603b8194852b0eac861882b052a20caa42c04f238d4ed658e92db14aa4ed458e5483a1e20f328d8d1b1001a471a9dac7b3276920663a18818a1b31bfc1d990d91e1552061d9947f8dfe0a72a3ec3bb21a151ee24193c491b71ac438d481995ea1cac55c8b3d15c6517459d839304be0ecc36c878b11a6236c40e88190f9a0a74a3cc89b02321c5aa3bc5b10f5151d6303819103f151ce351875aa8e31824874546f959e509c59d546d8ba617142a04ab985724fec55c546b8a263da23e0c5fb0f81495627983b30dfe4952a34d391159e519e9828b34a8cb017c11a423d830608f2a31c3ab280d518679c91f91e691a861dd83da84cb1a84132870aa8bf17f41da82cd064251449f9c74902c24fcaa2ecb3b0dfe2bd2a27d44f0fe9516e3a491f4a8b30c445084ab985722ae2a2bc74f2431515620984dea7e30ed42fe93f12591514e2128dbaa8a30b3418f41b9810e165c0dc544f854206e2a26c4f30935512e0d38d6ca8931824a23c49d00ee4342a22d0c3229539b618881f086070c0c73654438822510630284daa87f010c05554038c0a500aa1ec7511f1a47e47c9543b8d2e1d6a007c00f022550e62cf81d2a86f13e4a1ac6b10e3150ce2fd83b5229605c49f8543187664a32a17cf6d1ede1c347b5542d859e0e1a736c3ab060e0a4c736542b8f5e0f6a362c609093a1b148684ab995722c72a14c70b1f19509e1d8941ea84b01c40cd54238e921eaaa10c3b707b5507e37f93c3218a4b2211dc18d04752ae61e28ab8a8370b0c17e54158bf23c2a9f2c16109394ae62fe816495772e942bc4ab9a5b61ed455c834515764b6c65e8cbb21f20ea41c683cd1082431c86193b528352ae615692db0752505442090c310861ed455c8bbf1812)) (q (ReplayFast.packedGroup 6 0x55364f3954b87120cec9bc473f8dd21cfc3d05549876a4a32a65c3892995551e2f985870c2154aea9584deaa8b0ecc9bb548990960f3a2a1c5470a86114490f53b782b64eda98ac03126294d1e1a6948884430d4c11051c382a6470a962c03b268d042608492c484d31c1c134554380623c1a16ec03b05b94bde2fe92f6a26f178489b52cf80fe4b3aaa0c3af174d391e2fa8e470c2154fe2b4952eaa7b36bc21b8dd2a95f1654a57553b87261e32a9cc157044a0bd2a9bd0c32861092612482f4aa6b14cc17c54c381d2530aa99c78f11ba21cc9c35531874e4dfa03ec07d23794f8e07493e287870f0c1c345c98c0a15e2272c5c909c954be03f841caa5b005c00680d68fe31fc4309552ba71e1072a94c78f11aa0ea49775507aa0a36bca838dd2aa4f0e743d054c9a99223aa9bad3750c2554962fa92a8aa470dcc1b482f6aa4317d41d4838b22b5547e2fa83a922b5547630a85b5079d546e24a8e04aa330ea472955178b9a175c26d55158bc227caa89c5e1165554462c895109d8f147476355118b2a2752a87c5df13d51cf6168873caa1b10fc81c525583be4952a85c5f50c255416a829045084e41a2a84d5051b5e541e2128dbcaa0b10cc21f902eaa070e34a4355018716521aa7fc591128153f62c88aeea6834d042c054fb8cda19c417b54f9a192522aa7bd12f0f1953d63a88b0ea9e74c1c56253778bea4dda25bc5ef096d53c61da9310a9df08fc2bb54ed840a081c12e461786a6056c30b54eb8b222fa2068c0d100513b1e1678ec6a9d3012420151a38bc2177c599473d8e7a468aa73c851263d4f061cd93c0a7d34fa480754e5871a161c59c54e387622eb2a70d05b20fa10cc6e34c3f987e3292a6fcf0104ee3cca02bc15700ad53761c5838d15cd1fc63f881e8850317dc14081e8a9b70304565456d8ada227aa6cc1810b4a15e2a6bc07700f25142a6ac5e12825533628c8edd098215e2a64c8730c25531e87883cea9070e34a419412a6db17dc1d3936ca9870ec498854bb8d16138aa5cc3a51cee522c5a554af8b0e29ca97cc5f7074e4be2272c5d109c951fe43986148897164c04384f708954efe00b93bea8eb0404980546f82024c0aa10c48301a6140c74048db89d6236a9bcc3a921c3438494648d191a24aca969c3bf26f546a61d8937ea23f529c89248d191a2205251dcf0b22224afa4ffc60907764de23d5c6ff0bfa076c16283af27e6097c47287f3103e1eac0f4830f053520f6888878e860705cc15f82b90566287c5058a17071e0ecc12f830313fe076c2fe883d069246a4513483d82e60afc18189ff03b60ae450582b3142e097c1d98a3d143e0e3c51d8a27058a20f4476946294770afc15c82b302e6287c18189ff14760e64a104a3b82e6285c1d98a3d0dfe282c51f86d928de4ae4969430382e60afc1598a17076628f450f860907760c0c1958349144e12741628751223e518a181c3bb02e60afc15c82b3143e53540b98a0b142e097c1d98a3d0dfe0e3c51f86d928de4ae4472881f1e165054a3f829b0b7628ec071830328ea289aa4fc2c527e5526633d8746a3e300cc8f8512ba2da44ac32b400f80de003c0554a91803e065253aca9114e9007e00f8019022544ae895802302250b5e39382d6a83b0eec1aa83daa5175074945548982f25322a3cd0e1229546168c2877ca8ef20844749462a7cb18249f2546fa9722e1c81154678776398a14ac3af05294f0e1d993c28f171b643c542eb87120baa851c6d921455186302939a975706449604ba3851a0b020c7cba3065a2eaa041c18f0832020aa2ec38d0f1d50f63339174a83b0e4455cd0c3157216ec8a253ffa95a50fa8b8c6a322e14fce12f838f0f911e2e398878aa7cf038c26f53d1876a51e494653c98c0a52bc9c7536f877a08e41da85fd27264fcc1905345876e0d241ed427b902e1f2416f827aa5731b641c988d5257216dc3c74b87a2461aec5c352b984be0e4c40b87c905b64f9a92bc7f30fee1f2441082c329120a62601c1f705812e7e5cf8c0517421b6c6044b9f973e1b5c9e44b9f98062e7a8f0c39f26dd46e619693368c2f16ac30b51b3873e0e1a8b6c0210036044a37ec6fd0d5a1c62678c5b123cd33b6197831284cb531c2ed417384ca0ab40b94c8b87a24a52639c3b5257116fe2df9256986f0ea4a4f445b88b602aa5e8c16125812e6e1c48702852b17e4a4c4265a8de2e6c1328819163a2c0ca6b829515e92ae61628ab8852b0e241e6884121862c44162832d0ea20a542dd92a884cb2e6c3db8af502e62f441cf826516752fbe9828bee97a32e6c57a8819163a2c0c59e83911cee1cc4420884321862354a33878c86374c145e84265877e0c040ef86ff1f1a182424e90d109ae133c7ae8f6909f21524793831b04c92e6e15c81729723010c06c4b878c761c2a5bfc169297d2ae63a8829482e705cc5714733a9762102381c3a92995077642090c3251905ce0b988190e662c0c58e838f0e062b3c1d383cd1082431c8618acf074e17f49c4933b259207a43a480e30df20584a6781dc9047431c861933b2592038c41148b988621a4445c4aa386ae5022548c33b067a2a8a411c6f905551cce15981728e5b1c8c3ad470383ee05ce5718173159e2bd459d825f0762208a31cc72d0e6618e2257c6990cad05ce57184af15ea2c7454883a504be) (q (ReplayFast.packedGroup 6 0x93c3c28783040a05d43a487ed186a337463d805f10b206a440588110fae1aa468483dd0066023c044956f08720f9c691834105b20134115821f099e195a115c68f03fe4ba41158d3f0cb219dc38e8d39242e1ae42638d3c809b013462181170992314a1a0c859101e20c4183878106820f143d88d448d5309443b4876f1a7e14cc69744cf84a2337402f8287188600b40448117023a314c69184c9099e1aa261ac76d02e9138e3c2878109c5308634f957d1a051fb6128824f0eda30822bcc7850f021c3461184e38512526a0bac25106fe0de418f824f0f0605d427194731851138e1f387850bae1e0c1c285cd0b8a08142718cdd18e2338402e81a90d4645c4abe87630cf6335c2b38cdf1816336c3f687d289c7017c27186a31a82320431a81a910221f5c6058d0f0af2111c69a8c0d8a66562a605c43f1f71138e02f83e70f0a1e0c102957d0cae19ec271958b0ec6159c3c185cd0ba61d6c2bd44e389c61e0c63d8d411a1234fc0d487630066023c2b387d31a5e1fb6898920e89c71e0c2718d411a121d8c21e85671a5d138e3c18447087e343c4038d0682eb09441bf8379063e093c3c184e32afa05d4ac995912ade563c3b195790a961fb4219843f19fd1fb61278c0b183105d6035878302ea1d6c61441758fda05d460647ed8f061d6c6404175860a06a40ba888b0c6a345a0bac783101e20443f687d702ea023c2a580330ec6343a606c7832b01138e127806b04a20dfc1bc831f0cfe138c66e8c1318e233646708433181a1f448bc91eb081930360d48433116a023c61a802f050e3164984957a89c7093c035825109c61a746a08c291902347c2198635035220443eb8579916a023c3b98c47005e354c143930918d5138e127806b04a20dfc1bc831f0d52138c1828c0d18f61d7463c84330cfe17342e9854b0af2103442d91310ee631f4299920d18ed138e33f8251049e17342e98235101e20443f687d710be1d742a5857918c6345c63c8c1909c606a462e8175087e14d467f4c63849e1034605843318f655bc271853518c5302e1278c21181a10942718c170a6a302a5d4c74f1751564e6148d1f084e343aac8cc1319b2109c66b488d99aa31d4672888d19f1563eac68c1f1a2a109c683558dab1a305c2188cfeab1b108c21e8c18a8771e0ca1d5573aae633e4ac5c7731aa555ce3b69572ab131db467355878eda338a6acc7b519f733ec3b68d589a07131c68155859926109464b5583ab0610ac21b8cfeab0734442128d02ab031d6c670557f8eda347a460c45f0ad2070c460557d8f0a1e0c10283e50cfa195aabdc77319bd55e6341868519b155de3bb876b19f155d629995738eca33d2ab8cd1d0a663452ab7cd171a12109c6104d0d8cbe1974686530f87324c3aab6c679219d44de27786d7226d55aeab58a410dc228daab5c6db0db228e2371c70f0d7209dc3714ee99dd2151a8c5c685231555a604084c11db9543e1d485e12a1d559e1d283cd06ba0a72ab2c6ff1ca5558e1d385f722b555861c986d9226d529619a94a4aabf180c1dd849ca2a3120c8a843f58cd20fd2aaec06f0155556e018808ca3371a448cd421b807e086a970c3a90bf24b84a8154c9a9924aa2aacc5f70c261fbc9c445c38ba2170c29f4bf78bfe4a12519cbf7146613a451b4bf789ee13c45fb53758bea4dd28bfc5eb0a7d0fd68bf83f4945f13d427d8a2eaaab165430a530f8f5a1e72867c5e50b36433a90dd30f0dde1e1490d5553858a2dfaaa7c50522c9545639983ceaa1f0e349c393771126227446a884b28261da41e5526f859a0d1c93748cb9196504a8e3c38d0db24a4ca454d218e2e28963e68896882734844f395150f02543c30584130dda1edc4ef80e119760e2c4f1833b26f24dac4f644139a42279ca8a93ef13c60e2451284132a1e13fc8e35081aaa20f2a690d51521021d444f283b70e923484a878a2508261e0427f936b296e077c1be951113ba185444883491b39420669095152a1e1e04840938913ba077c9b55081aa1e289420988eb10e613fc4f485910c2934864f689f10b0e104c2a185b11e16555a512c4132a2a1e04a8785dd2a9e277c88386ed256227c41fb853313d216443588d2120fa4dac51289ed0e9e4202aa7d54f13ce104c2d8826d2aa61b1caaa89f0aaaf0acc4f05555856649ac4f05553aa2a553c4f3839908261e04a8785dd25621e8425d83f70a664dac4f489f113da16443a786b12102289483e51c793d216448e3554faa1e0ea420995150bba553c4ef91070dda1d0c95889e307ee0e2419d89e907921644aa8d47f1091553e20995150f02543ca45884910e648bc4f68c9926d5471e30a85b50e05150e3f786148827104c27395152a1e17742a19552a3431d3c4f6454389061e0447988f707ee458495886c70dd21b948af86570a36151c29f91a10a4e16742d5860913da553c4e444138826139ca8a87812a1e17742a186c70dda27c427a89e909060fdc8b091c713da4dac8d0930aa38f1d3c8e3869509be4904071921913b9471e241916107ee11dc23980430b56471c4e4955123a1150e273950f0bba4ac41fb95528827150c20995528a87139ca8a950f0bba150caa9c9e909ea27c22a1c4830f0223cc47b83f70822458495889ed0d8e1ba4372865722be146c2a1853f234216ac2ed89c92aa31824aa7d3d113b9) (ReplayFast.packedGroup 6 0x3cbc1728f0898f713c43094c778fde183a638cc710c92190463b86b698f3179c280916498ef141431849bb936226dc327864107d20fac4dd86ef0dae32946a685da98eb03047054c7198be25041f383e50a0a11ca635c8b51d9d31a61dd8fbc98bf317c635842f18d2107c324864107ca1adc7a14c6b87ca31a41f38f3c98d3317c211843b07ce31447a94c5f98be09647b58c69084a0f947a04c6987ce3d4262fc3e507ce317c6288c67aa0a10c4223843d20613196211842f1b610fd601f83f498bf1904324841f18be0f941f395090d6e374a62fc6410c92107c1f38c650846317a632c3e507ce107c32486411b5636bc21786b71b61318e1f383eb1ccd318621d8dbe98bf10ec35b8dbe8fe317dc1d687f0985b0f9c1f28c2c98bb0f048684c598c024552629d0e71f41314620f8c4698930f9c1f28c491e7a10ac7a14c49884210dc7a94c478c92190435b4c43887e514a61ec2cd07364a7a61cc20104061f2261acc211932326c3108f68985b141c05384748c43188430d90fc984b0ea41e54c218c4a32ec31286190c3e32f487e4c1b8c7619143794c19822e022260bc05b023611140464c0d80ba3032609c0610062463a606c0310352023a5f0c3930db217843c748b5916a3b2c2a98f5a916b15442a78ed8914b4a242a0488d89ce137a42bc5e9261d213e2e685d30aee304c6148c19183e0c1c2a78be09063182c3d7480f8b2a543a403c78126a11fb602f918a854f0a9c26e47bd8f7a449c341871324e51d8e34b822a8d53189433ec7810f5d19ee8c18c1b08663442332cd171a121084691465b8f061a8c403457980ba06a460544e399621dcc64744cf80661ef2026c2410099102e2b5840a895f1f4c206d1310681102e3c186a50eb10136126804c8683197c21f921084571e0c3ac875b0a960c04115404d809a0944651422ba3f6466a0bac56b0eb101563c2878307ce12ba026cc8f009a093c02a822b182605d460b4287824e46b20bac24f050e30643bb8c1f0ad20d043c18174850f1a1412784250eda30a4143877724e61dcc60f8579184e15ac5188c24850f1094036924284570154647804d0f061e0410287770eda1dcc115867b29320bcca36840b050e103421f9211109e215c87287d9099e15ac3ae8759060219fc351946519b1133e6708c6b00be06bc605440d8f0a175c1c285cd0b8a343c67f83e722e1102e32f865b09c6342a143c43300c2013402a8c8f0eee1db43b9822b0f061e04a4c82f3050e316466b802f035e3c42143c43300c251b43b682870d0633ec2b5840b0eb90a1ea3687810f5e166c14383010eba32da143d209101644c49088c9284571e0c3c08d0d1a66354c6aa8cdf0ad6491402f87591a9e1a8c68e866526ca349a02acc8f0456103426780550eee1dcc69940558a7a01543bb8cda80ab19f42198061080a55f4355824f00aa11ec9008433005e1d8c6308c5f243e489c6328c6b0cb61a7499e8c6680ab19f4219957d00aa1fb4017876318c204c414384ad244e46b46358c490d3a2294633467d836a06bc63044cf991e133c3b9853319bd133e206822b2afa323c267869d0a660dc41bf853526ba472c14482870d521d8c3f681a1035e19f47ce8c2c8fdb10cc9124763805a00bc61646a98ee6353a33ec4330ee6349c6348d4908c606bc3868aaa899f08ac2068c8f181a10cc916440d991e1034299824f0ee6309a206c24f0eee307a115c67d07ca093c64787850bae0e142e685c5040a08ac60c917106831db4614422b84560d042718d18868308ac647867d07ca1e142eb83850b9a1714102917109c61db47c2422b991e19f402a83e50f0a175c1c283710b9a17143c0837f040a1b1c1159171068214d422884030a664d748e582b9050e4d546ac43418b9a19f410283e50b8a1e142eb838522e21db4abb8d348457323c115957d0cfe013466c805f0eda347c34e8d1b068222ac45790e50fae08d47cf830118a2103468a8447036a22d40008c3d022a0a1c058935e881b15ac3ae4341a642111c3b99570845755f4271822b1a321c3468d869d2afd08aeabe867d07ca1e142eb83850b9a171410291710d3e1db46a8870d1f09087e016811d011905d63518758809b093c3c1837906fe0c7c128804d182a33546758c7500be1a140ba8cf904560d04671821f115e10343eb8ce518161a8c0d587630ace33a210fc78324e6138c889821f19dd1036342805f115622bc87291790fae4824206816918150d061278c1504a233ac115805f0f0a175c1c285cd0b8a08141f2867d22e23394921957d0d3a33cc2e6820507ca17143c285d7070a19f48b88ce500aa093c60a825119d608ac3c18781099e33d41a0821d2931133e342865d0ee24cf43598ce919ce1c349938cee8683173410283e50b8a1e142eb83850cfa45c4672930918b600bc998853319d108ae21f843319c63394351957c82eb093c0268c1519aa017c63a825119d60dc41bf91e510221f5c0ba822b088e10fc6748ce30a6a54d48e5422b8eca33d49848c5b005e3eaa0bac251009a33ac66a8c7523ca43944558685049e3054144817519de111470c417584a201346758cd518ea47944059131049e3054144828719de30e40ba8ce30456111caba8ce88457196c66a8c7523ca439445587490d0a22343598c21043f1c346794175805a196c98b404d84a2))))) (q (q (q (ReplayFast.packedGroup 6 0x24b64808cff12a900564808955121217d449684e70c26224486195250e92258c6318909120225542fa892d09ce184c44890c32a4a431c49c90bf002a154c4a740159202258c00a89a892c716ac1f2493987d624e2496c909075224044aa83eb07ca34fc2c185a526ee24b497c89398e9e25ca496c00707ce4f9a42ec5551ea10fae1f2885d07d6077c48483e52a1e258c3c085ed21fa181c4a7954b19d624b21f5c3e507ce0fac2c394ff19ca253a1f2c3e512aa31c461a83e512aa001c4d84909802a24e21f2c3e50b2a24224aec8411a010f9600a893907ca242419f895d11ef13eca8e43e587ca23da616c5e11a3130863db91e0946713ec30a49bf87120ce41e549bb871a474a346c6070d190f961f2890112a926c62738c5887cb182c1f280150f6e28ca1f2c941014e00544dd841f000e0f9c1f287b71f1a3d347ae8d93006626c24ddc0070a2231624dbc5c50b9a18b24d8c6891f8526a63db8f7493032244aa3414f829e1a824bbc3b526fe162497d4903876e240a4a3c3431cf1249e2fa8f0a924313ec48dc3b32ac9005615c80148eff3c947c582971cbd193e2fa8c7a8c9317d400e43e98b2a4c1a06dcc772545005606d88f707d224044aa80151122430c4ae85f51e160acc493464190e6555200ac01509ce2404a85895481b724044aa86491212257406d89410b26248400a84e70c9e19042fa95610c2a258c44a83990f961ac43bf85030de51dfe2f693ef0f4224b4395833d0efd240e1a18f9a91ff0ed49bf48fd8e9e55620a1c143070d0fa648089550bc20454324801509ce0fa41f294a9121233fc4b1895d2aaa44a444b86c70f9a1c6c35888fc91f3383478782771f01194e7018f0504ee3d52324c2bf05660054273890112aa192432988f9273a1d64493895d000e1bfc7c588fb8e9e253a47cc90311fe23e41d888fa9207246c47f88fb2aca240a1b3c1db076a0d9a48dc41311ff249c4ae9427123523f627f8940899717d493540db8a0e0052011c5e124c62f8200ac3e707ca036c00a8023014a16ac23a40159212005406d83e9000e0f9ca219241129e4f4448d40db9282311c62440239a46005200ec5950c2100564808955003a00542658cd6802b23fc7b0864f2696193c32086f311fe00741f383e520be40f48428425057e26c44c080150046036c71b88fc91ff251c00e8c4911fd251e00e8c4691ff26044d886db136d007615f80150046036c32786410de623fc4a383e5003925c636d926a91ff0f9c00384df01c60fa426d860911fe160c480895519fe53c44b884ef12ed23fe480895511fe001c1f384df07ca04a423a496b885611146d5490198e230840038c5891e344448ae485d92aa16a4638483d8a6e0bd2346c0ff18b9188641e92c8854f0e9ca454091874a0f3200ecf3f2a363d82003c95d0c92193c385809107ce0fa415380070c92193c38580911a5e30b42c186f9003a2552013cd210c29007627d86151122430c964891a800f001c324864f0e16024461686f91a5e160c00e802711f24b242fe88eb10e618842d489548c43104c30840279a5e0f9c1f4810309ba18044aa858312364b2447588730b56185427a8940803b34bc1f383e9003a040c26e8605123624249e8894e803b0fa41f288f9259223ac3fc801d096e1bb4691401d91f20f9c1f4801d0c0a1374071933a803b23c447c8649004e007432987591202065c3a7816718fe3bf464086210f5d0a9e30082a689b30ed472344cb89ea13a44df40078c92001c20f86410d6e001c0488c48800f193c32484cb0c02255426c86050e160a4461685830df20f9c329896b022a33fc4d48e61270e3d74448806721861d647c9868d233a21743ef92c9000d26a63278649099618044b5870b056e1eda4b5c4cb0c02349c4aa44cb8c92193c385809107ce0fa415340918c92193c3858c2d0c82132c4b586250a0a187c28089a90f0243f41b79133055a02424d4c61f0c4a26ec4d490fd0c92190435b83e707ca561465149a987ce0f9498c825907ce0f9464a496b92d6192432782b30e1525ae4aa84cb09ce1be44b584ff0f6e26a465e8cbb279d25ae2738c2d0b061924327870b03ee185444884cb0df233fc4b549a9946626a24b5c3e707d2394c97b83a912d526a6a8c89a89a7f0f9c1f28d1e9a5f0f9c1f4860902221372616cc5f185a250463883e707ca13fc23a80a707d20f946918d2f1a7b1bb425b4d2f92aa1ebc7b4895d09f623da691c64f0c820fa41f294a9097212fc2f786f0985b193c324870b03ee31c44aa86f919fe348c6168d2791fe193c324870b03ee1be467f8e53076a246a47fc8ff120613c44df4d2398e2255462f89b712da26c41da84ef1ca5347e054847491ff13bc47f4d1b871a4afa68cc38d2199345ea9890c91a01312662483e707ca3cfc7a784251ebd31462f0838d2ac528ce1f28c511e9928be51984ef145d34562198dac90e321c444b48cb86761cc43a488ca9a2316d41e54c95992a303a686d1e711253426a3f88dc9a070d0c1ed4cff8bbe251a67dc3bf02fe3e6a675c15b19d533ce3d78f8699df43c46804ce3872a338a675c3e507d61d0c2f6854699cf0e3494c4ce58c0e5362671c2cd06860be266ec2cd06860edc18f4c5187ce3d7462884251efd335e4d884ef136d23fe27d88fe99ab0ecc72341cb85fa072c17b4c7d9ee2) (ReplayFast.packedGroup 6 0x252c2fd93e1072a24d41d394f903d1079e195820704164dcc102892903ce02a449e82e70376061c0e1894b0b163c241718e9a85cf0e3c48b832b022a081c1058205237e45b449180e904be392c16d836683cf0cac32582070caa079c192923303a9079e05f892905ce0814103832b04ba082c9b989170ca205840c3894b0bf622e413b81e71b1e362ca5087911b25079e3558917022e04740f387f70f9a1c6c4ac48b9922e045400d8205004235ec08b8e4b03ce044c86382b310820a9c49a42e7840a081c195820b26e6068408a801b00420b941738eff1af63a5408b811d1c963c1c08984c905224e4c78281bf11723c22155c3bd055531ee1628cec98e71d0c76f4c71847239e2637cc6f202e1d9c8104c6f8ed21dbc84e4a0faad6282450686d7141d318e2f08b3e98bf31946d54c5d802e003406c4c5b8c0a10449ad41438776180ca23955f21e6077c3c0839911c61eb41ed82830285316699b81e898af140c9234c5582ce16241404a1182022842627c3c101fe07c2624c7b51f0d311e1d38c35913a212ca4544b189e212c2614c4f72aa9309e27885df2ac5307e9cd884095772aec26f81610df24fc260ac58902ce0ed41404bd78b1218425e7c6010a0218b22dac5b50c212f36aaf897921e52f162fb93e297170e3494983cc971310442e44b85875226fa226c55508992a2e36393ee800f180c8e78007093926e61d4937690a310e442849b58062017c9a4823493534d0c70a409f8f0217144d44097813e025c01449a98dde1bc4146916a85170a2c88549a3974a476a4c7c0330872017c98949798162012c00349738d761a7c32b496980b600b460c49639ece397c08d8d90918317f41da90c721864cec3d480e30df24e0a427c5ff24bd060e0bc818301a1001e0038fca907b001c9e04807800e523a3ffc00724b91ef600394588f07001ca4b476d800e4a0a3b1c0071cd91b1600386c48d53001c87a4311800e0c4220dc00708350416003810481e7001c079469d800e4c3233ec0072279032600380c884c7001c131467b800e457a32bc0070cad00a600380288ccb01740d480888cb71a1402f80310cb608d43328337011d19963308e690fa5196e02f86610062202c408914d0fae086419e808e8c6f0a3414345d380be3f144aa440b809201d422a841d26d6100a1c1c11b230d08ae91b863682eb32f440381750706102c11586a90d5601342eb85cd06f20dfc2e9865b0aea54fc190869f09c2230412e465b8ba60de41bf831f0cb61994299867b1a5210dc687467b8cf610dcac4467b8a66561a332c5d306f20dfc18f865b2ae5174e1bf867b0d561994299804906f21e0433e831f2ae61e042e987ae8cfb070c4b145d3a3b21d722bfc5e10bea4ddc308835929ed08ae205838302ea1aac4038cbd009a097433e804d0c4a326c6448c85191e19843b68cb7249e325c99e869d0455138e2f095328817091440384e30ba632f40ba83830afe25a43b1840b2ae51d8e026837f06e20bd40e78c6f151630440d18c548aff01341bf837105ea15fc3c187810d521d1c2998673009a325c6428c111926326c65380310f79138e4038175070614dc27145d3997a201c0ba83830afe0914354867a8aff0dfc040856706f21a9ca9f8323226a1e0415987b0870705d44038c9f0eee323a0bacca304b205d2183c30707062e1436b8b8887071b8436c8bcc860f2f3c5c586db17ad05d66518807060e05d460f8c15009a1e0c1b883790f020dfc1238383184e43147d282f50d2e1a6429e83212b1a213a1c1cc1f0eea30520bacc15107a091c613817528761da461443079946201c123830702ea20f4a1d8cb1196e1da464743079946201c123804d0ffe332418389790afe3342183c04d197e33041c1837906fe110c21e84311e0e330c66384c9098e19bc4da8055189e0aac667832119a60a5c183898e8aff013465f805f1982175c2e685c50ba615fc661866f12e63314913876319a525ce0268cbf19820de41bf89b500aa0c84669830713451ffe6518807048e00c44b98979135226d44dc8bc51a6a33e43ff8ce0978b00c44d489b513720dfc1bc8321009a0dc417b8c3519d2336c1728307178930d63b78c8e937333d46998cdf1aa64c7c8c88858936b0de41bf8575063e50ea4d8c9b50db226e24d4cc9f191e00c44d48d1d19b21ffe7d087ff263d26a60188061262a1f4c3e8914d22f23e848fe8cdf0ec6354a4bccca3100e3e9434b8c8f193e1dbc65b497392e6327c2188c9692e7328c90a8c9f087a324a4b6c33318e525a60268969198233441738c5692d3460417282e918b521467378851043d258e03880ab057e1ec24aac05f2ab51a7634e8cac900f201c65e4665ab061992466c8cd0d65253e939927711592506348806d263904be097943e82eb1e0c1bc837f06420c7c34b8174907b01343c183710f020dfc41e90c492731a9ca9f4909808a01c40dd80aa920318ec3ac48fb8672345a446c5190b3614fa1f5ce7721924f0a1f2c4fb22b5034600380cb01a1005600891e8800f001c00a83e50b3e317c4a043e7868e3b82003c015120225541f5890907ca001c4b689730b22552ca87896919d625e2003c8fb2432038c4a780071202161c4aa40079202255448485f5255223ac439800707ce223430a492d8b0e4dda00ac015125a0f9427f85ab1a7d)) (q (ReplayFast.packedGroup 6 0x241419f83a905ce43844a542e7878a0b9c3d88fe285cf257c0028905101e2542079c101222d0016079892f05ce1d4400242e781e6192c32a875a800b113c17380f3125e0cd44af83a30342081467b8cf906e20b642cf815b20360bec756872b000a1f9c44185990bc2339a2ccc5190a96190c00989510b3217fc2f2841f0a821fac2ed444f81e624bc19a82e70c9619543af894b0ea63ce21b8c6430caa1d1c494890b204d0b9e4af80f3125e0e34173894b294a511442042e781e624bc19a895f07460e3417381610302245c1b885b118b10dc64af838d01e624bc1d1833505ce05840c0891706e225440de895f071a529442190cf11aa4f7a1b8c5f718b10b9e4af80f3119625442f0844f125e082c10282e70e56056c17e836f06e2167c3258643138a151420581d085cf0e3417394d4919717fc079864b0caa1d6c8fa444f81e624bc4af838d12524494173c8df10965292079c95f0c861954079894b030e0b9c48b83a7190a1d1c494833b1216232c4a88ce70b4617fc2ee9285111a113c93d4c85840e082c102834728a20da49f048cb8bc20e3419d8cef22490b9e0799305129503ce4af8207041603cc48b9373247a05fc1df834712a20ca449485e10b0e232a079c2e7068e03ca63fd12f2a8d0b9e2fd854b12be0e341738161074e4f640f44c31a38217948874c118bee05925e7c905122e4ccc49749c58c9619543ad857c9383376c77c81a31d7d26c62fb85951343178430849978bea1ea24c6c25f0dfe4e024c3c92f0ea6252a486c5e1290502fe05f899713420ce44864985872644da4bec52324390bc62d382f09227244c4c6898b12bb1b5c4c149158f521c3c30949139226271c36d89c092271b8436c89bc921f10dc772490b8e62257a45cc9c50db2261a42ac3bb0732442a411c5e7179d194e103801b004a082c0cb93b50335189ea5e89168b6b257c36c891e889f190c0099353089e3eb49aa84028a170ef441143f3923e03044a143678a16189a190c95911e6507c49142f18c02141431341198f924bba05fc0bf065e0cb448740bf92160ccc4cc40598a1618ba01ec1150026008402c8119007a02fc06b8dff04b21dcc70442e78c96081c32a8759064902fe08c8115040e082c05f831f237e0b9a05fc205040e046412e803d00b2006c18080bf1bf637f46ff8d5b0cce0b9401882190ffa201487287d7241221647018e111d1615d4703841f263d00f61b385b50232016408a82070026082c102802106020c8418f80d71bf637f46ff82f10a6e14cc6f88e011be619a401e87fd100a439442a920907e6380c20f857485e3016408a8013004216d406b8c2f041230c408c820b040e0c7c1c38dff1bfa08146fd8e0705e237c40d9890503ae1ddc12c8e0885e30bc429e86f71c0206ec01f86691ab610f4a7392108b6b0454009802100b2035c70742318f6e44ca08cc115002600841808059068a0d3406b811883cf16d41e74119840e37f41028dfb002600940af8df1007604641748e0f04ae09547048d5b0d0a017c11a880b102244c43eb83410a6238042998e068233081c6fe82051bf6095c12a8e091ab61984342805f276102fe08a80130042035a02cc119022a01640f2916d017e079c72780e91245079e08c834903cd0166118805888c3045c6c94231877e245a02cc059017e19443218205122e077c1188349191e537c88583990de108c608c81e7822a0b0208cc059017e07dc1598917126a0e2c1d383c710820ef40f340f3aa9624a202cc0bf00b20d141a4897d12fe0e24079811903ee25944ae81e7840e08244114119817e01641a4897f068a25f41c4897b074a0f1c42090c702324c14aa58984823325ec9e1896481e70efc1de896512f603a4a8a4059817e045402c897b01e60efc4b2916d01d2393a079c059017e3234647811522160b041eb8f3a80b3081405f8f01006e081c78b8c8d191e194432586430caa082c1808291077a4e4c079832100b2202c8a6821722ea3ccc3338f370f321bc202cd209046208bc795868500b215d479884611afd02fe48f832b040e082c18081e706ce0c8418f8119040a320405f80bd022a004c104801b041631fc1c38c85117202ac2ba8653182209dc6bd8913010e26c2489c9130db22452608c32b0c96081c1028f0d1e424824405914d1f423e0c7d294ec9173082463f820b040a32041c388b9182132066418277194930460608c85128625644af86d909fe3d8245cc0c1017a139c9eb89428233079c19583670232081c105831f022a194432180130036009445c84e7182202ac63f86f1190a442c0ef8c4b032e10449a14c1183ce0d9c10588b9023a19443218209182122e645c8c810ca2190c63f86f30de23214482910b010e326427f893c990319443218209041630466088c0f070e321437848b9822a19443218013003602ac63f86f30de2321488584ff193104660608119022e22e408a86510c8608241058c7f070e321437880130036081464082771af63c1c055825908de47ca642c39d073224a4482833912693206009801b1b163d84055825908de3ddc3bb8f6c98ff194432182050f0232143788277194d22e608a80130036303c64c894309fe02aa1b3c115077a0b9e1db82c083cf0cac103820b26e6245c0f382e7237e0c9449187491ae10b9e103820b26e6245c1028161030e) (q (ReplayFast.packedGroup 6 0x166c4274815876e251a401c5e511191cfe2f7873e843719a410d427b871e09ea3ddc33129651e2ea2393cc8edb077ca0647378c0a1db2399c3a525d91ca61c7878a8837192c20d4083821a020a38ac50326d638540f181e10832034401483ff22ed0e862418503271d0d9616a8728861b14642ce8b88861713ec175d22f059322448619548854721cc917427389f65552137cd110c2104ae198812a84171e048d9412b858a52fa061c2071e4e081478a820b01860a5c7308129024e04ac6c98e131ed2017c45888511f3a3dfc7a692151eb9082e9bd820b12ea081c79382910ca2192c3858f8d052e1ccc73b420b85220baa061c0c31f1a0f5401e87b083f7194432591a48187194432582a4807b194432582a50fd63e3415d81fb1b1a04b470681331ec609bc0948e5d015a08147878037127a0c2c1058ca9007a1e1c1d082c905461e447c480c304e620cc4a1871f05be465a061c03701850a8e10288f913160964465429d8ca2190c10286f311f2260a137c6510c860a720fdcf8d040a3c3c3f582bb127a00f41b4864b00260084137830d10aa24d43f5893d040a3c3c15d826f0592082c65483a103f509be1028f0f00623e3418587eb057600f432886431cba04ac0938f631c1a09bc057829d891a124c3798f8084df1fac72e82a30416207415d8ca910aa0e8414e899103f707ec4978832815f09bc05780c3818645d20fdc2051e1e00c449e8f8d0616082c40e87eb05760e841b4836506b60f3442387cd03f6397414e82a3024e26544bd8e0d04ee250c38a87fd21ca38720fdc2051e1e3e343f5803d0c96004c01081fb061b383406f81311ec600c4185848d0bde20544c787a11f023d1c1868f791196111460b91e326410c367d29215083e484c7ab41fb81c602147c682051e1e0c2c3f580bd026a139c0fd430b8cc6199c1868f80859309bc14982b512f507ee05682051e1e00c40328f8d0f0e192c0fd89430ffa200c402830b11861f5c7bc87191f6e23bc20f87bb1f4a0b1c16487371f11250e10b82191f020b7c186c7911f110c2e34280650ffa201487287d7046a3edc186830b083e10cc7c58ed50aea3d5a40ac48d025a12d46c6898f1e8d082e3f582bb040a24f442a803d07420da43258815108222ec4a1894b079a26b44bf820b0d8e1b5436d88f9135604c409685ef1ec6232c6c687a1131e3e941fb8f46841732a41028f0f1f1a00f47c0871504fe1c5c3c880bd006e139c7c4820b1e6a09546c6813500be11140718fc50119082e105820506560b9417b8998929721544978934928721041ae83cd12fe097c15a8990927b19443258207054a3c8a48fc205123e0d5c9fb492f8716247a494c669131d241633389b490ab0afc3f54829874e46e49d147eb807a23ca313c6ff1f190bae328864b0dfe50a20e5d0e3259500f642a81f7127a21543f5878112b2245c27d85f7007a0bac0e586272196210442480e3218e21cc85f861502c2160c4148587129520a610382090c0a4dac942837726b23262381c209040a2712175c855055a0fca01ec03d039724f41c5891f055a215201ec11512b224f448b87eb0bee13ec3c080130c4e558c61390cb1082210c42388490bba250c07190c710521f8c43990bf024618540b081ab010a160c48281d103aa05240ad832b125200f449793a3058a252c175936b0e560dbc9b1934d0f4100f60e58703184200f249ec703126921560e587030ca2192c38588830f6e3e323f5c1cb12a11c0e1598855122e21543818923022a45b407483d51cc11c0e1cc87810ca2192c885870b110632aa285cc8718960a5c65544b787120f92190c5a126c10aae20889a2839712dc64287ad03960aac49a8959120a250c9c293550dda210401e90c30e050aae0e58c850f5a045425b878105560e741038209126a2564482938507522104861870324aa245c28583208e0724bc5e7946303ee248a155c64b0caa0aac1ab875b017e269479c42ab807a0e7c4c393050555072e64287ad096e17a4104820503961fac91e803d073e0a3c376870305570824102803d051e1b1c49a811507522564494891709e60ceca8a85fd0642448407186f905551c0e1038209133626ac4de896f07121c0c1d4941f1082142c4c947eb8c9619543ad89af127a16a4aa78c790fd524f62d4893c930f24d4494954b129524f6246864b0c86004caa786b70806261c49e49af8caa192c3ad86430026168caa78c790d6e100c49e89a58ea224ba49ecf4b1efa3dcc21d893c8fd7192c32186b70caa1d6c4d289bd135e1d443588f7c8397321425b85e90c9619543f5875b039607dc63885a318e531c6497894b2866245a0e5c4b7190a17a4328864b0e16072c8b284e7110631c23f5c39d0412082c102803d068e1fac1474c89935a1bfc4c841cb873a1eb408a8209041608140e58791051e0b02642c6010bd218ac2d486010bd218b428281150026006c0558905127a021c6c942ab840e0824155485583be1e0442a44b7822a004c01080d701b21bb4883848318f2140429984b698e3192c3218f8b1ec6141431286b71ede1dac7bc49c58dda0a3a485c389184d232e7c08f630e263de2441c9230dfe25623f5c79105ed1f9e89f860118f2148c252475fa54a21022ccc5a92381113e1a28c7086e316a463c42fb909645f2173c74f25c100164af838d000a) (ReplayFast.packedGroup 6 0x266208dc85b006a3d2c02192871b21010e02180b5848a3c92021c0430113093c789404380f23df434280351e96046c7ad811d115a49cc0218f850e261c344d2404380f23df4342811b1eb6047445680891f1e19cc01a8f4b24e6202c12a898b1e723dcc31a8ed91f2615a40e1953f016a1e442d78645008644fc377408980f23df43b98088829b00d47a58ea310b5046e01a8f4b007e01e47be865f04aa3ce408d885b10c2453440982190662482208dc0791efa01b491c4079829a0eac253807902361f4c08ed131023904c68cf8f5a823b00d44c8411b848e3c9402f80351e9601e48f88e9f00664c7c6068f731db211747ad82471e4a1fa47d085371f1d01e61238f2500be00d47a58033083e109c21e84391eb63dcc7b3869908ba132476c8fa5060a3e3c7d087fd21ca08bc263877e809f016c7dd4035809e3df40a68035009e3df429a80791e26094c7b98f390a7a1dd47c74079806a013c7be85351ee632d465b811b00f23d6c229853b0a5604c476c81ab113e0472098c69926d654ba08ec03500a6013c7be8cb700f23d6c4fc853d1f1e00c408e8f6707a6095c1728f38823b00d4029804f1efa32dc03c8f5b13f23c9402f853d1f1e00c429a8f730886023c3e9914d1f420eaa03cc11d1e4a00d40278f7d0a6a01e47b9411d806a013c7be85351ee610c408d803100a632d465b93310d223b6408e8f671f524cac24f8e111f0a4724331821704ee4a743fe89b5182606848728301022a045c7e48e5f052207bc548411d806200d429a811d1ee5046e0188035009e3df429a8f730cde014c7d384031eb611947b3811b1e4a047699886911db20e0c72f80770239046e01a804f1efa14d47b980531f4e3d6c03cc53d1f1e01e41258f3880f3199c018931505ca3f02027c0350a7a3e3c02787711ee5013e29a803580f2013c79c8035138a3df205acee72a7e04cc34f8f670e223e2a027c0351efa0a140458e9f049a3c4c08d82551b22017c05a804f1c2209c47c792c50ffa20143eb821f1f6e3d9c72f86c1135502d61268f13023609546c8807905ba3844098805f1d3e01e496287fd100a1f5c10f8f6708c602d413a42dd849a3c4c01a8f7d023609546c8805f0cc201e474f82711f1e4b143fe8805229a43943eb88ad046625543598291022a3e4c1ec8ba31f0a1c4c7b386251c4109c6299807882370934789811b03eb09546c8411b806a3df4116805f086611147ad8f67098e07d43fe90e5023608ca0fac1f500f104c62998f8e816b01e465a8cb726a63e14138826d04ee384444784ad026218eca5680b50a5e3ec420e4271806a3df474f803b045a22143fe90e50466131c08dc4c90efd01e61388f39023600d47be82711e720a147b980791b223a7c0178cb30cc20b8c792805f0a620b743e987d102c2453487281d1043208d416c830106ae0f647c942e384e2090c79c42858d0a022a138c035131e3df208dc24d1e25022e1218f2480f301e47b9408984aa3ce203cc03513163df201ac14d1d3e01e404580351ece397c08d802f00b6095c12882471e723c4c792827105c602243e98285229a3b6410c845d0c663d6c1c1c42d070500d67d482571c223ce401a82591b2209c412882471e260b8c1e9408b8116053612c8d9081173dcc03c8e5f1d3e021402d802f0362095c12882471e72075c78982e307a63d9c4b18443011605343e98f5b229a114c10c89d50cc6266c09a43d39e4a397c02d8fa91c2230643e987d1229a43941098219042e09b43198f85046612ac3bf414d80b6022c3e89179233e114203cc3d300f23c940a684a6896718048a843d387a6129e1288f1287a73a7c1e98451848e3c921e9c3d31eb6132408e8f6687a709646c8803b196a32dc08e8f6707a6489421884cd1ee50f4e0d783ab84ae3ce20a6c2591b2200c403b807b1db23d6c9988f730a6a14cc74f8f8f034604e609c814c823b04747be82591b22095c79c83ab083e10b42218f5b1ee6235c26b85350ad2152c7c58e9f29763b621d5c11d1efa095c79c82591b2200c402f8271011e1f4490a82758d823d6a138c1b5035e3dcc29a8e9e83eb14cc74f92c51f1d047608e8e110162049c2b28f850e2607d46c8827108823dcc12a8533137a3ce2138c06f024e013c34286610d6622b4455914d21ca1b047ad84550156095479c91631dc626ba0fac11d1c22049c05885651f0a1c4c02786850cc2038c6598cb5196e017c01884450cb64c843f68f39115a22ac4578291229a43943eb8885043208d4047826d04ea09c416283ab235a209c3e48825094e12cc4178843267a31ec1e38f5b02c206ac0b4807b03ea3dcc1e984511f622fa208ec0e319662f3c6c8805f088a04742e9c8b10ba530d64c58f72979f095479c87771ee6271629989bd8ee63e3a4d7ce9f03763b624d5c4c91eb526964cc8f8a9347135c72f499ba43e3e124ccc4c71ecd264e2638f8a9323387c7a5490f8d021c4421b9273115a44c432f890f1f4600cc789824f1b21263e3bb8f72931709543bb8f38930f25e474f44a9880612a424f918890030044006819a8dc7124c331821710021b8a4bfc3932a5125d62c48e4692df201c960494b867609ba4a3cc350c29250e2cf8c7291f70e2447d493d8bea4aaa47cc43118c923be21b8c4291870cbcaa94703873e1c0a446c5e5255d0bc62f282f0909f)))) (q (q (ReplayFast.packedGroup 6 0xa1c3c084830a06009408a86510c96006c099910b0f2a4e94146952a82671234325801b1c2a04cc20e91d90f6d04ce20f8207040a321c6418c99181e25543e987d5226221dc7d184fd19224d3c2298713194102be05f82870bde1e04002850318ae45ac3ca80af056a04cc88583f7135a19443258643134e1adc644870b0d6234ea057c0af02670ddc1438005017e17bc62b87810fce1eda057c005056a0a1c05f85ef18ae1e443ca81330f021e1c2468025221624bc0ef8c0f04e2006c61981d9000a045410283cd185e32bc64188410cce02bc41982df0e3e465c10c413381a61c0a05fc005057e02fa096c5df126a24bc4ac84ef2ac6245a05fc005056a1edc328864b0e160084096801301be001428480bf11063d8c7068493053902fe00285090ca2192c38580bf004a04cc1038013040a3d846c58f811e1a3c847ce805f1eaa21444588f451f4e3dda099c0210026037c705412d8576001205fc0050ca2190c05f409f879a210486192ca804b00143288643004a027c05fc2bb0de5027e002812d025204cc08a86510c96081c04f85cf2446321c6258c2f04b201940568ca10d0a1c2c1489198813f00941428005025a04a409986510c96190c10480bf013e45ac2f785bf0de20a9414542098ca2192c26f91d1054a1734300925b221502fe3258643081611540ba4025800a04b409481330c96190c0129247097e17142e3840b24990096002812d025204cc1048205004a0dbc70a933f051e30fc6178c811305009600282bb050a001409481330ca2192c32182870f020b7488582a50b7e03c426f840b27de0014096864b040e004c01280a704aa028c0af8541249e54fc19280bf123d0b76002812902661944325864300260e743cb8793056a029c05184030e16004c012815f01e2151a146c2b50e150a1e3d88285857e001213ac8b9138509c61d283a712cd094e1c9915d0dc248ea126c5f5043d090e1e790f10e5108ae34289b4823b430c86385fd023a07a210fc4fb2ac107ee3a8803483eb1d3c01a41efa36a5522002c00512b107260b09406800b00143f5895e829b1b5c2f180d787522e2a002c0d70fd6001449a40d78fd6035c1cb83d70c86194437885b51f0d035e3f586510c96190c0a681c9056607bc885870b02ea0ae437880d712ce351c4b240d78b9a1714479801321a2035c14383f3188a1b644ae40d78026008406b93aa83df1fac328864303de329415c86f083df077c0e486d9057225920e4c2b303ca053447986510c96190c32a912b124603a46258c4d221506b62d6954e829b195432186510776192c1dc912b03f60f5447987eb05721bc40a6896712ca1bfc36c90b4829b05349cb897a829b03a437f8e8c826317845c5411da52e4e2208dc5190b3615ea05ac38d0bc216548e9408f835a06a46c3408b9cc211847094089a392100499740798bde1e82025c5a123ad010e3a7928d0b1e4612005c063015a002a01ac0791efa00d47a58043087e3644044804b1e72010c01a8f4b00f23df421b8f67084a3d6c0f7843b1ee610fc6c8808b0386072476c8e9f22c61ff48728ee30169022e0258f390086107c01a8f4b00f23df421b8f67084a3d6c0f7843f1b2201d421d8f73048a04cc79291ff01563a7c00891630ffa43947718ed90ad2132488b404b80f23df401a8f4b008610fc0fa4043806a3d2c03c8f7d02363644019814d1ece012c79c80430fa644c49ab84cf17f612347c28e111f260a3431e87911379010e0258f3900f200d408d8043029a11dc7b38f4b1b2200cc7be865f182e15e472f8ed90116017c7928207026209047c58f130d02243c38884910d6638444568979229a458c74f408b80f2010c01a811b029a11dc23e8d9100963ce47a58f7d0af23b642b480331ece305c72f808f043e06840d78e110ca6261a025c079006a046c0a68f671e9636440198f7d023a022c11588ad115e44c43eb9357099e2fec046848d1f0a3844279804b12c508ae08d8d9100f200d40a6808b023a3d9c7a58f7d24e61c447c584af00f2010c01a811b029a11dc7a58d910066023426b8962829b046c6c880351e9601e47be84af0236364402180791efa00d47a5814d08ae132420884151ee6397c02d888918163a7c0d081ab23de3b620a6c0351e96046c6c880791efa3d6c030c0612472103442d413180b6268a08dc0351e9601e47be865f02623e1408d8f670e26123c46680791efa1a1405a411b808601e408d8f7c8263093c789822b1f160914792814d00f23df402182431f1e1dc47b9845f0261090e35d80351e9619cc7c9879122461bbc136848d07e108ae01a8f4b049e3c4c03c8f7d0cbe1a044a780791efa010c3888f67023711bc61a404b806a3d2c03c8f7d0c6e012c93c8e9e8087010c6c880351e9601e47be840d023507be03c8f7d0d02264a08dc80b0fa6010c6c880351e9601e47be865f02363dcc3b887771f1e3ce47c9828507b2022c605822b03423a7c177824306ae3c9418082348117017c045411b8fa600d47a580431b2200cc7c9811b0342023c02f805d00c23c9476c89391eb5047603c82851ef9046e45687d3006a3d2c03c8f7d0cbe046c35986830d023d6c08e8f8a82371f4c03c8f7d196a32dc356811b1eb604747c587111ece18942d787af0bda3eca08ec0351e96010c6c8803300f23df426b8e5f182e) (ReplayFast.packedGroup 6 0xf8413783630e4909ce13984ac8a771d3c31a45318a3a04ca139c5310a9609cc2b2893684e70f7c1f185f30ab244b444a83c512b609cc2ee453187be0f8c2f9855911021feca4644ad87aa254a102c1610409125e24b83630aad11961d787550ab91146260852687ab0f542288465127e253448c83b509590f561ea853b08a2557c0b0894d0a6244b447381f72862249231ac33d0ef514ee22885f9129912be3008632892f0f8c1ef83e10bf21d3c43e44518b3611441eac3d5126d114696686450c9617fc319848d095e0f74232864f12b60f8c1f088f512c218d429d8451092e0d7c483886d273a20ec2fe89188c9f119449f464b89ce4762228c3dd07be06842cb84508c8b31e44a24643a71218de3a4811a8c6b1b1c36b88e312c118ce2f487ad0c55177647a893713fe2462257c5dd0c560f5425787ad126d12be257896087ab0f544a2863318f2160c2b2c565129918ce2cd8c788bf717ec9b5411b8bfe046a2a0c4831dba14640f181e10a82061420c92848a83032401483ff0a8117ee0f081e307ba0f7c6898d050832174e1ff80288b9b154c9c4456f8906179c0ef8601258204449c182e30e1254bc2b785c782ea176a2dfc40310050f561ea895a895b162c2ab4451810e361c7a085bd1ea100b6180802c88931d7401a43d588ca12b41ea85830b3616fc1ee83df08a226cc275833f0d621124a44886687ab12b40f2848d07a916fe2c185a90b36159448845bd809201d4055452f866a0f3a228c5fb08a21efca9844ad9232119449f84eb03ee249437f86b10e3222ec8619463282a24c4982894c87ab12b44b08465127e17941e286b10c02477c47a83d5120e14bc28c8943273624ac4208b9a895b246425781db095916d62d0804b0c5e15ee2f487b08af30ff498545658752155a016c75d0059155e1f183df0aad157643f928c8aaf1d3c94685f910fd14ee1ee83e109e61b5c94792be8a23144429d45478e561e3c36393c68a77180c37a43db8f5a0e642f483bb2abe180c1ed862b038a16840a1453787ee4ee405f86e927660a1a298c3e307be1d3c2ae452f920e253449b94332a9624c49fe892a89fb12ac07181eb24321fe43a488eb2922141426bc4112456510a26ac50523b1133e2f186d717150d9e2f38366899b179c8a044bf814a04d2256c5fd095912d6208894c895f178c4a244ad87c60f842de884b2a0512ae2088aba894f0e34a0987691a0111962f284618b4e553a22fc3f1225a239caa4445391822102228c3e307be059c2ac440d8c0e4a12205c395232910062ca951c82330ea412f838b02310fce280915687e316cc2d8874f0aad0f562cb80871ed609646c343d38e3222fc96443ab866a0cdc1988a88872f0e348809412870701ec46b43778bd21e821b7c60304ea1272188c5e123da4a8a046c03f01190c161d4838d2a1e17841e5876f0eea46d4a9242ef8bbe193a171c50123a10b761b9910c854b2124439884121860ea42fa85e1122a04c214ec6010a0248fa002c00512dd0a360028714851700144bc4097800a025a0c1c00503050a1e0028972800f00140034285800a2f32068c00501a10156002805484eb00144034271800a1ffa119c0050f7908260028782840f001439b4205800a1d8a0ecc0050d890596002876c827300143544133800a0c42082c005020904b60028c3a824f001434e40c9800a19f2061c005019102fe002867a815f001432b4029800a00a2046ce1f0cd21f1a034c0692415016e01d8138807b0ecc86e402d8ea600d2012c595219900860b290c92179006e12f948080270e244144005804a004c00285030ca2192c1038205056a3c9c78a8f69005a398400d803d00423e1a00dc02d000a004c15a84830a061944325801b014e1c2ca95403d9ed2123408a81351b2612d44948f4c805b009400280130a06016c7b48cb9040a3c541038f270bde208c241811501c604a40938d9318ae384c8b5805f005a3cec12b8f7f088a174a016c2071e4e364c02f802d040a3c5401e879d1f220e747d082e5100a26744cf87d709ea023201eccbb0f021e64885803d1f3a3d7426a8e8480b700940098823000a140c14281150ca2190c103820505760ad43788f271e2a3da47c3827500b61c4c27a8f7f04b2364c0578955024e1f4c9b38e12815f190c32886f11f0e3da41038f270c963984010c0212851016e4e389ad01862652010c70f052e2652009c025000a194432180130dde3e1c15d89128027009465e8cbb050a016c885803d00260f044414013800a0aec65e8cbb221600f41028f150ca2192c32180130caa008437980df1f0e44cc70985dd0bd224d413b86e3131224bcab1896480b700941028f15050a00143288643002600841b4839f26f61bcc06f8f871c2609dc4c1812d092625442848f68804b0a1c42a8287017e120c0028503091a009408a86510c96081c00d8205015e049c09982a509be54ac20f803d03b2016c6bd8d7d1ac61a2c03282970466202c406913110ee3e8c27e82711b01016e20f848d040e08141048eff1c9a00c402d808d0fa61f5489888771f4613f478c82718e1e1c4425a84531eed082620f82091c963e5c00193388413107c246803112aa24a47cb87d51ca221dc25a845309fa396c3898e5883b3081c1028f071b0a395478e895500ca1a2c14b8f94826702fc00280af024e)) (q (ReplayFast.packedGroup 6 0x1e644f6866916351f9e1c584fb0bbe030436d87e9273216e424d88751096206c3f347e98716224c44e881710961f9e13f836129151f560a293a684ff030436d827e8cd319a42008a528f3b177c59646e9965a177c374479982e627b237dc6eb0dce02ba369c0d50cc51abe35786d30e351b2e37d86cb0e2d1c463a88bda8dc71d445f2437186e22ce2258cbc5218e22442fb84b08dbb0374354c7111c250dc61b882b30f3a1b741b889ed0d521b8c5798acd0bce06b45928799166d1b8e879923d15e62cdc0718b0f28c623a4410801b05722b82354c79d06e227b43548af3165a2b3407486e3166d1e6637f86b109f20f4a354cb2d0d522cda1b8cb1b0f3a1b741b887988fa707dc566479d966a1e7424bc3a9071a0f3442090c3092e24323e8d1cd11351e763ce82b316351f3e2f08613225e45722a3c54716491f1e3a88b8e8f7b1d74a7a80348f3b27b40b989ed0bc21ba2292c52503ad1ba63748b368e6f1d445d44711965a030457047058bee1f3c5e246e9966a248457941f981c607e236ecb390dd2294a367c5fd074e133c2f1838d1716520c1e686dd0d9e210486192a925921a1c38e870483f707ec54c46e98dd202d439b879d0f7a1c443e2c3a90f8a522a388d5030e222102382c705116e1df239bc2ad0e6d1f1642088c115991efe08893828f3b1e7437447bd83ee1cda3cec38d165a2cdc95f833f298d1e66596814d166d1e5e22983cc8f2702f436387328f07471c2d8814e8e6f02d439b85010bce1ba41e282738f624752005c273001518e613986388eff09cc3e2477d84e621a23bbc27310f11dce13992168edb09cc43544a384e6128a3b1c0e302c227f239bc6e9166e1cdc1c683cd1086235495f8b2c8e6f0e9457946e98dd22c6a394d251032d1c7e29191508e2b1ac43be471191822d1a387c8c116a22dd45b586ff286d1c2e74b81748de31b5ca2646e9966e02d437486f113da2b34a13870385662bca378c0b5166e43cc07181f715e61bfc3788ae107261b6412f801b007a48d440f46f198f243cc3018e970906180c0ef85e702ea176c298852301aa44fa374cb3713da2cb436b86a9159a1ba459689ed15c218f406e8c748dd3509c1578af28d5343cc07186a90dc71bfc36b84f31e361c5c1ae835921a91b16881933a8d833d34359c6251e811ab646a945d22f616dc13d44978bea125ca8746a983ee2bca1f2c1fb17c502d659a83e503ee02d21f2cb3913da0f94334c4fb166d0f962f08b3712362bca05ac9ed02e62ce42f0866913da17d435486ad074e0e341f280b515691ab63348b1a8a8f151c3c646a98bea17845b18a65071a0ea4012468389f61002334cb350cd21a0c1578b390bee27b4570821f166d1a0e4f6866916ee17d415786828d3b2b345799427166d19a64f68a53159a2ce433493c315e519a686386688d072d1c10f8b748d030ed40ed93c301d2097c90c874924ad19f62f08d0d136119ee3a88b5e889717842254669912226c203ec90300fa20521b7c3bf06de02c48e746638bde441c24186ed0bb63a1425e465f89ea50d20a7c3a921823c2a0a1c60307760e643d68143029e18ca26bc33f09ad100619f84008cb74e1c9d0889c854b0a9473b4657913a212c5cd46559082224446983cb13421dd4a6a4653859a0d149b74651871a193e8a283d12949172e13985fd076a0e241e6884121861ea43d38687121a04c4152872f0e6a172a325c891273107ee3ae81fa8c8b182c9fd45fb854a540a2eec7f311ca4e24a46874902c2240a2e9c0bd0d8e315a2a0c6090202140c91144b58a325182256c51f27950f8e2cf83de87c31d9c3c643df8bd615021eec411090613fca20427384e612b21eac09d268e0254014435f89fe4ee2139c3e106be09cc2c8893f0bbe25142c383f707aa0f741ef87b7096a40da1f0c2730b2224fc2c3894d0ba64e7497a891886bf256c1af84fb0ba609cc2c185910b0e24fc4a684110a3218149428ce502c2061c48c87f112610d7e47a827306be161c4a6435f8bea256c2e983e307c251d448c81db076a20dc47288930f523c2c492835f27322512145c51918b6120c89d828b22c1174e1398595120d159651786128aaf10642e444d78db225fa24bc7670f4d11963d387a90e921be426b444b9a1a1842184c72b19c509ce139894d07aa254c1ee83df0612177c2f0894512c21e0423285fb0b3a167c49f890709ee112c30a88631129119647a83d512a60c242f089610f02177c4a28273129a0f749b5828d03c6078464880fd0ba50d8e081828c86bf1be408183a086130f544a985f507c60f84184835f06c6155c48c436383ca17721afc309126e0f544a985f504e625341ee83e307be0f84392861106c6076c44888971c8e4ddc48c90c310ca1be43a4939d120e112c49f835f124a3c2c4ad435f929a076c48c860707ba0f7c25a811109ca15dc67e846309bd0c261ea89530bea159448c8273129a0f8c1f089b90e4a0d7c184833f120d0c26303818121d231b4184893084e7125c48c827308ca51c449844658bf20f8c1ef846483b30eec0ec411d84720472139c273120d18d627d8946892f125c1ef845e81f703ec97e456587c60f842abc1db0e4909ce1398167123205a449883bf27c90d7e1f183e10c22155c448835f107515761df8e628ab3178463f91248a6314c48a8455787c6) (q (ReplayFast.packedGroup 6 0x297a3ced3111c8e038c42d43e99632198427384e909e229342ef860707d2284c51483b30b2a4c1c20888610f7e288c37c874903224d021f4c66109d229342ef8101240a0fa408092050cc2139c52685df02961be43ce88618b2a391a1f4c3e917b11986435887910fe2184330486d8dae5172330c661148e21b42fb8613112622740bd88d51096129c57c486d90da2d5a43fc86b10fe22062ef8af090ff21ac43c887f074e291c2fb8613113a212c4df864515d121fe4358861158121e6576886b90f2100443585df163121e643c887d8bbe294243cc86110f221f4628887f12362af243fc87910c221f42fb8613113a212c1d2860b0f6e532c070891b152521f653185df123629a243cca9f0bbe246c55241318dae04c243bc507029521b61d4886c90eb55441e645b98f9e457437085b91fb921c654f8aa70f9e29ba430c83702024814430840114a2292c3a885df02f5218641b8101240a293458c85df10c121b61c68595067e4202435c91b163d21a619a92a310cf0f44431c38b22f92186584859501b717d406d485f946e1bfc50a4287a3760a1a41bc02f0581172689a88370b9115de34c857690b71be40a5470f8ba21c3a42ad019212921461db8d028437177c10d483b8dfe335241bd13529dd1e163c2949c905329049658a00904f374477b81a31d750f8e302817507c50f7e35783de881f1a4420742ab8b3a0aaa412c0c903ad207e3c085ed1db9206e31f9118897b12f48bf4807a186265a017c2b9005d1ffe28c931b015601c403a92848a3f18141f143658a3e0d923fdc41124991d5e30284df09ba48ac24492b686cb1d5c1b2419d833a35a46bf81b31b0d1fce31d8bf88fe317842ef8ab08e5b175ca2181748cc317842ef8bba87eb13ec2788bb887bf16945c4431d87222c8211fc447087636b20dec1bd1efd086e277891a80cf17b44a1402f855a00ba01dc5c1273d00be0178cbb0076182c3b0936a805f00ec30587b927ea00ba01dc03b11421674154403b8076182c3b080670c0a0f7a045c15b294500ee017803b00ce228424682d904da3dd4a88949507ee022ca5140678a3200ec017854b0c161edc154841f0822476c18e8b891eba019c11f885b10c23c9c8a687d905b209b410e8f15043608544aa8f4d0cc2364c2358f7e862b1044a0142f38a3215dc03f9158807700bc01d93f50427182c3dc94d281170bcc7a683f51e2900ee017860b27f6182c18a8519005e0b64136854b0f720aa420f859d08222e2418e8f5d0116019c42d914d043a185c78a9143042600ec75043158c1600bc98287b705b209b42a5854905523da420f84111eba08740338f1510b60c548a68f4d0426119c0188d928d131a642be44cb89f6132a2a4c4fb09e22cc2203d20308c9092e2c88b2a8383178459041bd884a3d720bdc5f52991025e2cf84b4805f18142a585191142101c2cf8549083e10448ed8b8902f6061c65e8cbb1eea3d74033885b22621a240178f910e5a471434b85ed0bb6122c04b86af07fa11e2017c1a10eea1dc479d8f7f038206f41258d931d423c9c0178fd08d13107c32c83fb1e9a48448b38d9303763a822a4c4070b3e18140ba83df05511026024924a880f14643058cbd19761fb49b582a90b3a0c762088f5d083e0c048ed8b89063a152479342a98c161fc2033c409233e101c0338f270d1239841548f8c8fe328bca35452183c214823f7c04900a60742045cc5d00ee01c404547ed86ae0eaca0447eb874e532a3f4c3ab06ae3cb21d5c7e907560cfc19d8a868fd30eac54a833d17851f4e07184aa8f8b14642e447bf9372551450947bda5e223bc68a902c8f3b0eccaa04799a6d64eb40ba47779ba239fc08b8e3a8e1f227c2c0470989e24db2383c89d1096532a357c1850d5d082e169820a8dfb18142e491dd0aed116e03a845a8dd3167423246cb81563b9c03781f286230c444f246af82f600a234ed2a30ea20cc48c945378ea2469c9514233a5fe0dcc0c091c304650b8e06a82af13da182c20d837123c20b8a20dc37101aa1eb459a80d513da106c3de82b328e21a7220dc9ed01aa0acc59b8af314a60f9e49384fb0fde5552171c6e9166909a6aaa87ef124d05963048f9902c90446a4292b081ab2c6c4f686af07ce0dc408880d50f8a2b8206ac3a90906140430085e90f02441c37693552562035406686790e723a143a193b903c21e641e68841108e1f343878269083602ba088c6af09060f9c280860106e217a4088837107ce1abc16084830c0217a43c081df0a021b2a088c7bf022215bc384870705c6169c29b46cba20e1bb48b446af96361abc0fb8acd0d96210486390c3267652349c480e302c21d24a7a92c90dab1be4a6746cb854e0ab457046af966e2cb44f68b1b07ce2bcca138acd0d5e294c91e87bc8d5f0ea45799427159a1bfc4a484f3270a210442390c30f9a518c3d286af0e2e1bf43658719161e1d2c36386ab0d620efc3bb8b2510be141420391cf2272232a334c87109310f9e4f68173166e19a41b889ed09f62c6c1f38ae107525484a45879d1082211c424848321861f34439952514661dac2c8871b164a1b1c1af43e78daa30841f3479987122c021f3c4fb0f3a17d41d4951f0c260e24448889d1602430c4259525079e1d243e990c703d24e2c0b083e7161d1b5661086e884fb1b54108827c8cd3) (ReplayFast.packedGroup 6 0x52bc4dc464980c2009c2ef84570bbe54049698b47295e21aa236c0610bbe009c16b85df0b2a4e1c44890c308da11be1568af288db249c59b4457909221cc324417b822a13c406a874f02f50b5e2c4874f13710aa62ac8bb280c3009c3af82d701aa162430587b71eea0aa44f3841f09e23da4236845708c611bc7bf8f5d1e9a01846c948718eaa4a9a16bc75f05ae1b7415c88710bbe17d42c4861110fe224c40b8891218650c4946836106b209fc441c2b315ed21fe2ef8ae5123621e61598ad490e3177c15989f11236278236ec02713da106c17186dc90c345745ce475f90c21d7c4ff85890be6177c30888912186452c9698bdf124e07dc5d34861804e2c6c4ff875f804e177c438875f0bbe305456884ef10c121c62ef875f0bbe2cdc277891b056e2bca430c5df182a0adc43f4655a2961952407c75d03e91d7e58d8c15158d1956a188b4c89d31d3caa243e187623152013c02709d10c161c683a90bea543c18286551086430c46a83e12a4919862f091c687a31d7ca52402787a2009c00e89eb0a9210021e8c8ab003a2c62013c027003a22ac1e886608f470e2c56f43d181fe481415883d08cc322ac305801d0f6e2b2c33087a301c21fb23d1c6611156182c3db8027003a0ab43d188411632038444147a3804e0ed42fa90c7218607ac0f493890f521b5607181610e921b52330c8ab003a198458c43d196322c3456f833f07164a8c1e88c248dd30cfc1c58c2489d3007452844ab936244bc5f0401d804e07dc00e44a7871a44da00ec4a7003a290a253c5f7003a177c45584a7005e203c43044a7803a009c255889121864b2437c84a709d213bc3748aaa894f1e8c00e84ab112222ac30587b7094e32ec7b481c90982207a253c4ab113a212c2fb85df10e20a9c25344ab8bee177c01386132732184427384e90b062aac08184aa90c3184c44e884b0f9f29141538a4c894f0ed42fb80270c264dd4449889d11aa212c1588871094e29da3cec4f10f9d1b865a486e116f50f2e3c88f64803b0f2c00e879c879722ac43c8861005e0f2a43cc89110c2182c43c88ab8566009a43cc7b710f20aa2450c3bd2329226e277861491130e3456943cb958e0cfc1e54883874e26fc43bc2a715ad218615a80268f470ac4013479d8bea177c3ce401d8bee177c00e479da732220c30843cb8b2a17d42ef8611113a212c56383a907961cb61c58abe880f13bc203470f8df21ba608188768b733f84892449b89de25c2203c5f518ee1e8a155c4ef09e22862093c4e909e2281a013c02715e2009c5288127080e009c134c4130a9209a45984127804e049c528414b89f634245f04127880e009c4f585f50b2a4c1c3088b0d1122431c9f193051595009e01384ef09e227c40a5802709de049c155849b17822a0c8ae89ff11ba2d5443989b08297009c27884e909ce177c2dc802f1406281c4e683b30c0a1044017859510c255143ce93070df21d244fa8a050e5a052ca2191ab03be064438745b9804e13bc155849b057a2e0224dc027055627fc1d984ef09d2139c2ef849b15a21e74594449b8b2a290c27492f5149d009e09384070dd2226c44480c10b722a145e086db1782177c30585952aaa1f94449802701c621bc37c849b08fe4f222dcc5df0b71222644d86e9080e049c4448a1a91371ba4203802f15a91ba61558127080e1ba2444d15d11ba21ccaaa89c88dd300bc2ef85f51236184c44988d511361c14444860715ca177c30988970fc60304374489b94824574506488f81822afa444cb7b22ba2d22441c59514d121e620881c88e8b16442ca8a6084531d140ae82288f0b1b5c36d8a768eaf1b5c36d8b4a831716542c88a7a824f049c2038a2f0c16144c3ab802f01ba062c4f84757824e101c517860b0a2600bc2ef891b01ba21e47024407857e0aaa176d1bb21f5049e203812705af13bc27889f0824f10442ef85f50c2622440e4887f080e00bc15582d70b06049a0e4d0c3218e181497b948d271217440e442d7880e00bc06e82ed10f20b5a176c407005e03742ef891b13e2451c16bc59d1c0d062e8a38e04824f14648ed830d0bda0e643c081df0776062c0c8881f0f0a122c1358127070e0ff42bc82d705da14fa374c12101c651f2203c507055627fc208888309de1ba42c1875701c6101c1d983b516a9101e2c18595080d1ba627785f50a0e27fc2ef86111122430c3df8b5507661ba2441c2ab0bea141c2ef861311221efc4ff887f8bbe2b4448d8ac090f327840608ad4906f0ecc52d45798bda15e2407c4ef09e2276a378c38b071a2e62330c80f166514de1d785368517167414545bd8bc61bc2143d1f7050d102e1db840a805b152c016431d87120c72171c02f05c5115622a85bc889f0ef4227465b8c0a53321f4c3a718b10aae33083e905562c8c27a8b3085570fa415592f5159514be37f8860855720dc33084e70555101e53485f7080d0fa629783e90b2a177c32d486b867e17dc0f342ab820248140a591f9055514be33084e9149e14bc97a8a428a5f198427784f113b604049028a9d07d21d7c29740258bc2009242dc02f141100961c680248f7f0ed442d43e99632198427383e909d2177c3df485b8822181486390c303d607a4071816102962e9437c94230b011efe58b85f50f7e165442d83b3076a2d3a42dc6111122430c37447bfa5ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c81541cf8146073a0a9c39d27f1051e1698153028d1f1e0528860883317bc62b427b8e5609ec36380788793163c43f418d857e06320eec16111d2337441094c0831b2c7459d8ae30792077420c87c7031a2cbc2f781a10f0207c61e0836303e106363e3940f031922b611887d58202182428187d4831b54040c6884090c70404281860918ae1f56911828723a1063657a898d162105763a1949481ff17bc3a1815d07fe3ba2002c0ff240a182496084830a0613840c6818923a20344938810922d60fe400247c7a5a6106615a81dd281e0f243c083a90f8e17bc241850329162104863886308311f1e5b688ad176d10661d483c50f021f1c2f7841926fe22ba3e3cb6d0f8e2ff2118c39d0461174ea5885d304f11c5624188cc865b162c38a41dd91960f141f281dd03ee0cb20f8c60903e10cb61d4948b1082430c3c0928d06c62dca0eec8cb078a0f942f7940f0f0210642f8832d28ea0ea4a4588410faa0ea40ee47d5977a26345f1473b8e7617e459a432d95022a6c4c6832c8be3503ca3787d488332d4c1d48483029e522c2f885f910822dcc40e85210036038c20c47d5917e299c2fc8ab283e3077c241810103e2140c2ed87d51749232e46d88cb078a0f943c0836291b70e9c0ee8b34919b148420c48cb91960f141f285ef0f02120c28188638c0a148420c84b981f203f401480d107fe12e220cc6050a060e848e882870832218a465d40f115e0e9c0eec1dd291522fe0a78a808e77053c57a44ad8e7612b2431c0d1248d1c3e12f9501266a52c21e4cb3b15c60f1424683e50342218c9ee838b0db60ea41e488470f9a236c1d483c91082430c5888b270ea2518c43387a515ea1c3c59a4863878a12341f2886328d11d061c58740915f22bc5de4863856a2bd40f28862915f22b4603487f8e9e464ca1840f581ea028c0a881ce87cb0f9458e40c3a6f628441ba817702fa09c4061929a90cf0ea4a3c43e5856a024415d886715ea503c59d814f0be217e4874947507c921c60e58af490cf2bd4431cb3b281e053c2fe8ace90c316ac0eb483f871245f442188d5257e2e84a4f8be68947128c996415182a2055c01444bf8a0e12fa101c59f24bd080610082031065012e282804a8c4f17fc3c085e9105e189c319483d8dfe0f4a41bc3b5106d07be398839103dd20be2f487ad0c59012e20891ab009520ae1da87be8f9f089401447bf91e24a323b1d2c711a511ce2d0847286270cd4a3188ed109623a441088e7105e1d448be835d06b652043b183128b7b16f441f92be8f43518c19a88668e831d04959479f8dfe188217dd2cb07120cec17d4741a66a218a17dc2fb11d91cce1c184e0865b2104a804119865a0b1408c449999162e6a14ad3a30dfe0a5213fcfbb0931024652a886101220ae413f46278986158213fca5711c6215c33986f30d761eb413f87330c4e29f2399c27f0f5a238c42b86730de61aec95e80dd10fe391437f8a4684ff29443d682b701ba21fc70940918122295c526827f0e6629f41d28a7107165404420881d2186097c37f9381251a4b2c00d8a97155a1e7c5314733948a09fc1c586db148e097ca808733029e1bfc420887f0bfa4e0452192d3149509fe13f8a4c8c6f0cb4525427f94a21d041d4863714864b0413f948b148909fe0b083a91082210c861882b102e4a3406a8191148a2724525838b04fe1d4419a90ee8c6f0ea431b87ce8e83434c52183a70a121f3c420884721861f3494685fd148a294c36d87bf11b6293a048ca5714a20ab4430809114991c5e28285a1280102461cf85e90f0222bc15d8a47074a1bfc4388505139213cc52181df117e23a447688210f9a212c38b9567173602441e786c701c629241ae832b066a1e8414d8a4b0e821cec11683bf240a0b3441e8e791462515245fc6ff282a518c3d280d514961d240c883208c6f210486390c3291a4a349c481610c6e035245cc39f0dd619b43d048af855a293c27582bb148e1ac41d986ff0e3222ec86194150f4a03544578f5f116f0bb47b148af8e9222dc4578699109d22de3a48f79098e213a458d03b20fa10f46e448af873e1adc7d286eb06ed22b62fe814e841709841de820a90db541c6338c5e90c329444308a5714b20ae431e886d0dae22b2436ca4522ba234c86182b7148e4b2c43648ad81ba382c43fc9c901822912438d427139121b64ff8a4290d71414232486194a2295c52c85e30dae035c52643f587ea28523e3d53129c64dfa0f3c595067e079a152c5890bea0ebc3aa88710b664dda134c7c704d20a94030860b0f6e03844368b1884d31f1c4358061166216242fa89ff10c216cc209826915e213ec3a78615112221ec5e8855a90c3018459886e91122430c49382b315e10a968d18061054a2ccc59885fb16310a96030802710c20a9459980610dd2224c46a889121862cc44938be115be0abc57842a586e230045ff89ff17d60a940fb8bb48f830eb43a987c090e3452c0b4887090db552c57f486b8f8e01849e88aca90c31f1c03091a30dd2224486388ff15951f1e013806116590a563fc88eb05291d7e43688608dd317cc5eb4649871611b6277956288af23dc589437b868611c216bc267114105ee19c88f680c301841e285df004e05ec03085df05ae115a17cc37b06da0be222bc46d00c2009c4f686490bbe115c2ef86e90f8e) (ReplayFast.packedGroup 6 0x36a118c74f125904ce23280d481b704cc06d42218e864fbc14493d2826704cc0ec8743044104ce1dd883125a1036e4f385f504622c642ef84f101b600bc2038b1a81b713c42ef85f515b6097c96b8b2102662c2406d858700ce2c6a099c347026508c64f3860b046200bc3698b1b286223ac43985870bea2c842f0860f09f62c7a118c9e70c162b6c14c8b210bde0a3c118429986ea2c7a147c485163d04ce1d982cd260633ec9b980e30e9208b43d390d7053102d602b80b513fe2934134860b051e09a42fa8b210bc2165458f892711ca23ac46a887317c2183c56d84f501a64eb458b40b580ae04cc05a89c914ae081654584ca826702d41f282690bde0eec3c0820513e2165449388e911d62084439861509ce13d44f486090906434487f80e30266006c1fc8d3d13bd08161348271013617bc13885f507760e743c081df0c12120c2ed85150e864fbc070851d0d8e106c2659431054a239c589874f225a0b341a1855b00a20812242c6c70995101e2c38c7728610f9632280b5816a279c59085e112422c7a1bac6d9099502d60ef80b506ea03ec455437586e20ecc2fa89c914b24a3404d85e111d621cc30784fb14ad02d60ef82b904d2182c1ba80fb01690dd62fa85892862239447588d510e618541ba89f113e62f844ef437589f6318c30842fd8bae1212147c5ef11590a2e3b6877d0a2e20d4392427183be03ee9b58175019b13fc145830c80af033402b8ae8819b015c06680fb04e251d40bfcaff0bbe2c140bf8b0084e303340bb80fb80ae033407d802704d22a345478a930bbe05fe2c3874f07c903ee1d280fb078a182c3db91e114922c1456b833f0bea1bfc1c58c3681f703ec0bf42258b0e13a20fcc5f50dfe1b6c961417f820218242819223160e292458086f90bc225d207dc6070202140c62d9223160e292457e86f90bc2164c723405780ae03ea0bec269148d055e3ae8737006903ee3568270819f16542c38a7e80af015c06640c38b0e16449db8b24813716542c38a5280af07e40ef80fb073618249bd80c302ee05f4508837306ea026c0ab80cf044a071402b82fd051e14a429c8743243503ee0fc80f50c1651d41e287b702ee03843ae83c50c161ecc07d8ae115b21d3c19a886081f70e944348b0f161a1efc58a40f5a6060d1c0bf80fb01e907e61e2860b27f607e21f2c6ff080d0e363a786e283f307e413485f514b20e341f241f983f21f54a1041f9874a07e40138269097d07e6a6e81f8897f294452c8a450f7e294a0c4c1891d8d0f9652b8a3b14a105f61cd937b01860dcca9c4177a8ea04043048a1102ee05f428191d101a2488c25f927083f3182408083a50906140c27086f9079a201c42040cd819a2ba406683e50cc60b8c1e2860b0da622040fc46d38bde1bb41184683948e1a0c57b4663878a0b021f2c0cd04e3125c57c40cd819a0f944f140cd87ca1e3c412883f05c6161c0668aff0bbe07e63bd9546819b18243c081df0c16478433186d3160a4bcc05e80cd09f609c40fc87e4907f0f1456b9501108221248618873107e24f406a483f8f02077c9b582ef15fd2096524833f0b2a23dc58247f18bc22c1a3c7c3e5092e2c1a369c7810da51dee44890c312791d8e20990cd0716277a378c4fb09e22aba1f2c3e50d5b0f1432243e587ca27cc20983048be315547ae43e58be20b8c35683a50bc217cc1c683e48d5b0e94946858711d621cc5198b3e8be317c41d294dd079a210486186ad127a0dc2356c60903020e94a6e83cd1082430ca2d95248be30f1430583a50f6617c401785af0d5a09a43f8830514b11ab624184ff27722e8c8b045af8c162aa42d78f748be3182ca6e83cd1082430c2f8928d016917c630583c50ec2077c9b5802687cb161c866431b8eaa4dd2181c38b029d094e2cf882484871cc43bd88c7119221ec46a911e8307060c0a380d081af035c0c687af0605035e06b8b1c831f120c2f58e81236e45aa06bcb03031a2cf406b8253031e034c15885eb10c5063e1298243056a2b8c59d8339031e0e9473b92b91085063e0f285f1031d090e59d824315c5094e15d82b527aa2cec8518ae281af0afc0c6825317aa2f2c5e485e31196035a129c2b5031a1ed41f282bb06362e7c6a586ad06722e4c5f68baf17e6094c1c7915d04be0ecc3b146ad831a2e7c3c78b97180a2fb43788bb70752309412f86ad10851e3e0c68b9f11e61e3c6048bf3177e0ea4969883e8f1f06345cf88f30722178c47f878f11a6237c4258c2517262ebc5f8898d17b923ce47988f491ff0e442f1878f11a6237c861884b184a2ebc5f8941517dd23d66048bf316f2072c5df48f38722178c3c788d311be430c4258c25175e2fc49658b6484a72e4c1298bec915f08fc45748f1802200340cf423f91e208fc45848f1886a11042218db091b73db46c581b11d39233674d8e8f035635a2465cbd50dae2f4a45fcdc929c210bc6dd48afaa7a371a43fc053080521c603f819684a72ebc5f9825f04a50c6e15d863c831b063415e87b701c20c6a3f6c76500690c6e18d82bd03191cee006815e86370634158887f063606843f6431b90e20c6c9698b64863721c443f81a114ea2cec57a83cf1082430ca0a873b06362d6239dc389159e4c1439d487190fe2c740d08a7510e22cea43fc18d057a063461083e48833034c376841890c3)) (q (ReplayFast.packedGroup 6 0x54c4e4942714ad00f6068801d02fa015c01e8a4282a729a44e5814b89f6161c2a1941482774e8c0b890c7112248bcaa385b30c1a1f02098c5eb090612e207cc39510a1034600e80b502fa015c9e880d081b72244861865481a309a41ca860b01a20edc1a180db27ea50aa06dc0d106860edc13483950a96182ca1580d386860b341db83950f024fbc3a186e519c60bdc03e88a7048233748de801729ae09ac285840a81a30a9456240c391d650c205ac01d02fa015c05a864501862934068858702a62962068c3a50be629ac2c38c2c8187162413480c301a20f84a9885e1218e2cfc448937d1466139c27a89f30906544c069916081a30fd4374889d109639dc56940c383820f8456340b5803a05f402b8645016a293452b83a514b217848e38a44816b02d42f083f503822b9c1d894f92a6102d61f086e91126227446a884b29722d9c5a18be116d100f652b82951495007609880b502fa007401e821b166d00f602b817d003a2b3401e8b2d166e2b8406185f701a1030e59b80c3124e23ac4398615276e13d4592403d80ae05f4098801d007a2b32068cb390956036c05e93ad164900f61d88b3715c2294c12f93330dfe249c58781dd27e100760be80d1026200f400e82bd005d007615f848d003a18f42ef84970c16283c67940d1826200f40be805701a20af4045401d891a019c00e40d1805e022e55f8ad1076607e201ec131057e03e4068817d011600f403391a2807b17dc09d8a3710be216c26c825f1236160c01e84e70fa628ba09dc5490e09022e04580f981f204c207fc393027503e6013860b01f2009c1ca848301c21d0c40f837d195e0f6464682f704a24b6a068c05701a2022c56540fd83162b42068c17d00ae052c06880270c1603e63d794d281a3009c2f787810c0a120c28182130a4203f407c80d101fe00a20a5c02f040a2afc568802713ba2b4c255814b017a4eb43a2420595a2081420984cb139512ae12f87d117c1129e1348aac892f13c438243fd860a2ce209dc25f076217dc0ed861105024c1c9bb8e4709c622443a6874b0e021b7c419876d02761f0a1fac5e115a50f9e39690cc87c709a455a43dd84d22992164c5e116710aae3d1814e83172afc5f08ad282bb1b641c9879e826304c459b817d02ba062c0988b1b076217dc32282ab29ca0f34421884911aa21cc9cc858316722cb42c885e10a06151a155c1531671092e1348aa0826305f40c5815d0c8a0aac098824a8117022c1f1424b892e2cfa098c60b0f720b242c183b107ba009c2c88375049604c459143dd8bee0f740ba94d087bb0ec462d83dd01c61be40f587f7218e208442095668593534c8d1883a85572c7c16482aa86eb146430284110a0e029423a83fd07be122c07c84dc8593164497a8b16855705f459085e11075084e30287810bde1c520c5c057159a015c0be8645158e2b441d28213159604c4569417d804a2ba2067c2ab07e90096012817d019e015c56085f703160af41a8815b0f8e0b221acc0a321d50b262f08ad529fa184444988d517c22bda0c5c057019e2b042f0818b05c6079e16495468317015c01280cf02fa2b5456085f70bc21e1c4f0879d15e2062caa3861106e2022ca7e418b872a1784448889321862354a9d872b24de4a54575417d819e17841828aec82bb0b8c16040cf804a2be403393fd02ad02d615e82e2804b2ba402b8025057e02d413486dd14b6273c37882ea816b02d415c80cf0bee05742ca817d13c105764e78a8314da087c54240cf96ae296c4fb8b55097e2d0205acac1016a062c0ae80ce816b17dc52380b50c2a184428b8412816b0ed42fb8891218e430c60887a7291a1d240b0890315d5009602b80b50c8a009401383e704d229fc5418a8514fa17cc25340258c1619143dc835901a62bb452381e70bee0e9c0128af883cf32ec5ab81e70be61e645a841e78bc2079a1acc64509ae0d641d3837515aa2bdc2558af889af2d3c53c8bb116fa12ac5d9437595062a143308a6c86b32d5c52d8b551682178426b42838bbe08c20a9c5e1137502d616082e3016a00bc305821d02a61ee42d78f751e2a107c0468f4d07ee118c1348a7d1ed213c44e7415385824fd41f382690d06273a05ac54b019d015e05a805702a62bb49ce8271a8e2055a0a9c057016a054c4ff8aec82a702d45748283016a054a0bec4e915f1054e0be8a4704e2033c0a993f505c60dd457c415393c209c429288911126430c40b8ad509d22bcc9518af9251a2bac07093ef06c20d64166834302a5149630a851789f62bda274caf702962b521f3ca7900c22eb21bac589054a1d3c575857f059a0d0c7d74283816a015c57641d98c8e517a05ac0b513fe13a205ac0b505c60f9c017817fa8e2203a05ac17f016a278a011c5f315ae2c14583858709f6008a0bfc3e7016a13a41ba839906aa4e741dd80b503be0764304947100220274868817f0f02120c2f785db298a0e1c14180790a5a14921bacad7160e0dd458244e9816a015c57d435f89060d7a1f3c0b507660f9c4e884130a5e28821f3ca4907ce2c12265c3b30a5d12fe2ca814a88cb08c4547422186a60882203c1df0a610fe627f8f2c81eb29140a58a5681b713d4ab040b580ae02d406d89ff01e90f962c394ea81eb03d4a3a875d006a0a663a78710851f0ecc58f8adb03f22c6206dc0b500ae) (ReplayFast.packedGroup 6 0x540442090c7217e430c2c184b52a4a154c59b40fd856a018c00985f7003a03f456b8ad50712053a07ec2a710820e2c2fb85830b0e053c05dc4b515e5022e0c193ac80c7004c03180bb02e22b2c0458ac0817705c455f95011086235407e87810b0e147c566406382e22b44009806302e2007456185831596195c9cc85f3159a16441ba8ac880c7004c1d48171003a2b0c1c483cd1082210c86188d501fa1e0405d85830bea1ea437c850306c603c426f8acd06221614564401380260ad4031817f0232177c598417f8bee0bf42ef82ab110104660bf82808147177c5654063803a05c41198ac2802704540d0801d0bd6004c15e81db0bee0e9c1678af712ae2b94582825f02320e2ca458b131082210c8638833102e42fc0f582c700c603ac2e9820f05b6128c051834d1afd0b3e1d382f907120b3c1e68615108213d486192cb15de0334aa58af285f317dc00e8ad7060605f215ec17100260af42d88abf004a2b02009c2f905fa004c2f08b3f0f02007458283632a962cda009c2ff00260b3c30a84f515ba16ac1ba8309aa962b82009c2ff188e18541d3948b1082431c85f816109ea139c86180bb2a4a4b243a486f924460e8407884df002616ac1884013964a004c1844311a27610540644309a80a39c4585418388ea10540c142ff874e007443b88411092431c8618873217e18540b084f515fa0c349468b0085fb17dc308889d109605fc00e887685f305c400e82f915862b242d583752a962b3217cc171003a107c0ba82f909ea2d6c1b1954b16e90be60b8801d0c2a195c56142bd82e20af216bd0c721861734a4642cf874e1c1a140c01d160a2bfc3248ad6846705c45688acb0cae226a0c0c3890bea0ea44a5417f8712474a0b8c17102fe0a040c0939d01ba27b420d86a8830305fc0b880d5020f167c28c81810aae4c0408380c903a20274119428182fe05c40ef80fb06e2035420d839928390936aa58ada841b07dc4f041f993e2277c4f5849b13c1073eaa689e282ff152c0bf4023803a008c4f1417182e205dc0fb92d315d62b6458683b303f22c4a0b8c17728ea00b41d7801d02e22b845968af303f22cda0b8c68d189e2c040b08331058a14da09dc34d25c903fe8a58b0881b72cfc27d89f281a70c444f94025958e0c0c568401d85b2034c02b80db01fe0fd400e82250049036e06d85df27de1b1c07f82d901a6007402b808d15964edc5648ad109ea1ac49178a250e35036e16c80d3003a161c16c80d300ae03fc04693fd003a17cc06d861081ff0b64069801d0b0e03fc0b8813b05b2034c012801d03820df4a809537108103fe16c80d3003a17cc308889d109600940b8813b039e5404590893301fd073e573950f15b505c616c80d3003a161c16c80d3003a00940b882bf049905c616c808d06a2034c01283b102b60a040b081cf05b2034c00e802507620a040b0808d072a152c0b8926f1206332c66e413b85b2023416b93ef0d8e4ff43a1839d01a600941d881db02b600742a582cf0276097ca80838b0e1e2104419820d283504ee09d8ad885af0afc16c808d27fa034c012801d0b0e05c4126c24d0825030e3fc80c2849b03a4a2b417187620a04a61817113c904e62ec82fc81a7034c0fb8139157e0e2c126808d27fa0f44562424d87ea0c14569413981a607dc09c82b7158d04e606981f7049a04e41b88ac7011a034c0ad81f707ea2b4c2c3874f29e60c242bf42d195a62b4410f89dc849b023403380d303ee0acc12642cf961204ec58d40d3856a02341a981390bee182c06982cf078a1d8430b82d70a3e0dc416882cd077a08e4227831f0e92058485f87f50b0e551c89694a685af468c2b242cf81a604e42fb82ce85a3551c2f0813b16290b3e046860b056607043b086170c26184451782238a3e0f92069c08d06a604e40ad8891218e088c1e283a7217e05840e9859f06e2034c11842238ca6088c44890c7112602341a981390bee056c16783ad27460d040f442cf91aa2c545f08b128447194c44890c305660b5a09cc743011a056c1a982ff272a4f4c17c837305a20b3c111820902725042126cb4316d227ec1268b66857b17d415e437d8bc22b9a1a0c37102c250e216bd29517190b264f989df22ba27aa15ec3a907cd0a5644794db1689099e22b89e484a30b3411e8151045f078c16b40d39122430c49e81c0811b023416c803d05620b6401e808d0c16034c157876121f21edc65d41fb806a3b342aa8f4e81a7023405ac1f105c5023604681fb04d218f43058a5714a21e1462481fb011a09a405a822f0b0e0b6401e82b701a508be134802707ba2ab41f18a73156e17dc4c241fb852a191207bc1f103f5023604682d9056a00f205dc26701ee121c06580ba831714348b040f580be4ef4117408d8316038416c803d0522534c2d7841f07ee3d3415e8239011a3c9c78a824f04a203d215ec1f106e1062e305818b052b0b64159803c84d7541c4368c6711f23182120d0831dee15448334205885a41a2069c0d3139107c62a5880e83bb3a840d78d9283174fec3d941539dee404c0d28eba81eb3dfc6c9834110123872069c0f514b1034616483fd1635001600281f0816b0b640fb803d81a202d400e817d00ae00f41a183b7072a182ca15834302a60b341ca854b0e864fbc67182f70cee01f415e80d30de6306c326875882a7))) (q (q (ReplayFast.packedGroup 6 0x153446a8c3902de05ac0a386d10d921c4c41c878d01d6120441a872f0fb21f743bf88530efa000c1f7869305261f2400082e105be01020c1c4130461018e2098062819f08f411f80cf004e060c1758bb48307009c0c18af2847f009c07484b1284e48643a78bfe847b009c4f6823d019e0baa11ec4130762009c045412187360d1c1178121059a11c411e87ce847310045244233867223ec2c4822393ba23dc5684027804e00bc009421f80262932098c3a70261086e2ac82e2841f441401a420b85c6004a104c67d159902f61af80bd256906e604381b90d62113419641f98f0217b432d41f185864fca0f7c8c315d507ae52b814f148d05e616c89ff0a96049c0bc41198b1217cc308889d109630545c28ac681ef0ce408c40f1a5a607c2063c0f1056e049c06380f7024e009c0f3874f05d6161c22f921909ce10140718035114e137a0c1c5df03cd03c609380f7009e0ed40788127011a009c0278183151a552c556418381ee0ed4093808d004e013c2ef84650bbe03dc0938027009e0e240c1846d1569060e1c485df01ee0ed42fb818305ae43320c1c5df130103c654f828301e103de0c182b7024e03dc0278a630bbe009c53288370461060e09380f7009e023452e8a5f004e552c53240c7804e013c53f8ab50436031a0bfca51148e086c52b40f7824e009c02792d301ed05e630592d30f6e0d5c1d5874f295505662fd8b06824f0aec0094121868e094207ac03101e900160bb800481e3009c12540db874a0a6a069c609080d031e01384a6818b160c11f40bb809e21f204bc1e1041500f616c803c80c31234030404f834209a2011c4630951000e06380030189004e0098023009e05c40bc8abf076a025c05d8127141213dc5ca40bba5ea08c457040978026008c0b88abf0bee013c3098891012e0bac570404f8bbe2b7a011c01302e2007455f8ad70bee008c1be8ae70ab24b6457088dd10e618442c880cd15b9008e0098171157e1e04572817913be13ec175851f15c1004e06d8787017616ac02785f70026007430587af02f2008c31e80d313e21e7459840d38f0e1b645f080f1213e234c4f180d321860d2c9c4876f2045008e02780db02f217843c380bb019a0dc40f7802281e317dc10f40db8176013c00980f1057e036c17592f506e103c605d804f02f203c409089f10a924bd41758b368243004c02780bb024213eca1392f505d61c0a090c04f017605e407880dd0bee104c4f581f909de042447e89ed0a320f7c0ac857881e305e400980bb0b56013c00e83f7019a4eb41af84ff017a1b1c37283b501e22cdc118858708be101468f40f1876a17b42d585f7024213ec362912101c61be40789455017e14fa090c5f713c60e3c46895568177004c0bc804f01762ca44f4942705662bba05dc01302f2013c2c880bb13e213dc30a8891218e2f1444140bb8b2213d430a8891218617dc1758f0b05662bcc2cf80ba809f013c0bc81710241013e0b88ad102e2004c0bc89dd003a2b0c3c081eb083e06842fa817f159a060c47288e9102e1f8c027851f159505fe2fa89dd09f648bc44890c302fd07ae009817115922b4427a85910c2a224486181838bea05fe78582b3158105e615f8012824731bc7c241218bea0b42027c4f101821b6c0bc8123024209f4027417989de19a49cc4147876a4c442a992188267061c87641198bea0462098c3a516ad04661d4826e8197167c88440258a0604c2009c02502e22b1c2fb8adb0196279c58f821f16421e0427d801301c61b1499d80bd0182431c58c88910a3e4eb430a80d50b0a2c5a073c5a5030e0c52065c171004a2b1c56d8013163e038c99d87f71042040c00d8aec814b05e40a340258026038c0b880a5004a032c2fb83a703d6431c42082a713be2b7c2ef8708819704644ee40a58026038c00e80a50bee0e9c0f590c710820a9c06540a582e2007456180250c160292012c013004a17dc07183a703d6431c420801d2a02032ea658ad6804b17d40b88013157e00940818ac0811708c44f64013811605c43058013034200744f38afb15b62b1c2fb80cb01ba2c642ef84f10182184c6f78893112e039c40b886f0fc6279c58c80c11c0a2c7c28986db04fa107c13f8122819705c40458ac715b6004c58f89e70bee087c5908781284e2bb428f80d528662c241a6823926de0dac16a82dd0e7e0822045c01302e2032c0458119003a04cc56b890b15bd04ce1c582a7184e210457f90c7218642fca9281610e92552ca5a80d482332b2c55f87e715a1032e06583a70116004c00e811915ca2b5c48e94270712172c1e68ae7108221243c090c7218621cc85f95251466147c09941198196022c3058013054e0464052c761014904ce2a980d48233210486390bf109221cc861801d160a28cca9285830aa612d406a40cb82e217d455f8013003a2b0c1688781014b147caa580d4811705c400989dd13e20e9c2fb89df08260a9c42087632a42431c861858309ce13d485f952513d2154c0994063876208c2009c063056a004c1478aec80c7018c15a80130b06022c0ba82228117140c0654063856a018c009801d15f62b6c58f8aed0a06249c3d588eb161221cc30a84f5162e02941fb85ab011503f60c2855680c7004c0b88ac68027004c03180fd0231032e05283f7275a0d7c23a80cb050e03c4188411995ca) (ReplayFast.packedGroup 6 0x33c03083a9030202d4631406180c6033c2fa8013063a2c840e08a4d09c6184444988d50f1a1cd439780d306e201849828ac680c7004c001954b00c502d627d887480c7156459040138166004a013c6ed06bd004e0318013004e02d405d83af017a0cbc3058aa2817b039410f40bb961202f413340278826272401389e6802702ec001801301d6152430a8891113a430c4258b9b01fd02ee00185f50826184444890c3229624f451140b385660002031c0010566030c05d80cf01a217d42f6878100c6035428c930501660e241d480e5067226fc11188f707d221240b08873061a30a459440e5948a18d452b40b3a60a00041de8b1f158e13ec1da8615112202cc0e4811d0702326426484c725b9018e00080e503ee0ea41198a4514ae290ca4584fb00c50396000821f163e13ec4bb81f7158d034e00081f70231034606180eb0177013c05d81811499033e209818113cd030e0008013055e004c07580c30006552c001800116320bbc44890c327b6552456340c3839e000a05ec3390c6d02ce24191ae80c317d430888912186431c0d0806103b60ed499d948d25924e2410080e502c61a1c35c828a81174f444fd40639082212416b947e80af079c001402f89de0baa013c38901ed000e009812705c50006000800303be009c02780fb15e6009c2c4808b0006000402b8af709f6185444a87cb0542225c43281ef009e00bc19e81b900c62bba045c001005e27fc00189e0805f009c02780030002015c0ef80fb15e616240178af702f62bb2017c0f113c1009e0018a470002009c4ff8003016600bc1384027804e000408a81df0226035402b954b0116000400180b301d60aa402b40b382e2291a045c003110217d4001800100ae2bb41d484b715ed009e00180270186286450985fb1435009e001800100ae009c0788146804f000c0008027024e031c080821314fd009e001820b139d000e0458027022a000c02781a10002077c2f580fb0166162420d837125aa121446240b3804e000c05e8c29009e00040ef80fb01160eec1d985f500ae184430a85b70bc213ec59f8b3716521e041cc835f275a50c437680b311ca2b940f88386817b000c027800103be03ec44890c3124e50c459b408b8002009c08a8003009e015c0ef80fb01aa162402785f5011630a430886150bc213ec59f8b1f165203ac1af93ad0f262b92045c891113a430c4258927170a2c7a01ed2b106be0ffc01e40278006000401389ff0826132c4f840278006013c000805705b2077c07d802701aa02f4068402780021824001804f0766015c16c85892862073c11888e70202140c89691d1080a0fc2001c001004e000c0ef8a5702fe249c27d80fb11d60a8c52940038002000c0099471004e0454171939d101d009e00183b30002077c4ff8413019e009c07d808a804f0ecc01340cf800600044ff8413019d000e00180d30002015c2fa838903d5034e52680038006034c0008057022a05aa069c11500260b8c00080572a96034c00980eb038224845fa40eb8c163082069c11500260b8c00080572a96045400982e307660a0c58c40038bea000402b81df0006034c1c880eb029605e40f580fb1541052e00189c881d7031c4e440d3800617d4000805701a603ac1c489c90a821be419d8c3681d7015c4e98aa702f204041098aa081a70ecc0638027804e03ac4f6403d82ea034a001c3b3024e052c009400180022b04001803d0bc2031c012817c807b00040018127007a2b0c2fa800102de0e240a78ad082df000c063800102de00945698419076605f42db8acd158e2afc1cc825f28620cf41e4827b11c905f60008225159905be0008003024e290a000c003000205bc063802527a22bca0b7c0010006030e0938a468003030c0018127007a00042f08c15018e009458085e1182a0822000c127007a1784063812702de000452b8a531236033427a8a4e8003031c2468127022a000452b416f824e2922061c003018e030c0b78b39004b03ec0f08385004a0a320b7c003024e00f405ec781018e02f4146816f01f502f6063841909062cdc5808ae1124e1bfc1c788e511d2205c3e6865f164a02f40c540c382fa030c8d4417da866152c1d881db024e00f40638a4914ae296452589270dfe140c20c88e511ce23a447693f1148a4fcc89688211096058412f82c300360a6ca8080e3045a29341db83290b0e08c44538ccd07e105be0f0802482d7086c009415d95962b14278831a8297060c1714147aa96284a089c0fb004d03ae027828313ad033e1d980ea8007033c0018ad081d7004c11882e2819f03ac17180cf00062b0400984fb124e23ac3208a4281d7033c001814b1581033e00189dc80831fe4475928c8007010457b800305c6004c020817d019e0b045798a4701f60cf465d83d91919000e185800280c70d241fc404181d6033c0018bc50ff223aca1380e924321d2403192c90df2431c44881130b06231428c92190e92010407d86fd0992312a089c61509ce13dc59b8b290b3a0102075c003178a1fe447583b12519018e009943105c5010630280fb1cd60bcc0f1811280072784067806313e2104c37f93f102c20b8c4f6891b1076139c2c180030b9e12ec94282871955000e07d89ec8003178460a8391076217dc0ed8f0b0dfe057448d883b11ca239c47590c327e2188427a85530aa2)) (q (ReplayFast.packedGroup 6 0x7dc016804b15cd00b656a802d15b60ea456b811d00ce2afc3018781073a2b941898ad9077e49540be80b721a1012e016804b0f0e1ec2026c33f26f1012e08e804b24ca277a025c115005a019c6018abe805b04740338abf15ae012c57085f90e9e00b456c923d148a163c572804d00ce2afc78581ac809b04742f282cd00ce2afc1a1804b02862b9c57085f92abe05841ca90f30c06239447388d5225a156c28a85b3040601340c5817505ee0a1429e85a71d2e1cac6208d0715be12543c4420383be49542ed829f0d8602da016c04b005a2b82025c067157e0474879860303be012c06bc5e50a32035c8ec41ad83ee2b52025c067157e04749828ad90c060f6c2d08ae7099a2b7c572863d0ea21b5c7c281f723f2012a069c067157e047419e8331148a48f456c406780ce2b6c572820b0411019e0d68ae1043e146408e85ff040629142d482130f5a019c56d80d315ad06b62fe83b50416277c109811d251a23ac47687f9109606b457387ad15b64f8ca198b9b15aa086c56c41ad95ca1e1c1018a45023a16a42f281ad18f22b7456f863d0b16083a10fc213078a1ec2105c11d0a12082c1018a450b32047210dc65315ad084e1018a45023a084c2ff8fe70239084e08e8ae1043e277c10d8adb15ca0e9c946821311ca2b7c46a8d1b24fe2b9a10fcae5043e2b5ca13943315aa194c56c421f849a086e1018a450426086c31e8ae515be4eec573421b95ca04743c0839910ae238c2f48d730ce61bcc60d8ad90c9a1aec35e875b0ea2355c85b86ff15aa0ee48c6860125a20992109c8230239080e10183b5023a4f4457080cf8b42033a101c20327a22b82101c2030b360472105c6010239080e56e859704062b6c572811d27a22b842ff820b254218cc56f8ae70c7a083e36b8f6c8417080c56d8ae50413277ca138878819f141406741e98bfa0ed4a2781e884070cfc1018ad726662b6457281cb0ca62b52101c5fd06720e241d3811d11f626fc1f48ae1108205848618642840300d43a7841a839b0014081410583be0a7ca16810483930acc07881cd0566072457c41f18906140430081f083930acc0e441f187e60a1c27041cd85720acc0e68ad4822314042f3811126a906ce6fb8e2b036638fa0e6c2b3057e220c4f083930db21e1c15c81cd0df22e1c9338ca515e207be3008e970a0231e42418e81278a05d44be41cd85660afc4f08787057207bc1b881f12abe43cc0e6803d8c02179474b8501053a54bc0ee803c83e31e1c1b8860103e246c40e68e970a02120c14e8e8100f6077420e41f18f0e0dc49c181cd839a2bc20f7c60105660afc44189e10bca0e4c36c87870572166c28c804b18f205d431e8ca50bb611fc57880c10b7907ae2c7853a83cf362c70581171cb5077631d949283b7179c95841cd91460d843df41c987321eb49a28fe302ad07063ab8b450db22dc20dcc6e116dd05ae50788e302ba049c36d816a831b059c0b48b6083170dfc02682f483073ccc6c581af1d3906061df82751cc5007600e810282ff13042ed417d8f020e7492a86bf27dd000600093d482f700040c64091800202420bcc001173d05ce0008a6682e30004513416f8002285a0b5c0011479058e0008a2c82bb000451a415980022c420a5c001143d051e0008a54824f0004505411d80022b8a08cc0011639044e0008b26820700044f740ff8002276207bc001147d03c60008af481d7000459d40e580022de206bc4c30b8d034e60f87ea81a3077c0a1955f0c4e43ca067c5fd09f9015e1078056819b169c2a240c783ba3cea062cd9303463a82058c0b1024a2e42061c7b1000249945f94089802e122c04440bd8172472205dc075083902d63028202816722d442e803480c7142403140a38a1e166204dc5a925bd025e936808d8002035a031c6030b3101860308855203240743b790ae80c31cac4439019212e1dd480f40579ee23dec3b58034805f22bc062802f116210e4822402f888a5432012c001143e285c51f928b144d00760008818800b00040b940039f8e0f0a000c00103ee00942f0830500ae001400e808d00020abc093802f004a178400189fb16ba02f45b34057804a001404685e100ad00be0008005003a098404682af0736182c00987b5197632f44504025800a02340018127003a0004157860b004a2b4c56389dd00261b4c1d480a302b90096002801d011a0004157860b000650cc01286d30f6a4fac58a4025800a02340019433004a2c340178b12804b001404680030be6007400083bd059a0d1c0098d9d167e192c59940138f02025c090400580260184582806315f600144ff8ac2800b004c00287f100c2049c52480c7182a0094580406380260564002c01300c2000400282b715f50016009800100c2031c1588ad70bde1e040938a490752522c4208103000a431c8618ac3132e4dfc37c83a116010186059801313c62c1427d8afb047201840098afb0752278c58284fb0c2a02d4448838b21862b5ca92874f05c5004e0318013018e049c012809a80c7004c05d806301361b742ca8591019a293a05ec3af0eaa13ec9ba40bb80c2004a031c587002501862c38002809f02fc0e6401380260ad40004013802601842fa844b00c629644f98b15054a0dc402792a30d3a23ac3958873292a30a4595406380061564001802d162901860598013063a) (q (ReplayFast.packedGroup 6 0x56603a84c1011a10720abc005037a3d320aac47b03da0012090c3a90241053e0df8e27091e38a209dc47703160012095c26b000904862fc874f0b1e4aea085c10b024100ee291803a823b064490284d30819044e1e58f60820b16a404840ff87521e5a06bc8230121034e06b90b101a642e206bc0d70eca1dc485340d7a1661d9c84c40d38ed64292051d4270391026e4f1802515fd020e14a89dc809b069c048400582260014595804d1592020c3d68b17165217f4051809b15fa0e2419d849905f60fa40bb8b0b15de05843a4813a813701345648113000a2cac04185fd0f5a2c5c04d8b0b066a1d4487192a8813701345648113000a2cac04185fd16521eb458b865315de053ca13838b013627a2051c04d1592044c0028b2b010617f459487ad162e293c19f933303962c2c57780a31082431c86193af291a4b2436a92a8814701345648113000a2cac0418b290f5a2c5c19f81cb15de4ccc58583b5137e034a041c04d1592044c0028b2b01062c5c0518d73149e035c9e88b2481af3f8c08940a38466044a041c08302262bf4aa58fe31649020e00280e11655013608980051656034458b804d247a2c2c19a83a30c0605649f683c1164a1274433816106b652fa026c113000a2cac0688b17149e0ea49c88b25260a2c2c0fb8158800b044c02680d70342020c5648005162e028c57e83952abe43cc1dd8175020a2bbc07f8b28820b041414f9255100103fe0028b1701062b2408990f301c6013459285f921b2097c15c8adc81af020c5648113009a293c91e82248147001458b811301062b24aaf8161009a2c940518a4f247a04ac58540a3800a2c5c08980831592557c0b0804d02ae2c92041c04d164a020ca198b0a810701345928005162e1e1c089954927a21d3c4758a4f0ff20d2ca46803502c216a40ea81d3064e056c57e816f0e623dc42a88f58809b044c2cd804d010627a45648b29000a2c5ca138aef0f0e044c63c8b230dae0abc06e863d01fe382a041c1130bfe4a84591804d1592020c469915d01370aec56e4083822617fc93e939a809b001458b811321e6077c2ff80d6800b044c04d85ff009a05d40518ac903be00145858651066a16c41cb872b0e62041c2f2859b0a3202343ff90cf024e2bf408e85c9091605540418028823b028c564804d13d2044c2b78b23055a4ea4025400581462b2404d800517562bba002c09b01462b2490281df02ea0ea40898e771082430c08e87490f4a1be400285e50ad9047608980a31592026c0c8811a814701344f483eb1276044ca8186cf0471026e1738b24809b028c592809b149e1e1c87b804c81a7194c57e40a381462c2c0899305159217fc04d8a4f0f0e43dc19f811d1a01026e08980a3161648f4564809b1651028e594878721ee044c0698ac92866437c4b68b251a36293c2ff80a31645026e1d38787078a133c04d8b228473114c59142339fc60892118d56d080508963ae80350e9e4a02109c39506f500862fe8020841f019487280f684170fec2e142058732502a0f6c20b041e08141098dbc83b3149c7f241718c7e24020b7c1d92461058e2f4817a82bb02fc093414b824e16fa07bc68b2451001607b81ed081a166c00241279006014c86740ff804a27a207bc0f72a2e001407dc50502e903de00291d9000a473c0ef84c3011b179476e40258182012a002c00502ba02340ef80fb02ba052c08380ff024e058c0b780f70672178c0fb9305004905be0bd810282bb007401680ea824f31a40fb930501c605bc0b8815d0572049a0aec9f128ee006a07dc0fb02b905665778313165100b64ff81190576023411292d3005a1e840ac402d85b200b2112c1f701e1088e1a28c3c843f2b2ca988b2c84373bec6f081a31d89084e107842b1ba5083e1058205088210a46df4205888a110c102420b917e5384223843120b908262e08ea4840717a445c418b83161ef4477896a838b3b4c6c581a31d3906fe802900f092238aa0dac5a7229d051e0488c79028d06b60da8ece834f23340d381a303623b3a0d3cd87034e35ba0c5c7bd031610e42108dbe831736c4216903080832c7c59b8115008249b407540418082295a0bcc5ad016d01060bc804082fb0e2c9bc404195a20e9c020953082f327c49698b1306662dfc1ad937882ef0ea49714157867a062a08ec8410a32166c9cd406381a6018c0bd89ff26f60aec508817706e60da43da81790c7a023408e835306b104760df81c503860bd46f3914f20a610fc21390ad08ba41da069c11300ce034c1d292d306262c2a069c9ff162d02de317857b0c51019e96690d325a6055a025c02d023a012c0338abf0c0605f456d863315ce0e44aaf8161016e2914069873103162b849828ad9075e1d4463d87bb0f4e33c4416418b8bf21d3c2c7824282fb00b405b8a4506720e240338abf270a4de44208ae1260a07dc56c8ab915a9050e1d78312816f019c55f80b7273a2b6c9f68ad5023a48f456c83af06262b9205bcae1005a019c55f811d247a2b6416280d3297e0584aaf824c8097047402586250b0600b40338abf0c0647642cc85a715c2291456e85f91186034c3a78ad9077e12740b0824315ce1eb456d8ae507521ac4021404b80962b6c2c18067157e0474aaf8161005a3f8c570814301a617e43a7824315cd012e016811d1fc60c22016c067157e) (ReplayFast.packedGroup 6 0x42820e8c3011035072e036840e837f06fc81c8dad04d240b20dfc1bf000a093482d41bf9b76090c6e3417b9fda09347f840ff8ac649d203cc17b00f2144a071c6230b8d02fe6c2824d1e9d008614087310b71006e35a801b00422cc4141800113e1013e6c082651e79010613e8d8a804319bc00d80eb0cd6139c0ed401b8002006c3c386b504fe19bc33680210082013c1b8866b0c7618fc3ac874f1f0a0ae40b5404f9006040a020c27f09ce040c2f2878704e5008635a827f0206139c337866b03b5006e35a817704fe139c337866b0cda006c000810310ae076c51c401b82221ad40bb827f09ce19bc33580010036076c337866b0cda28e42f4801d143a552c40181a68037076c51540098146189414940018082000415d800901fe06fc00d8279051a0b841d483c71082210c46a81d1159a09e407f81bf00360aec17083a9078e210486190c700020084a8a948d27124b240e580e302c21d2437c8b0f15e6142430084e109be1224738804f01021a9c05785a7017e082a0e8cacd218e2ce446081d1043d0b2e9f787431fb50afe6c0827b1b110abe79882551b110a6613e8f42851b03fc19f8279803606fc15f8b1a837f03fc15d81bf067e0b849bc41bf80120afc56393d101ff000413c85a9057e293414681bf0576000417080fe851b00245214279800231e40df412b8256492c0b1425f993a324400282c484232c1436d8bc680cf019c8318dcd049a40fa099c5a3026506fe000926d012105e63c88fda82c7058c0bc826704d637520bccdc1047a41aa0b1cddd212609a4839414fa3be000209acd931e9a04561268f5c8203379c83b824d20a503ce0768dd51b660a146ee40ed81da411c11e904c81db0a1c002909281bf037c6e08dd5048636ca06fc0df208e09a481940df800a093483540db82164132053cf072a8600fc6d6406780ce40d41328db480cf09f415740098012010600082bf259a0102032c26b1b09018e0df8163029d0026000806300ce050c15d806325a6037c000937b06f20b3c0488009067e006c03383a5171e010c288822480370b8c05340098002037c9bd8379059e0244031806703ca045419f838b04be1bfc1d2938d1082210c861881d131a205c3d28f0b0036036c34785bb00ca07fc11a87c91016203439087df01da002405682cb0e8209e410886cd0ee5037e171817880c700042848063014f47640004063814e018c000937b06f20b3c1b4837325a6040450882bf01be04d412a824f26d20bd414c875d07563ce2053c00126f60de416792d302022844053828d026a05e406fc2bb01e64efc06f42e38a120002170c38b00950ac61588d8485bf41fc82f953f1de90b766c382671b050b6e84c823921050b6616c904b210609f46ed42d985b2410c13a8db885b306e40028dd0858b36241628d8685af0d0c1ca82cd29f64474123881485ab3d347b4823f1eb907c67a68f7f04f63da20f7ccdd0aea2052051c0a303de3d0c11f8f5283df09ec1308f3c82e718243c5411180020732085c285048641ca051cf4f1e7e092c7af403d9ba20934833401f857e00f400f9467020605cc0518a56807b0afc00f8a57007a2724a1382b3148d00f6aaf8a42803f0afc0e682b303de02442808601105e0afc00f90f3007a044200fc5010bce03949aa810b03e20a7400f887083df180404885010bce459415f82d503de4ca44d4807723a107be28085e722ca180438f916f03dd0b56300870b012100f65c3803c859f077c0fb8101059d0b4624f91c8859f140424184b303e231e42918e16851b168414642c79bc20a146dc42c5850a3602161cddb1bc2099c6e242bd9b06090c6c042b7856e38f471a82431c610ade15b8e2f049638ca15bc267050a38b215ad04120ca09346e742b19ebe0a1c79f42af9b8608fc6e642ab8e4e1d620b7c16f06450a7e14f938283fb07f434580f70d72202c40986391cc90a9e2ff915282b7056c11141798002180c15f817900c504c6936800082334994000410b970e491a078cd7f1e5e06ac76440e5802a54b439440c38a0a1044239409f84fe0a9a016c3bd02150006075802d057e0ad40bd82bb01e2000406180e50262537404f4001857e0464075802d056a000415d80f100960e4c3c142a982ee0a9e112871a82ab0554299813a854b11e414942a38726012a14fc66f21f5025e04b809085270a4c7a98f6b04863d0a149c29304ce0a1479e42939ea2092c7a0428f9ed6154c768428daa9e14143fd428b8bca2292002c43d00090a1e21f8004850b10ec002428389da0012140c597000909fe27c800484fb10e4002427b886e001213ac443000909c62c6800484df162c002426b88660012134c4310009099e217800484cb10b4002426188560012128c4290009093621380048497109400242438846001211fc421000908f6223800484731114002423388820012112c6b1000905ae363816a809f191c027418b8bda062a07bc06501ed019e033802c803b0074a9341ed80a6100c295817522a1074e2d0886a83a3178c3af41c18cde21fa00cc0190e7506f600a86f6837310d400241a78836035496a8370816702cc6354087810e00120cbc1c1037106460eb819d012105060a08145009b0744026418b8e724eca017c02f08fa00120bbc4eb0009058e24993e881e7003400880f3032d00760b185e90039))))) (q (q (q (ReplayFast.packedGroup 6 0x4440ba8c79025244fc0d6812524e24e0a0d6c1110bce4bac09283f2825304440d6812907e506b6088860100ea04b438f418d831a06b46e7827b1bbd06b6143827d210d06368278db7047241020c3d355022103ee07d811082ef0d3c3d841238b4e044208fc1110b4e05d208ac9c1022a512c6bc4115836206ac749410ba3aa0442081c59b0221032e00d80cb13d500861128020802f005c35b40f5857a361c7a8824d1e8103c646b800d119d03ae30287fe80f33614312807881b7021407881a90359036608f933a819705dc00d89f08187078c0f08028814b04442d18187014a1464a5b8bf723b217942ab84c102ea15cc0f1802901924c6c0654097847a00148284093858e376a047c0172239008619e802080f7041c01940719de6154c83d403f80e200fa03cc08f1b4d01b600b90fa80bf05ac31e8f8480671d748d08034803b0e540818343059a017c00e84d50065007600e810300be01b412c871680db040c02f80c3003b017c08180f90f5a0b5c15c863d141e00740f7824501e615a42b38902803b0074081405f820603e43d682cd06860e5402f82d700d200cc15c801d8c7a283c00e4033a29e092200ec01d0c4a00ca034c08103dd017e08185e508c2040a01fc5e5015620042cd87fe807b179c9244033806600f4839823f210900f613d824b20bd00ce826903304c240f200ec01d0216036c1339032803b411c849824b20d5006e13f82831661005e00d8017003a095c338866f0cda1ad40008259048e00cc6dc90571fde3efc0188fa10ffa43948bc885920b200fc81b84c9098e15d401e9054807f18ec31f9209240e072a019c66d0ce219bc01982f305ce01a46cd8dc5007e3e84036805e80d304540e6405f8ffa43948bc80932412072c6f683010a9622ca019c66d0ce219bc26484c700f200cc0028f8d099219b4338863b00d2017c79340699d0e39cc8a4806880bf03dc02f8f1480f3359c1678da280d3017c01e8f2680bf202c8a68fa11f2100f634580f71dc6392200dc6b5002e007412b86710cde19ac336865920523ed48039023007e09641238da91fd6093480584c9098e39ec0fe9024802f006c00e866b211e0444335866f03b619c400d8f0704ae1ad432c801720060bd401f8259048e06347f4845d1dda00f43fe90e500d240442b38170807b000410b9175007a38a200bc66b0cde076c336867100363c1c32c800104b2091c0538017042e3e848ba8e39007b09b406e40178ce2006c33780a70cd6076c00e86b50ffa201487287d71ba20b6401e8ffb08ba216477b90910cca3a2c00b800d00f603643bb401d840a19ac00d801d1ec21424280862500be19b442b8601003a006c337866b0d6a1aac15c80dd04b2072406f84c928fa079c4f8871b117622f486188d510520a8c95f89ea80bf007412b801b0cde19ac33687b71ec218940df8122803b095c00d86710cde19ac33686b50cb203ac03c8f07040a076c02f87b1003a080c04b81d10002096412382c105220864172809b04223574711833501e908661398e28812f007406e809705fa3cb204bc211012e3cb2108c2111705025e19f809683a309cc71c405f87ae19ac33686b5003603ac102837700f21ec402f81c905661bfc45b40798c4a1ebc3db839900f103ae335866d0432081413b80eb003a0ddc10187ad04b2140410f85090136091c06e867105820a4411486590eea1da46af8e1b1c4a39040e880f4845303743368e0e843f0db41b485090ce219bc33686b504b2091c1608229043e13249ac422985ca1dd43b48fd3037f200c0b840eb8f62081413b85010c46142410c805f0d6a095c338866f0cda18ec31f88030a8a106c3ac822901d631f401a854f0aa606fc17282eb12123b5a0dfc1bf1e0a3f3c6bd42298d6a05d412b801b0ce219b43559523057208a40b28197107a072213bc2050cde19b461842058cd619b43d782050f6d09ce13b804a81d71ec415c830680bf017c0758257003608643128f2c84331ad412b866f04b209ca0c6d003201a00146d2405f84ae006c338866f0cda1ad412c805f01d6063410c82ed05ca0baa176cd990eea365210cc2eb05ca06fe63e80051e05063631282fd1e0d017e000824704b203ac35a8257003619c4337866b0cda1964582801d0f620acc16b82ed103606343128f07014e017c10c845d0ffa00d40df90e500d221646ba418d81d6180417f8623160a548c07581751006170c9e9841b0f16066452b8271031a3b3a17fc63101d50bf61728f6485f302fc79f42f5a006402412c82f4837f3fa47fb87691ff1017e338801b04ae19bc33686b500be202c8a6825905f9017e12b801b0cde1ad412c817b00be0be20bdc17b1b3d017e0df83031b76418402f88590d1608d415a8ee306020bfc7784303837e01b4445920901260c0415a88b30ad635d41268eee85ff15ac459403d807a410a17ecf07014e019c7d082f9a006402417ac24d1b49045614681150d810b9e1738dea85e73fcc1268da285df0af46c386c1049a3d4215ec2bd000a09a479e42eb9e92363c0028f7084e73cbc6bf80051e51087e139821e85cf415c1269078859f36a46f48deb1b72366c07b803f18a5070e0e180151dcd0a361468269000a40da146cdc5048636e2139c2731b6a090c6e14279849a41c2139c269000a40d210fd04920da09346eb420b898e) (ReplayFast.packedGroup 6 0xde2028259048a093c12a8ea71d6e3aa47558251013a1a4475e853300923b9c761955d1d22199c1728ee3101645347d08215006e09b46fa832f27fd027604e826104f63aba04eceb3047e3ac204bd0750472371204ac095012e37141288dd0812f09d41349066812b420c6ed826520e1024e11482830a46019a035c093012e4264143904a80af015c83a9037050e371202bc057049609ac6dc406781c6176c08f820280af37841269050809b0a3482582791bb5011e1d480428057021441382390435000e0008047249600ac00181ef01963b9c026845d05610136023802b00063b9c065924b03de04ec335911d002e0ad43f9879100ce04ec12b876905e9011e000802b000607bc36380cb008e54fc22e8575009a1fca023c00303de00ac0658047081201aa023cf4f04ee361405f826b1e7e3d7c0da85330fb6005c34d8f0702063d94136867f1e3a199c4008301136900ae00181ef0056015c20480010196011c76640578056000c0f780570382028a02bc02b000607bc02b87db0145015e144826d00ae000c01581ef00d709640514057800607bc065802b052242ec09d866b223a01b400b869b0dde0ad426d867f00d605ec3c885d100ce160402b841b0ffa43943a9823480af029ca1e8f06808f02fc6c28f3f0a6a3a640d18104805700ac0df80cb0fe6000c0f786990d461b1c026402b800607bc0158001008d013608987ed1ebd011e065801701ba3d7c7028225166200944f8402b800609dc048800101960ae41368017000607bc36387b10f221bec015804701763c1c0da82b0808f07bc0898f5f1d9a1974015841b010202ec0b48f1d04563612015c567095a0d943f440038006087c15c863c80070134001801703161fcc10481cd02f100160a282dc800700140018091029e013407a84c9098e015c136815900560d9c09b825f008a116a015c22902ea175428c9569083609c41a28f1f1ede3dac14380f7058a202c22d914d0056011c4428f08800b01341494003809a03f41b487b10006013400280fc8007013407e84c1099207840e881750192027404a841d01020c9c91086470fe6306c15685db0f221e542a282210a3a06ec0e3826303e60c9400140fd805e03f41758075083a1fcc0e682ce809b06441ec82ed05c61ec4204924b001a3f6402681910cea1e440a5812b03ee00541a68140825708a40bc851b02561bec160412ba29e3f64925840905d21e1c3c8867502960bbc60d826d050a0204352812b1bb2425c135906e85df1f6c00b869b04da0a12176c22905da08240bc42e98cea1ec43c8814b062506467ec840903210a1633f802b009a0ba40d08f1f10020c0414242e9832202441a6875d006a3dc47848e9b0e3a0ba445442859b0e3dc44828f088317005c34c82ee815f00548b9400580ae07bc0c586e70dd602bc00282ef0549001634c81ef050a0014162428583de0a14162405783de1f6c60d863d0f22062c18a875900ad0da60f7829305df07bc12c82ee86cf07840f781d12646486a189c26f08350b7626484c5222d0a1611e8287068900167b580051e8504ae363812b024e106c1338f6b0a9e3d4a133c2dd047a09ac7a841c1837e005a088c2bb04521ffa07ec0fd022103d611482ce8153096434a829d01ea11ac0e080a88463091c11482028153095c0c84089819202a404e8273025208c429e81bb0111090e15d86af0ae2078e0f1925882b3394472b82851cb1032617582430152025413982bb0a3204dc0dd80c902ea45640f186a302b1090e1398519026e06ec3e241b98d32005a07ec1b9046603f20dcc24304a206e48184243a076090c82e40fd8222099c142902c81130c4c18a851904e60aec07e8b89019205d4044814a86c70b84a4343618576005c047857686bf146409b435b802e023c344414191e2067c0a0828a8223044481c902f04c24112088c11120b6092c83e4111847e09ec834407980f2044201ec03d02210bbe1778110826704cc08840e381c604421acc79b022100fe01f811080130024088429f853e0442145c28b022104de09b8110854f0a9c0884353895e044206bc0d702210416082811082b30564088435186ce04420aec15d0221049e0938110846308c4088414b829604420ecc1d9022102360468110869712cc08840d181a204420dac1b50221033e06781108413082408840b7816e0442066c0cd0221074e0e981108287050c08843478d8204421a2c6b302210d061b78110867318cc08843338b6a0442198c56f0221046e08d8110853b0a74088432f87e60442196c4cd02210c8619081108653223408842f185e20442191c84f0221001e003811080b30164088431d9046044218dc9b702210c5640181108627433c0884311aa9e0442186c85702210c2e9c1811086134dc40884305a4f60442181cd7302210bfe471811085fb3f8c08842f3a4d20442176d29102210bae8ec811085cf3a5c08842cfa2ca0442163c6f502210af689f8110857717fc08842918c360442141c619022109de2d4811084e7168c08842498b420442123c601022108a62f28110843f1eb408842198a0a044210bc501022108463178110840b18b408842038c5604420fec629022107be312811083c3188c08841db8c3e04420e8c61d022107362f481108397179c08841bf8576306a0d8c275212504a663c8110824b)) (q (ReplayFast.packedGroup 6 0x53c02e8405009a01bc08a853d0f8a043c13880ee80df01740a780ad06b601bc077c13b011e429a056c05d029e3b6c2a8835b00df007c06a405d829e3b6c02e81b91b8a06ac1ad801f01aa023c037401f804a007a02ec1b920e1002e0ff805d004a035462e8e43022e02b4077800b0fc205b411b413d8452196a09dc5550a9e3be2079c2bb04920d4203fc07f05b901c61188023800209dc01180a301aa01940e180492aba037c065840303f618fc92284de804705d405182e3050607bc06a8cbb00e2070c02480f3004605c401a40e188360dc40708018826f147409b40a381460a4a098c4a10c79028e05181ef02ad04b6197809081ef012407b410f81aa0c341b840bd828a482205dc731224a23640f54077872a519c4268077283102ce1ec8202812f15a40cc408983760022038c0711b25020e197829d08d2229c1a5810f135101c67bf826b1eb90026004821901190026004808901020c9c038813104ee01d446b802501aa00d41478225071901c61a6832480130024047813104ee0094038400984ee04c4012800900e315f405980d48013018413b812900121fbc20182770f8a19e4459834d113101be038907080c309dc118402584ee0092020c0410372025a02fc74f0cf5009604683530432060c0948061026205ec1b8805f00de0ae431e8025166209bca17406f827a04c404184c3099201bc0bd813b048e03ec1aa82b7009204b42018e850309020e030813d026205ec09d837100be0d5405d8293064e02f442682b90392020c0748e74817704f40bd8049080618ec0b880bb09ca0a2c0dd80b280c304f41aa84c702d60964149804900c105ae159817b114d04ee15c80dc80bf091c19c8129027605ec098875d23420ae402f413b82f604c44f69471060604a44ee818b057227ac025863d01ba05ac71f882b0275062e0ac826e817b09bc7034061880619e4030400780a6077c42680bd000d04f60ac8247067205ec0c1818b010208a40fe820309920f6442681d703aa04f42ba807f2a5e067c323863b102a1d1c030418b845204a40c182a5048e05ec10183d903ae21fc29e818582e201820c1c18302f600040c282010422086402a418581ea086404741838372116404641818a320d820bfc21905d505ee044817b07b20bf20bdc27303aa06140bc82bb045214640f1825282f3171407d830482c7099c6c48f6b04d23d4a0aec261213105661148310827727cc0128b328223040c088402f86c200ba05bc247016d04ae0918310824f091c163408d84ee03d2032c08d00c9010602082f8823f01b414e4105a0f642441328dec811b023413282391ea5025e1588097057d01967a780651ebd04066dc823920a103f624182470e660a7207bc1ad01ed029e03a80a701ef50fc15e40f38be23b6a071c0490d9500f60c083410079037eaae832e805f040c10b802e802b00546c240c990e2066416992ce81530b3404092cf28a1025e15882390531024e0f78d92811b36241308d82809f023404b804f04ca3782046d08920ce09ac6e8404f84c2025a020c04f047e09f46c140159d3206bc7964005800a010400a816303de42b41359076802b005400280df03de0402033c2170121005600a800500ab02a400b401584ee047c29a82830cde32940118011001a085c08281c50306024c081819b002a0c5c26191148083001402081631baa3704171808f04523e14191854f034d01060f78de6800b01540dc83ed01e601040718ca518460014141808d0982149c095400583b601fc064806703420012071c2871eed010602a80e30082372a071c05504fa3d82046c1cb042e4ac202acca501c603f402a808d0396091c10b848301ee04ec76e806d0e6503de10b809d28f50236071808d00ab34e4685866f00a902360718ca5024e13040ac808d194a05048a784c9098e0204078811301ed056607181b92099049e7a2824701fa038c6528127011a32940788229210a176c13a85232125049e8a780fd01c6134c2688127010203c48428275212614cc29a80f79fae3a24854900121563b0407b8145a1ce4b12093c48909a2134c07e80e3082e040c093813b83624212093c66f119e081c0ae81270e461cf488d40fd81c632946d98ddd184619bc07e84030452003446b8edd0206130416740fd9846329424182a707060a7a071cca501c636cc61180fd1baa08cc6e5813b1bca050612384c11d0904ee07e87711ba9044e12384c1239103f607e8569022614d4095c1c50209044e07e855f184632941a540fd9846329404e80811b42308c652914f0a6a365c6b582290a66148c123889f1bca176c6b292c509a21ff41078de281c7329411c80e3022604ac09d808101fa453c29a82290a66148c0338eb903460502033c2470982019a0a0c239047a10146528d251fea3c1c84682df113e4b1434f8e7d0ffa422c8728f9e81fb329407e413b822615a429a81c48257038c0898239047a41fc6988ca5048e13048e488da822708e411e8113029e41fc09580811ffa132410b84c71d06453c84d8fcd1f3e202c408914d00621f5c442896904da037471f412b847a08e4089907f1a623294092c2bb045214640bf41138472329408280fd81da349404e40ed83de0c72071c6ab01da08e481e81ef20a5032610b8104817f3a740e28ed3034a095479940a780ea049204ec5230695) (q (ReplayFast.packedGroup 6 0x29e000841a812b000406a408380020dc2040c681000501ee000890880eb000422a407180023172030c0011351003e000800e80b7509c0014047a786000a01ec247094900ee1238526806f03a400140338182000a018c4f3000500b612385da80432b440a68ad2803b024c02040038012000c00e80d100410076000803113da000c01b802d003a00ca016c001006e000c012809113d600b42f180bb13c500c6081800102ea00dc0018025012227c4140822504520bac0c081111a5a04f426281628007000400189e6804300040108037004a02444f589f113e6277410f82ff27a21b1c4f680311176002c15440318bfa0ed486390c3291a1e9c0b0874906420012010c001006e009404889eb13e2178c4ee83b527a217f44f6803113c6449446990c303a60082018c00113e200dc3c38025012227749e889ed266627944f585e30dae0e541a182cd0bba23543c482c90e560bdc113800b029500b600089f28007000401b802d012227c400181230206089401d89ec8007091c1148203000200c44f68037005a02441e287b1007a012c001839f28161cac19f8120807b00dc0168091067e05f201dc33f008d000e01b8229000500c61e28031005a00ec3d882f08077000428c8037012227c4112828106c21ec484c40318002146401b802d01220cfc1e289f10f02056406582250502033c1b080ab20fa34b41ab809d063200aa016c001005a51c44f289f102860832016c001007a00ec016810905c227742fe864f13ca0d341ea8075026601c44f681512a96278a016c001078a27742fe806113e200dc4f584cf13e61e0401689e3039e0e2419d849901aa30dc4f286f9012a0292016c00113ba00f40168030807b0004123827713e200dc4f589dd13c21bfc96588e511aa346c4f981cd03fa0c44273822507a500ee01d8001006e037401e815b006300044f283350062438c9c4403d800200ec01b80dd13e2278c17d82ad13c100ee00089dd28e201ea017c0010a32044401740378252048c1238001006e0f140ba803b042e27c408180230372016c01e871e80b7040c05380408047047c011403d844a328201dc123048e00040ef8217006e0f140ba833106961c7c01d8ba3057900de01b8123048e0cb401bc129000202fc18e81ef04ee031401b87b10f0227b43a7805b006a157401e808f0aea028a01bc1290246085c00080bf13da1d3c1a48175019200dc01a800102ea020a01bc3b701020c7c01b83248193032401e80d3014e06e4a9786a30319034e08f80a2807b091c0ef83ff0a46129401e40c980020d241db80250192020c01a40cf844a0a041b090148117091c10b8483004a072c3c0821f0a42033c184819501161372067c0f30009031601980bf842e0baa05ec24705cd025e12382290a32025c2ed407f81f601fa056c217031d00ae015811a814f09dc05340ab84520b2a04ec10303f101f6012807c8133085c07e40978206047204ac21901cd022e13b809680eb09dc86d407384524c6a038c27703ad01be081835e80d703ec18d4061876a00041d489fa80bb000403a943e80b7000404589d280af0c9c051404f803e0d0c0ce817102b20b5c0f680a2809b0edc0b240038622000a01cc2770332048c0024033800200ca01bc6a3055500c60009260805708a42628322802f028404c8028801b000428c81030342021c140822502220d846e9400b876a033a004c22902550016004800504aa068401580170232002c002800d008a116c0ab400d801a3b6a004c017000a0024033402b84b2001200bc0050012035c08c800500163b6c10882d503e201d412d91ff001b3cec0d28ea080170464030800504aa002c194800d000a012405580732aba115400b800b1db600e40158533021e00c40a98169009a3ad41308036809b06948059029017a3faa018d55d025900ae0058210801b001402480ab08aa002c00681110122233c29a8f5d01c209c40ae8240801b0014024800c802f00148a7804900c2003622a80de801708c4002932500923b6c13b85330506115429a835901c6085c0888091119e043c03880bf02ce0ae40cb4005800a09dc0058017000a002c13b8067001a3dfc0dc8134801b0014005800d0506160c0ba86ab0056015c615845080570a1c1a340178a6a00340768090801b031476d400b800a002c355804f1b261aac0ba82870472410c695800d04ee00aa006c27701fe1c7a005cedb00163784006869b0d321a5c6d18dc5020a15541878940801b002c00b8de080173da4005800d04fa3d32006c265000a09dc76d8535001a047c13b82650a6a00340e580ff040900364678091001a0ca40d188d71d69002e13e800504ee0404005802b812214d4015400b84fa04046a1800502ea0272002c005012a0b640058031009a422413a8de0809b08f41198dd08063025416c800b05b6376a005c329061203c2002cedb009a01ac002805b1bb64264005909904d641c469b81750282034a005cddb04d641c469b814f02ea13243518217024a3a1c048914f010210742638fd51ffe42840188685052e002a02dc005009a3b6c02d82c3047a09a483a405b80ba01ac0ba82170282453c089806f047a366c6f5805b1ad901be8588fdf00b63b1202ecc2b047a350a002c04d00d60454029828100d6053c6ed909904d6021c83889f126a60014386820a809b) (ReplayFast.packedGroup 5 0x2141128259055d005e00b81a1017a013a00bc00328ce21340ef81a10452006c1ca834f049e505c0148077007e1464175801701f602e401640298452519c109804500f6013407d81268037000c42680b128ce03440d0801b0246049c05084670dee033403781371dd6509415c8349060e026c0d9401b8006213405881a10572026c02e4003845206840048281010e000c05580948007000c004801b00664e4458f822503ee2bb437f88e12861000e05e831d03420a0401981df010e000c19f802f27220252001c7b102ea00cc58f8003018a02542fc803d06560cf419b8afb16120e749f78743059a062411d86c700a200a4935822f15d900f658f8003012a0894019804307660cc45764033806e0024019403780162b42019c0c5010e0a040118259005700ac6c9402f82ea035c0818519012e0a9c0178da7007a127c1ab832927de05da017c103005d00ae6c281ef1b0d002e019800b00560024140802300da02649e8809501060bfc02d846f0fb500ae0bf800b000600ca011c2251efe08947b581ef00c1002e01980230016009413b8071016e089401b81e10f62011c650802500e205e413b8519013a00ac262824300e6058a023c1b9011e02d201bc2f31efe17041b0400b8122002c10b807500c1008e01981e50012007c04a826f018a089401b8091042e04a47af81b9004500de11282771ed606e402a40338066295c0128047012a012c57b803728ad012e0128047012a2c7ca19954b1626194c5824047808e2c4c00580a4808f009458f83a7066a17f43a890e30f4d00ce0f280ad015e002c04382b315ee00dc0238b3f057201640258b3100660352023d33316260edc01b92190e92011c0b0811a808f011c3fa82a126662c4c043828103d206dc195833d02922c14111804b05460202057d3d1166d02b605693d1012902b60d080710502021c11480ab820602ac6c3408b873e012a030c225018a3d7a02cc1750906085c0e5821f0612001402c808b0ac215a40c9806080b30094069805880bb006c709805d1c0901c610c833280bb0244043828103de381c6c38071025d016602c821706120ca402e40598246016203ac1b9023d017615e805d0a660c3202ec187057202b40ee829d25ce0c2a027c05d00ea013a02ec32f021a03dc065404f80ba0af2006c247009d000e0068002800f091c0034001800202ba059c2470165036612382d081af000408840d581b2000a00dc01b000500fe0008247007d027e04f800281a7000407240cf8002494a065c0012ab903260f38002818b09fc0014087810e000a04dc0010135030612381d8817f0a5400140bb800250fa055c00101d5)))) (q (q (ReplayFast.packedGroup 4 0x400180b3033900160028007000600040048281010e003c00b807d00d20b5c0518535183a0032002c005002308a4095800f8206003a002c0030572004400280a70b1e000c00c8053003603d4273801d07b2036a00ec001000635dc1ec80788037001400081ef0246010200cc1a1019e00640088003000e001400b83b7043e057c061813f003a048c0ba834905660f5c01d81390035007600581a102be04fc28e80190186033c11480110006001c0028017076e087c00080f501f600b409884c30192065c1ec80d902de12f2008c007034206f2003c009000e003e14080870002361a003c003077605d4003808700020072002c003045200140ef884d00d60304261810a800b0bc400781a105fa06f4002400f80220bc4007401b8016000405f81970c7a37e46b081a91c55003e0018395001e14d41a786a10036023c03e80168037000c1ca834f0d42028c034803880230bc4081800f810e0a046ed80018002086409380018022068412a82450052003c19280d70001003e0d080d7000600440d082b3001e09640b8801a8053004400b81a101ad006e02b8327065e53a200bc4490016017a008c01b000621340d080090196012400883bb289202ec00b833d28ce03440ef82b904aa09640278b310c7a08a4051807f00c5006e0048017067a) (ReplayFast.packedGroup 3 0xf341ae83cf066a0cac5cd836311122b0c5628013043a088c5608089053608b412e86ab0e32031401880271595001e1d4884121861e92002c0f50002001413b8a570b06008a002c00104ee01d404840038002007c0818001004a051a000c0070246000c019884d03be001c000808702ea08a4004889f000a024c03240058022021c0038583000a0004006838d018a00aa006c08f0069001e1148006801308a400183bb000a06842e8851902e5001600183b7000a00040048ce3068603e40ce81ef0246040c16b80a902a9002611480050002000c00381230692031c0438005000207bc00a80c5160a0cf46bf4007800a)) (q (ReplayFast.packedGroup 2 0xccc3a78094800f001c001800b158d001e00580011486002c0038009006e1bfc560400980120ab41b140098006002c01b8841108e211486187cd0f964ab404a808d043202941128ac5066a1de43958217013e2b2c36386db0042022ca0540078016001c1d487a511d220843e68ad10002002c521800b0752) (q (ReplayFast.packedGroup 1 0x160009471000d00060028001012100160e5821702560012003c00b0006001c004800d04321d443a78095014a2b12006c00100ce00260038003000a) (ReplayFast.packedGroup 0 0x3000e041c0004003800600143ae81f50129)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30795 : (runProg 6 (evenMask 217) (s30795,get4 s30795 0) p30795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h78 h80 h84 h88 h103 h106 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30795 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7618,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4782,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 Z1758 106),Z5805,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6936 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3724,Z7801,(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z4974,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1894 u39 39),Z6288,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2576 49),Z7152,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4028,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1360,(R (R Z5121 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u103 Z2058 103),Z6538,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u63 Z2802 63),(R (R Z7400 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z545,Z4332,Z545,Z545⟩,⟨(R u93 Z1496 93),(R Z5427 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,(R (R Z6783 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7479 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7724,(R u65 Z29 65)⟩,⟨(R u84 Z923 84),(R Z4834 u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1819,Z6008,Z1819,Z1819⟩,⟨Z2473,Z6957,Z2473,Z2473⟩⟩,⟨⟨(R u84 Z183 84),Z3769,(R Z7829 u64 64),(R u84 Z183 84)⟩,⟨(R u88 Z1180 88),Z5006,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1953,(R (R Z6326 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u113 Z2614 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4132 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1408,(R (R Z5146 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6602,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨Z2273,Z6813,Z2273,Z2273⟩,⟨Z3209,Z7498,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z61,Z3614,Z7746,Z61⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4899 u120 120),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1835,Z6076,Z1835,Z1835⟩,⟨(R u113 Z2509 113),Z7020,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z5059 u14 14) u78 78),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u103 Z2004 103),Z6360,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2719 113),Z7278,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4152 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1434 u20 20),Z5208,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u106 Z2184 106),Z6668,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2990,(R (R Z7446 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨(R u93 Z1593 93),(R Z5582 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2314 109),Z6851,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z7532,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,Z7772,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4927,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z6208,Z1854,Z1854⟩,⟨(R u49 Z2526 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3880,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1317,(R (R Z5096 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u103 Z2027 103),Z6444,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2754,Z7311,Z2754,Z2754⟩⟩,⟨⟨Z512,(R (R Z4183 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1474 29),(R Z5254 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2219,Z6726,Z2219,Z2219⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7463 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4754 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2332 45),(R Z6873 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3388,Z7559,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7697,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),(R Z5864 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6940 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3737,(R Z7807 u64 64),(R Z162 u20 20)⟩,⟨(R u88 Z1134 88),Z4980,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6300 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2587 49),Z7158,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4052 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,(R (R Z5127 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u103 Z2065 103),Z6548,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2832 103),(R (R Z7404 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z550,Z4352,Z550,Z550⟩,⟨(R u29 Z1501 29),(R Z5439 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2249,(R (R Z6787 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7483 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7731 u64 64),(R u65 Z34 65)⟩,⟨Z929,Z4849,Z929,Z929⟩,⟨Z1823,Z6024,Z1823,Z1823⟩,⟨(R Z2483 u80 80),Z6984,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u84 Z187 84),Z3787,Z7833,(R u84 Z187 84)⟩,⟨Z1193,Z5015,Z1193,Z1193⟩,⟨Z1961,(R (R Z6333 u16 16) u80 80),Z1961,Z1961⟩,⟨Z2626,Z7221,Z2626,Z2626⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4138 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1412,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1412,Z1412⟩,⟨(R u106 Z2170 106),Z6624,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2942,(R (R Z7434 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5526,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u106 Z2281 106),(R Z6838 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7515,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7751,(R u65 Z65 65)⟩,⟨(R u84 Z1023 84),(R (R Z4908 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1839,Z6104,Z1839,Z1839⟩,⟨(R u113 Z2513 113),(R Z7067 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3859,Z276,Z276⟩,⟨(R u29 Z1273 29),(R (R Z5063 u14 14) u78 78),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u103 Z2010 103),Z6376,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2736,(R (R Z7296 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨Z459,(R (R Z4165 u14 14) u78 78),Z459,Z459⟩,⟨(R u84 Z1444 84),(R Z5218 u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u106 Z2188 106),Z6680,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,(R (R Z7450 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z606,(R (R Z4733 u14 14) u78 78),Z606,Z606⟩,⟨(R (R Z1628 u24 24) u64 64),Z5603,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2318 109),Z6857,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3329,Z7537,Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,Z7776,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R Z4933 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z6224,Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3884,Z308,Z308⟩,⟨Z1327,(R (R Z5102 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2041,Z6508,Z2041,Z2041⟩,⟨Z2777,Z7318,Z2777,Z2777⟩⟩,⟨⟨Z522,Z4204,Z522,Z522⟩,⟨(R u93 Z1484 93),Z5266,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2224,(R (R Z6749 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u60 Z3056 60),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4758 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5711,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2358 109),(R Z6880 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3417,Z7580,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7710,(R u65 Z21 65)⟩,⟨Z901,Z4814,Z901,Z901⟩,⟨(R u103 Z1796 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z166 u20 20),Z3758,(R Z7817 u64 64),(R Z166 u20 20)⟩,⟨Z1148,Z4986,Z1148,Z1148⟩,⟨Z1937,(R (R Z6310 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z7182,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4099,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1382,(R (R Z5133 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2074,Z6572,Z2074,Z2074⟩,⟨Z2846,(R (R Z7408 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z557,Z4378,Z557,Z557⟩,⟨(R u29 Z1507 29),Z5449,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2259 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3195,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,Z7735,(R u1 Z38 1)⟩,⟨(R Z958 u20 20),Z4862,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1827,(R (R Z6044 u16 16) u80 80),Z1827,Z1827⟩,⟨(R Z2487 u80 80),Z6995,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R Z7841 u64 64),(R u65 Z221 65)⟩,⟨(R u88 Z1230 88),Z5027,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1967,(R (R Z6340 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u60 Z2645 60),Z7251,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4143 u14 14) u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u60 Z1417 60),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2175 106),Z6636,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u60 Z2959 60),(R (R Z7438 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z580,Z4556,Z580,Z580⟩,⟨(R u29 Z1567 29),(R Z5538 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2297 45),Z6842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7519,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7758 u64 64),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4912 u14 14) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1846,Z6136,Z1846,Z1846⟩,⟨(R u113 Z2517 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3868,Z286,Z286⟩,⟨(R u93 Z1287 93),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),Z6392,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2745,(R (R Z7301 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨Z488,(R (R Z4170 u14 14) u78 78),Z488,Z488⟩,⟨Z1451,Z5229,Z1451,Z1451⟩,⟨Z2198,Z6696,Z2198,Z2198⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7454 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z613 u80 80),Z4738,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5638,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2322 109),(R Z6862 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z7549,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R Z7781 u64 64),(R u65 Z116 65)⟩,⟨Z1102,Z4957,Z1102,Z1102⟩,⟨Z1864,Z6244,Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z7093,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3976,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1352,(R (R Z5106 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2045,Z6517,Z2045,Z2045⟩,⟨(R Z2782 u120 120),Z7362,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z531,Z4220,Z531,Z531⟩,⟨(R u93 Z1488 93),Z5283,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2231,Z6766,Z2231,Z2231⟩,⟨(R u60 Z3066 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1735,(R Z5743 u120 120),Z1735,Z1735⟩,⟨Z2382,(R (R Z6902 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3460,Z7597,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7715,(R u65 Z25 65)⟩,⟨(R Z907 u20 20),(R Z4822 u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1809 103),Z5996,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2466,Z6950,Z2466,Z2466⟩⟩,⟨⟨(R u84 Z177 84),Z3762,(R Z7822 u64 64),(R u84 Z177 84)⟩,⟨(R Z1169 u24 24),Z4996,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1947,(R (R Z6318 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u113 Z2604 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,(R (R Z4123 u14 14) u78 78),Z357,Z357⟩,⟨Z1396,(R (R Z5139 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6584,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7413 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z561,Z4426,Z561,Z561⟩,⟨(R u93 Z1530 93),Z5479,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2264 u42 42),Z6803,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3202,Z7492,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,Z7741,(R u1 Z42 1)⟩,⟨(R u84 Z967 84),Z4874,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1831,Z6060,Z1831,Z1831⟩,⟨(R u49 Z2505 49),Z7013,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7852 u64 64),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z5047 u120 120),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1972,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z7267,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4148 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,(R (R Z5181 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u106 Z2179 106),Z6656,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2978 106),(R (R Z7442 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z590 u16 16),Z4582,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5555 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2303 45),(R Z6847 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7524,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7768 u64 64),Z88⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4919 u14 14) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1850,Z6184,Z1850,Z1850⟩,⟨Z2522,(R (R Z7076 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z295 u78 78),Z3876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1307,(R (R Z5090 u14 14) u78 78),Z1307,Z1307⟩,⟨(R u103 Z2023 103),Z6416,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2749,(R (R Z7305 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1468 29),Z5242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2211,(R Z6712 u64 64),Z2211,Z2211⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7458 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z618,Z4746,Z618,Z618⟩,⟨(R u88 Z1650 88),Z5653,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2326 109),Z6867,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,Z7553,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z7795 u64 64),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),Z4968,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,Z6260,Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z7126,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3984,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1356,(R (R Z5113 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2049,Z6528,Z2049,Z2049⟩,⟨Z2787,(R Z7382 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z541,Z4248,Z541,Z541⟩,⟨(R u93 Z1492 93),Z5305,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2237,(R Z6778 u64 64),Z2237,Z2237⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z776,Z4772,Z776,Z776⟩,⟨Z1751,Z5774,Z1751,Z1751⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6927,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3465,Z7610,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z7689,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4799,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,(R Z5807 u120 120),Z1761,Z1761⟩,⟨(R u109 Z2412 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z139,Z3726,(R Z7802 u64 64),Z139⟩,⟨(R u88 Z1125 88),(R Z4975 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2578 49),Z7153,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4036 u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1362,(R (R Z5122 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u103 Z2060 103),Z6540,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u63 Z2805 63),(R (R Z7401 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z546,Z4334,Z546,Z546⟩,⟨(R u93 Z1497 93),Z5432,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,(R (R Z6784 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7480 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R Z7726 u64 64),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z4838,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1820,Z6012,Z1820,Z1820⟩,⟨Z2475,Z6963,Z2475,Z2475⟩⟩,⟨⟨(R u84 Z184 84),Z3771,Z7830,(R u84 Z184 84)⟩,⟨(R u88 Z1182 88),Z5007,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1954,(R (R Z6328 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u113 Z2615 113),Z7204,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4134 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1409,(R (R Z5148 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u106 Z2164 106),Z6608,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2921 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4474,Z567,Z567⟩,⟨(R u29 Z1554 29),Z5516,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,(R Z6817 u64 64),Z2275,Z2275⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7499,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R Z7747 u64 64),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4904 u14 14) u78 78),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1836,Z6080,Z1836,Z1836⟩,⟨(R u113 Z2510 113),(R Z7021 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨Z1254,(R (R Z5060 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u103 Z2007 103),Z6364,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2726 113),Z7280,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4154 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨(R u106 Z2185 106),(R Z6670 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2991 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z600,(R Z4694 u120 120),Z600,Z600⟩,⟨(R Z1604 u127 127),Z5587,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2315 109),Z6853,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,Z7533,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3654,Z7773,(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4928,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,Z6212,Z1855,Z1855⟩,⟨(R u49 Z2529 49),Z7082,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1321,(R (R Z5097 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u103 Z2028 103),Z6496,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2757,Z7313,Z2757,Z2757⟩⟩,⟨⟨Z513,(R (R Z4184 u14 14) u78 78),Z513,Z513⟩,⟨(R u29 Z1475 29),Z5262,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2220,(R (R Z6733 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z3051 u127 127),(R (R Z7464 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4755 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2337 45),Z6874,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3395,Z7562,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z7704 u64 64),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z5964,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2435,(R (R Z6941 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z163,Z3739,Z7808,Z163⟩,⟨(R u88 Z1136 88),Z4981,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6305 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2588 49),Z7161,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,⟨Z1374,(R (R Z5128 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2067,Z6552,Z2067,Z2067⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7405 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z551,(R Z4354 u120 120),Z551,Z551⟩,⟨(R u29 Z1502 29),Z5441,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2250 60),(R (R Z6788 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7484 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7732 u64 64),Z35⟩,⟨Z934,Z4850,Z934,Z934⟩,⟨Z1824,(R Z6026 u64 64),Z1824,Z1824⟩,⟨(R Z2484 u80 80),Z6987,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z189,Z3793,Z7834,Z189⟩,⟨Z1200,(R Z5017 u120 120),Z1200,Z1200⟩,⟨Z1962,(R (R Z6334 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2628,Z7242,Z2628,Z2628⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4139 u14 14) u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1413,(R (R Z5155 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u106 Z2171 106),(R Z6626 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2946,(R (R Z7435 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z574,Z4518,Z574,Z574⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u106 Z2283 106),Z6839,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7516,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7753 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z1024 84),(R (R Z4909 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1840,(R (R Z6110 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2514 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3860,Z277,Z277⟩,⟨Z1278,(R (R Z5064 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u103 Z2011 103),Z6378,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2737,(R (R Z7298 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R (R Z4166 u14 14) u78 78),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1445,Z5220,Z1445,Z1445⟩,⟨Z2189,(R Z6685 u64 64),Z2189,Z2189⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7451 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z607,Z4734,Z607,Z607⟩,⟨(R (R Z1629 u16 16) u64 64),Z5620,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),Z6858,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,Z7546,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,Z7777,(R u1 Z103 1)⟩,⟨Z1091,Z4935,Z1091,Z1091⟩,⟨Z1860,Z6228,Z1860,Z1860⟩,⟨(R u113 Z2549 113),Z7088,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3885,Z314,Z314⟩,⟨Z1330,(R (R Z5103 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2042,Z6512,Z2042,Z2042⟩,⟨Z2778,Z7323,Z2778,Z2778⟩⟩,⟨⟨Z525,Z4212,Z525,Z525⟩,⟨(R u93 Z1485 93),Z5271,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2225,Z6759,Z2225,Z2225⟩,⟨(R u60 Z3060 60),(R (R Z7468 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4759 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5719,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6882 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3422,(R Z7587 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R Z7711 u64 64),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),Z4815,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1797 103),Z5980,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z167 u20 20),Z3759,Z7818,(R Z167 u20 20)⟩,⟨Z1160,(R Z4987 u120 120),Z1160,Z1160⟩,⟨Z1940,(R (R Z6312 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2600,(R Z7187 u64 64),Z2600,Z2600⟩⟩,⟨⟨Z347,(R Z4106 u120 120),Z347,Z347⟩,⟨Z1383,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1383,Z1383⟩,⟨(R Z2082 u120 120),Z6574,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2852,(R (R Z7409 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z558,Z4386,Z558,Z558⟩,⟨(R u29 Z1509 29),Z5459,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2260,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2260,Z2260⟩,⟨Z3197,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7736,(R u1 Z39 1)⟩,⟨(R Z959 u20 20),(R Z4864 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1828,Z6046,Z1828,Z1828⟩,⟨(R u49 Z2490 49),Z7002,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7842 u64 64),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5042,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1968,(R (R Z6341 u16 16) u80 80),Z1968,Z1968⟩,⟨(R Z2651 u20 20),Z7259,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4145 u14 14) u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1419,(R (R Z5163 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u106 Z2176 106),Z6644,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z2961 60),(R (R Z7439 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z581,Z4567,Z581,Z581⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5540,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2298 45),Z6843,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7520,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z7762 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1030 84),(R (R Z4915 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,Z6148,Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,⟨(R u93 Z1292 93),(R (R Z5071 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z6396,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2746,(R (R Z7302 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4171 u14 14) u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u84 Z1453 84),Z5230,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2199,Z6704,Z2199,Z2199⟩,⟨(R u60 Z3009 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4740,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u88 Z1637 88),(R Z5643 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2323 109),Z6863,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,Z7550,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,Z7782,(R u65 Z117 65)⟩,⟨Z1112,Z4960,Z1112,Z1112⟩,⟨Z1865,Z6249,Z1865,Z1865⟩,⟨(R u113 Z2553 113),(R Z7094 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z3978 u14 14) u78 78),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1353,(R (R Z5109 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2046,Z6520,Z2046,Z2046⟩,⟨(R Z2783 u120 120),(R Z7369 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z533,Z4232,Z533,Z533⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2232,Z6770,Z2232,Z2232⟩,⟨(R u60 Z3067 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4766 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1736 u42 42),Z5745,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2383 45),Z6907,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R Z7604 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,Z7716,(R u65 Z26 65)⟩,⟨Z908,Z4824,Z908,Z908⟩,⟨(R u103 Z1810 103),Z6000,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2467,Z6952,Z2467,Z2467⟩⟩,⟨⟨Z178,Z3763,Z7823,Z178⟩,⟨(R Z1170 u24 24),Z4997,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1948,(R (R Z6320 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u113 Z2605 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,(R (R Z4124 u14 14) u78 78),Z360,Z360⟩,⟨Z1400,(R (R Z5142 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6588,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z562,Z4434,Z562,Z562⟩,⟨(R u93 Z1531 93),Z5494,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u106 Z2269 106),(R Z6805 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3205,Z7494,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z7742,(R u1 Z43 1)⟩,⟨(R u84 Z970 84),Z4889,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1832,Z6062,Z1832,Z1832⟩,⟨(R u113 Z2506 113),(R Z7015 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5049,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1974,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R Z7271 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4149 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1426 60),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2180 106),Z6658,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2979,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z593,Z4584,Z593,Z593⟩,⟨(R u93 Z1582 93),Z5557,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2305 45),Z6848,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,Z7769,(R u1 Z89 1)⟩,⟨(R u84 Z1035 84),Z4923,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1851,Z6192,Z1851,Z1851⟩,⟨(R u49 Z2523 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨Z1309,(R (R Z5091 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u103 Z2024 103),Z6424,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2750,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u106 Z501 106),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1469 29),(R Z5243 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2212,(R (R Z6716 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7459 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4747 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1655 u80 80),Z5657,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2328 109),(R Z6868 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,Z7554,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R Z7796 u64 64),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),Z4969,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1869,Z6272,Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R Z7127 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,⟨Z1357,(R (R Z5116 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2050,(R Z6532 u64 64),Z2050,Z2050⟩,⟨Z2791,(R Z7387 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z542,Z4314,Z542,Z542⟩,⟨(R u93 Z1493 93),(R Z5308 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,(R (R Z6779 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z830,Z4773,Z830,Z830⟩,⟨(R u106 Z1752 106),(R Z5775 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u45 Z2395 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3467,(R Z7611 u64 64),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7692,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4801,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5809,Z1765,Z1765⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6938 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z141,Z3733,Z7803,Z141⟩,⟨Z1131,Z4977,Z1131,Z1131⟩,⟨(R u109 Z1905 109),(R (R Z6296 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z7156,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z340,(R (R Z4050 u14 14) u78 78),Z340,Z340⟩,⟨Z1368,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1368,Z1368⟩,⟨(R u103 Z2061 103),Z6542,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2810 u39 39),(R (R Z7402 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z547,Z4346,Z547,Z547⟩,⟨(R u93 Z1498 93),Z5434,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2247,(R (R Z6785 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7481 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,(R Z7729 u64 64),(R u65 Z31 65)⟩,⟨Z926,Z4839,Z926,Z926⟩,⟨Z1821,Z6016,Z1821,Z1821⟩,⟨Z2478,Z6964,Z2478,Z2478⟩⟩,⟨⟨Z185,Z3773,(R Z7831 u64 64),Z185⟩,⟨(R u88 Z1183 88),(R Z5008 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1956,(R (R Z6330 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z7206,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,(R (R Z4135 u14 14) u78 78),Z380,Z380⟩,⟨Z1410,(R (R Z5151 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u106 Z2165 106),Z6612,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2933 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4478,Z568,Z568⟩,⟨(R u29 Z1555 29),(R Z5517 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2277,Z6831,Z2277,Z2277⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7512,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,Z7748,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4906 u14 14) u78 78),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨(R u113 Z2511 113),(R Z7033 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3854,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u29 Z1255 29),(R (R Z5061 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2008 103),Z6366,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2731,(R Z7282 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4155 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),Z5213,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u106 Z2186 106),(R Z6672 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z2992 106),(R (R Z7448 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z601,Z4702,Z601,Z601⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R u109 Z2316 109),(R Z6855 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,Z7535,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,Z7774,(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4931,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z6216,Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z7084,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z302,Z3882,Z302,Z302⟩,⟨Z1322,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z6500,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2768,Z7314,Z2768,Z2768⟩⟩,⟨⟨Z518,Z4194,Z518,Z518⟩,⟨(R u29 Z1477 29),Z5263,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2222,Z6743,Z2222,Z2222⟩,⟨(R u60 Z3054 60),(R (R Z7465 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z724,(R (R Z4756 u14 14) u78 78),Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5694 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6875,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3399,Z7564,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7705,(R u65 Z19 65)⟩,⟨Z883,(R Z4809 u120 120),Z883,Z883⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨Z2446,(R (R Z6942 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R Z164 u20 20),Z3741,Z7809,(R Z164 u20 20)⟩,⟨(R u88 Z1137 88),Z4982,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1924,(R (R Z6306 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u49 Z2589 49),(R Z7169 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4074,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1375,(R (R Z5129 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2069,Z6560,Z2069,Z2069⟩,⟨Z2841,(R (R Z7406 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z555,Z4362,Z555,Z555⟩,⟨(R u29 Z1504 29),Z5443,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2251,(R (R Z6789 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,Z7733,(R u1 Z36 1)⟩,⟨Z936,Z4854,Z936,Z936⟩,⟨Z1825,Z6036,Z1825,Z1825⟩,⟨(R Z2485 u80 80),Z6992,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R Z7836 u64 64),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5023,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1963,(R (R Z6336 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u60 Z2633 60),Z7246,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4140 u14 14) u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1414,(R (R Z5159 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u106 Z2172 106),Z6630,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z2950 60),(R (R Z7436 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z575,(R Z4538 u120 120),Z575,Z575⟩,⟨(R u29 Z1565 29),Z5533,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2286,Z6840,Z2286,Z2286⟩,⟨Z3306,Z7517,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7754,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4910 u14 14) u78 78),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1843,(R (R Z6112 u16 16) u80 80),Z1843,Z1843⟩,⟨(R u113 Z2515 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3861,Z283,Z283⟩,⟨(R u93 Z1281 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2012 103),Z6380,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2738,(R (R Z7299 u16 16) u80 80),Z2738,Z2738⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4167 u14 14) u78 78),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1447 84),Z5223,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2193,(R Z6688 u64 64),Z2193,Z2193⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z611,Z4736,Z611,Z611⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5621 u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2320 109),Z6860,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7547,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,Z7779,(R u1 Z104 1)⟩,⟨Z1095,Z4952,Z1095,Z1095⟩,⟨Z1861,(R (R Z6233 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2550 113),Z7089,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3886,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1343,(R (R Z5104 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2043,Z6513,Z2043,Z2043⟩,⟨Z2780,Z7345,Z2780,Z2780⟩⟩,⟨⟨Z528,Z4216,Z528,Z528⟩,⟨(R u93 Z1486 93),Z5280,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2229,(R Z6763 u64 64),Z2229,Z2229⟩,⟨(R u60 Z3061 60),(R (R Z7469 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z767,(R (R Z4762 u14 14) u78 78),Z767,Z767⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6883 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3427,Z7589,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,Z7712,(R u65 Z23 65)⟩,⟨(R Z905 u20 20),Z4817,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z1798 103),Z5988,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6946,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z175 84),Z3760,Z7820,(R u84 Z175 84)⟩,⟨Z1161,Z4991,Z1161,Z1161⟩,⟨Z1943,(R (R Z6314 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z4114,Z353,Z353⟩,⟨Z1389,(R (R Z5136 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z559,(R Z4406 u120 120),Z559,Z559⟩,⟨(R u93 Z1527 93),Z5464,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2261 60),Z6799,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3199,Z7490,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7738,(R u1 Z40 1)⟩,⟨(R Z960 u20 20),Z4871,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1829,Z6052,Z1829,Z1829⟩,⟨(R u49 Z2491 49),Z7003,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3820,(R Z7845 u64 64),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R Z5043 u120 120),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1969,(R (R Z6342 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u84 Z2670 84),(R Z7264 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4146 u14 14) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z5178 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2177 106),Z6648,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2964,(R (R Z7440 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z585,(R Z4574 u120 120),Z585,Z585⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5553,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2299 45),Z6845,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7521 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R Z7765 u64 64),(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4916 u14 14) u78 78),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1848,(R (R Z6176 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2519 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R u93 Z1293 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),Z6408,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2747,(R (R Z7303 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4172 u14 14) u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u84 Z1456 84),(R Z5231 u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2209,(R Z6708 u64 64),Z2209,Z2209⟩,⟨(R u63 Z3018 63),(R (R Z7456 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4741,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u88 Z1641 88),Z5645,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u109 Z2324 109),Z6864,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3353,(R Z7551 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3679,(R Z7786 u64 64),(R u65 Z118 65)⟩,⟨Z1113,Z4961,Z1113,Z1113⟩,⟨Z1866,Z6252,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7121,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,(R (R Z3979 u14 14) u78 78),Z328,Z328⟩,⟨Z1354,(R (R Z5110 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2047,Z6524,Z2047,Z2047⟩,⟨(R Z2784 u120 120),Z7372,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z536,(R Z4238 u120 120),Z536,Z536⟩,⟨(R u93 Z1490 93),(R Z5299 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,Z6771,Z2235,Z2235⟩,⟨(R u60 Z3068 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4769,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1737 u42 42),(R Z5748 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6911,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3463,Z7607,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,Z7720,(R u65 Z27 65)⟩,⟨(R u84 Z920 84),Z4829,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1815,Z6002,Z1815,Z1815⟩,⟨Z2469,Z6953,Z2469,Z2469⟩⟩,⟨⟨(R u84 Z181 84),Z3764,Z7824,(R u84 Z181 84)⟩,⟨(R Z1172 u24 24),(R Z4998 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1950,(R (R Z6322 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u113 Z2612 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z366,(R (R Z4129 u14 14) u78 78),Z366,Z366⟩,⟨Z1406,(R (R Z5143 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6592,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u49 Z2895 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z563,Z4450,Z563,Z563⟩,⟨(R u93 Z1533 93),(R Z5495 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u106 Z2270 106),Z6809,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3207,Z7495,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z7743,(R u1 Z44 1)⟩,⟨Z979,(R Z4894 u120 120),Z979,Z979⟩,⟨Z1833,Z6068,Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z7016,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R u88 Z1241 88),(R Z5052 u120 120),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1975,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7272,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4150 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1429 60),(R (R Z5185 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2182 106),Z6660,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2982 106),(R (R Z7444 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z594,(R Z4606 u120 120),Z594,Z594⟩,⟨(R u93 Z1590 93),Z5572,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6849,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3318,Z7529,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,Z7770,(R u1 Z90 1)⟩,⟨(R u84 Z1039 84),Z4924,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1852,Z6200,Z1852,Z1852⟩,⟨(R u49 Z2524 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3878,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,(R (R Z5092 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u103 Z2025 103),Z6428,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2751,Z7307,Z2751,Z2751⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1470 29),Z5247,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2215,Z6723,Z2215,Z2215⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4751 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2329,Z6869,Z2329,Z2329⟩,⟨Z3380,Z7555,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7797,(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z4970,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1870,Z6284,Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z7147,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4012,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1358,(R (R Z5117 u14 14) u78 78),Z1358,Z1358⟩,⟨(R Z2053 u39 39),Z6533,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2794,(R Z7397 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z543,Z4318,Z543,Z543⟩,⟨(R u93 Z1494 93),Z5420,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,(R (R Z6780 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4778,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1753 106),Z5802,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6933 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3488,Z7613,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z7696 u64 64),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u39 39),(R Z5853 u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 Z2421 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z159,Z3735,Z7806,Z159⟩,⟨(R u88 Z1133 88),Z4979,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1906 109),(R (R Z6298 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),(R Z7157 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4051 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,(R (R Z5125 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u103 Z2063 103),Z6544,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2829 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z548,Z4350,Z548,Z548⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2248 60),(R (R Z6786 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3158,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,Z7730,(R u65 Z32 65)⟩,⟨Z927,Z4844,Z927,Z927⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨Z2482,Z6982,Z2482,Z2482⟩⟩,⟨⟨(R u84 Z186 84),Z3774,(R Z7832 u64 64),(R u84 Z186 84)⟩,⟨(R u88 Z1184 88),Z5010,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1957,(R (R Z6332 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z7209,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4136 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1411,(R (R Z5152 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u106 Z2166 106),Z6620,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2934 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z569,Z4514,Z569,Z569⟩,⟨(R u29 Z1556 29),Z5521,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u106 Z2279 106),Z6832,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,Z7749,(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4907 u14 14) u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1838,Z6096,Z1838,Z1838⟩,⟨(R u113 Z2512 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3858,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u29 Z1260 29),(R (R Z5062 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2009 103),Z6368,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2734,(R (R Z7293 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z455,(R (R Z4156 u14 14) u78 78),Z455,Z455⟩,⟨Z1442,Z5216,Z1442,Z1442⟩,⟨(R u106 Z2187 106),Z6676,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2994 u124 124),(R (R Z7449 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z605,(R Z4714 u120 120),Z605,Z605⟩,⟨(R (R Z1627 u16 16) u24 24),Z5599,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2317 109),Z6856,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z7536,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3660,(R Z7775 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z4932,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,Z6220,Z1857,Z1857⟩,⟨(R u49 Z2531 49),Z7085,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z305,Z3883,Z305,Z305⟩,⟨Z1323,(R (R Z5100 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2030,Z6504,Z2030,Z2030⟩,⟨Z2769,Z7316,Z2769,Z2769⟩⟩,⟨⟨Z519,Z4198,Z519,Z519⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5264 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2223,(R Z6747 u64 64),Z2223,Z2223⟩,⟨(R u60 Z3055 60),(R (R Z7466 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4757 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2357 109),(R Z6877 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3413,(R Z7566 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7707,(R u65 Z20 65)⟩,⟨Z900,Z4811,Z900,Z900⟩,⟨(R Z1791 u39 39),(R (R Z5970 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2456 u64 64),(R (R Z6943 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z165 u20 20),Z3756,(R Z7811 u64 64),(R Z165 u20 20)⟩,⟨Z1146,Z4985,Z1146,Z1146⟩,⟨Z1936,(R (R Z6308 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4078,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,(R (R Z5132 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2071,Z6564,Z2071,Z2071⟩,⟨Z2843,(R (R Z7407 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z556,Z4374,Z556,Z556⟩,⟨(R u29 Z1505 29),Z5448,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2252 60),(R (R Z6790 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7486 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7734,(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z4859,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1826,(R (R Z6042 u16 16) u80 80),Z1826,Z1826⟩,⟨(R Z2486 u80 80),Z6994,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,Z7840,(R u1 Z200 1)⟩,⟨(R u88 Z1229 88),(R Z5025 u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1966,(R (R Z6338 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u60 Z2639 60),Z7248,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z392,(R (R Z4142 u14 14) u78 78),Z392,Z392⟩,⟨Z1416,(R (R Z5160 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u106 Z2173 106),Z6632,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2953,(R (R Z7437 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z579,Z4554,Z579,Z579⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5537,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2293 u124 124),Z6841,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7518,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z7757,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4911 u14 14) u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1845,Z6116,Z1845,Z1845⟩,⟨(R u113 Z2516 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨(R u93 Z1286 93),(R (R Z5068 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2013 103),Z6388,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2742,(R (R Z7300 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R (R Z4168 u14 14) u78 78),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨(R u84 Z1450 84),Z5224,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2197,Z6692,Z2197,Z2197⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7453 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4737,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5623,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2321 109),Z6861,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,Z7548,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7780,(R u65 Z115 65)⟩,⟨Z1101,Z4955,Z1101,Z1101⟩,⟨Z1862,(R (R Z6236 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z7092,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3959 u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1349,(R (R Z5105 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2044,Z6516,Z2044,Z2044⟩,⟨(R Z2781 u120 120),Z7354,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z530,Z4218,Z530,Z530⟩,⟨(R u93 Z1487 93),(R Z5281 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2230,(R (R Z6764 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u60 Z3062 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z768,(R (R Z4763 u14 14) u78 78),Z768,Z768⟩,⟨(R Z1733 u42 42),Z5738,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u109 Z2363 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3434,(R Z7596 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z7713,(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4821,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1808 103),Z5992,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6948,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3761,Z7821,Z176⟩,⟨Z1167,Z4993,Z1167,Z1167⟩,⟨Z1945,(R (R Z6316 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u113 Z2603 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,(R (R Z4122 u14 14) u78 78),Z354,Z354⟩,⟨Z1392,(R (R Z5138 u14 14) u78 78),Z1392,Z1392⟩,⟨(R Z2107 u42 42),Z6580,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7412 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z560,Z4422,Z560,Z560⟩,⟨(R u93 Z1528 93),Z5476,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2262 60),Z6801,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3200,Z7491,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R Z7740 u64 64),(R u1 Z41 1)⟩,⟨Z962,(R Z4872 u120 120),Z962,Z962⟩,⟨Z1830,Z6057,Z1830,Z1830⟩,⟨(R u49 Z2497 49),Z7011,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R Z7851 u64 64),(R u65 Z232 65)⟩,⟨(R u88 Z1235 88),Z5045,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1971,(R (R Z6344 u16 16) u80 80),Z1971,Z1971⟩,⟨(R (R Z2675 u120 120) u124 124),Z7266,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z406,(R (R Z4147 u14 14) u78 78),Z406,Z406⟩,⟨(R u60 Z1423 60),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2178 106),(R Z6650 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2971 u42 42),(R (R Z7441 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4576 u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1580 93),Z5554,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2301 45),Z6846,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7522,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R Z7767 u64 64),Z87⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R (R Z4917 u14 14) u78 78) u120 120),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1849,Z6180,Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3875,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1304,(R (R Z5089 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u103 Z2022 103),Z6412,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2748,(R (R Z7304 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z499,(R (R (R Z4173 u14 14) u78 78) u120 120),Z499,Z499⟩,⟨(R Z1462 u124 124),Z5233,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2210,(R Z6710 u64 64),Z2210,Z2210⟩,⟨Z3041,(R (R Z7457 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z617 u80 80),Z4742,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u88 Z1647 88),(R Z5648 u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2325 109),Z6866,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z7552,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R Z7790 u64 64),(R u65 Z125 65)⟩,⟨Z1114,Z4964,Z1114,Z1114⟩,⟨Z1867,Z6256,Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z7122,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,(R (R Z3980 u14 14) u78 78),Z329,Z329⟩,⟨Z1355,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1355,Z1355⟩,⟨Z2048,Z6526,Z2048,Z2048⟩,⟨(R Z2786 u120 120),(R Z7376 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z539,(R Z4240 u120 120),Z539,Z539⟩,⟨(R u93 Z1491 93),Z5301,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2236,Z6772,Z2236,Z2236⟩,⟨(R u60 Z3072 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4770,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u106 Z1749 106),(R Z5757 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2386 45),Z6912,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,Z7609,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3538,Z7721,(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4833,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1818,Z6004,Z1818,Z1818⟩,⟨Z2472,Z6955,Z2472,Z2472⟩⟩,⟨⟨Z182,Z3767,(R Z7826 u64 64),Z182⟩,⟨(R u88 Z1177 88),Z5003,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,(R (R Z6324 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u113 Z2613 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4130 u14 14) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1407,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z6596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z564,(R Z4454 u120 120),Z564,Z564⟩,⟨(R u93 Z1535 93),(R Z5499 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u106 Z2272 106),Z6810,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3208,Z7497,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7745,(R u1 Z45 1)⟩,⟨Z988,Z4896,Z988,Z988⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨(R u113 Z2508 113),Z7017,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z259,Z3829,Z259,Z259⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5058 u14 14) u78 78),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1976,Z6352,Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R Z7277 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4151 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1432 60),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2183 106),Z6664,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2989 106),(R (R Z7445 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z595,(R Z4608 u120 120),Z595,Z595⟩,⟨(R u93 Z1591 93),Z5579,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2313 109),Z6850,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R Z7530 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z7771,(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z4926,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z6204,Z1853,Z1853⟩,⟨(R u49 Z2525 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3879,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(R (R Z5093 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u103 Z2026 103),Z6440,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2752,Z7309,Z2752,Z2752⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4182 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1471 29),Z5252,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2217,Z6724,Z2217,Z2217⟩,⟨(R Z3049 u124 124),(R (R Z7462 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4753 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5659 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2331 45),Z6872,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,(R Z7556 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7798,(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),Z4973,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨Z2575,(R Z7151 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,⟨Z1359,(R (R Z5118 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u103 Z2057 103),Z6536,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u63 Z2796 63),(R (R Z7398 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨(R u93 Z1495 93),Z5426,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2240,(R (R Z6782 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1756 106),(R Z5803 u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 Z2409 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R Z7617 u64 64),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30795 ok30795)
