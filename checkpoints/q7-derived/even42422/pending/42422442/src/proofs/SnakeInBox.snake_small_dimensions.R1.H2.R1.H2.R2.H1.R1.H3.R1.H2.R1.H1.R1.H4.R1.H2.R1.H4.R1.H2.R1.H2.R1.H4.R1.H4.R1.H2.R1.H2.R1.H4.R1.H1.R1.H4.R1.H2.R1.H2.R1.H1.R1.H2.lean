import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s41584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884494345342271550) (lf 107761266884616) (lf 57349)) (node (lf 8412526040113556504708) (lf 774706001822973982) (lf 134154915053656) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 8264916049926136627228) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 1130485978969063432) (lf 8523603999) (lf 8523603999))) (node (node (lf 7305658333200028598407) (lf 3424553) (lf 7969732108252646506510) (lf 7305658333200028598407)) (node (lf 8707655931444491223180) (lf 1144008874291871788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035209) (lf 8855220868584682405918) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3490139) (lf 91269531746326) (lf 96217938911367)) (node (lf 134702322458773) (lf 1008918473160097827) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192781) (lf 1008923970718318632) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 138004548419692) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5973155863) (lf 107212852920336) (lf 101166210285606) (lf 5973155863)) (node (lf 1564843) (lf 1080958476085461008) (lf 1564843) (lf 1564843)) (node (lf 118211661586583) (lf 8855446057362144362542) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 15570526312) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597575) (lf 3416479) (lf 5460875833932270125068) (lf 1597575)) (node (lf 1035927981061849222) (lf 1008893184392585246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 8855247889082935050268) (lf 13490512007) (lf 13490512007)) (node (lf 1585320401323098192) (lf 1130534357481406472) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 3359031) (lf 8560117990604973473806) (lf 1006739467)) (node (lf 105015240155303) (lf 1144009971319988270) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 7896107270340352737310) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1130531059885998102) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 3178857) (lf 134150485868566) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 1144031961552699427) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353741) (lf 8264952087519248678956) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1130534360702631992) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 112155286855696) (lf 972891880533196880) (lf 1269899)) (node (lf 499741) (lf 1144013269854748688) (lf 499741) (lf 499741)) (node (lf 14564384969) (lf 8265105214304626065460) (lf 14564384969) (lf 14564384969)) (node (lf 69826975162423) (lf 8707493781512778776584) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 8781388846397831544844) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 107214597963816) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 9371864809538799108124) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 1130522263121756172) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 3260741) (lf 6789140490831622602772) (lf 42334217805837)) (node (lf 131953275027628) (lf 1144013269854748707) (lf 131953275027628) (lf 131953275027628)) (node (lf 114912724033677) (lf 963864884028997672) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 1071946881670430756) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12147925139) (lf 3457393) (lf 7305739405685070168100) (lf 12147925139)) (node (lf 135801968418967) (lf 819740897712504848) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832836757) (lf 9371864818334892130348) (lf 14832836757) (lf 14832836757)) (node (lf 62129856946257) (lf 16845930564) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546511) (lf 878288799225069596) (lf 134152767569976) (lf 10671546511)) (node (lf 1564831) (lf 1008923970718318608) (lf 1564831) (lf 1564831)) (node (lf 1810643) (lf 8855401025763917086774) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 6789077433839769534472) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 114358605185036) (lf 1543626759)) (node (lf 11068532857727317475340) (lf 878297596391964716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 1144001175226744862) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 698140415546802196) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3375437) (lf 118757188632596) (lf 1171471)) (node (lf 29140480991253) (lf 1080963973643788342) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730767) (lf 1144013269854748712) (lf 16040730767) (lf 16040730767)) (node (lf 7315742765) (lf 1130533259983028262) (lf 7315742765) (lf 7315742765))) (node (node (lf 118208171532435) (lf 3391869) (lf 8560262117887677497380) (lf 118208171532435)) (node (lf 12416639157) (lf 1080950779503951888) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254343) (lf 7896026214343152943150) (lf 65426915254343) (lf 65426915254343)) (node (lf 132506789224625) (lf 1130538760359821392) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29140078370853) (lf 918841536836894748) (lf 8560262136579375169606) (lf 29140078370853)) (node (lf 581699) (lf 774704900767809564) (lf 581699) (lf 581699)) (node (lf 6510321693) (lf 8855401037858544992332) (lf 6510321693) (lf 6510321693)) (node (lf 135255501242552) (lf 6789149491433807593480) (lf 135255501242552) (lf 135255501242552))))) (node (node (node (node (lf 286727) (lf 1148555359906676926) (lf 108860778528776) (lf 286727)) (node (lf 56628003282983) (lf 810737553727979550) (lf 134156257230956) (lf 56628003282983)) (node (lf 15369609413) (lf 6715398554930970476572) (lf 15369609413) (lf 15369609413)) (node (lf 1827031) (lf 138000521560072) (lf 1827031) (lf 1827031))) (node (node (lf 2751602697) (lf 3440941) (lf 9076536752677232869390) (lf 2751602697)) (node (lf 1433647) (lf 878300895061114926) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 7527082316872943042590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1130494776001740822) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3408225) (lf 11812388886) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 1080976068271767587) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750363153) (lf 1144037459110920232) (lf 53331750363153) (lf 53331750363153)) (node (lf 1067481769849749676) (lf 1441819) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5973155849) (lf 10939072528) (lf 8707908129171172032550) (lf 5973155849)) (node (lf 1466523) (lf 900815587817930768) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571270) (lf 7896026217641687826484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 1130537662727225452) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 3383707) (lf 6051198665889813790732) (lf 1335443)) (node (lf 57727112241189) (lf 1080950779504255006) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 7896026204447548293148) (lf 15503777927) (lf 15503777927)) (node (lf 15101305041) (lf 16845438984) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3506487) (lf 8707800029585975410702) (lf 11476787339)) (node (lf 131403384938639) (lf 900818886352986164) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 7896125284738862252062) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 1107970730551590934) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3342697) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1080987063388209219) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7718232147) (lf 7527091331768779194412) (lf 7718232147) (lf 7718232147)) (node (lf 140203907735727) (lf 16845832248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10478164998020038606868) (lf 117653516083216) (lf 15839133804) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 1008906378532012048) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 9371954894725486215220) (lf 14564384969) (lf 14564384969)) (node (lf 17114783987) (lf 792711608869699592) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 792724803277864972) (lf 11074084997)) (node (lf 7181033515) (lf 112161125400616) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745221) (lf 8855446047466539712540) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 1130538755796418572) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 3211591) (lf 90169885884436) (lf 112710479093899)) (node (lf 7717953587) (lf 900819985864613942) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 819750793317302312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145161) (lf 96768164585510) (lf 16175145161) (lf 16175145161))) (node (node (lf 12147925125) (lf 3195253) (lf 101166076067876) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 1008892084880637968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482309) (lf 8855446056262632734764) (lf 16443482309) (lf 16443482309)) (node (lf 1657386792662171728) (lf 1130522267014070342) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1843359) (lf 783715955829489692) (lf 8560226106682844512324) (lf 1843359)) (node (lf 17114325175) (lf 1144037459110920208) (lf 17114325175) (lf 17114325175)) (node (lf 1827027) (lf 9372026953419035902006) (lf 1827027) (lf 1827027)) (node (lf 16577896633) (lf 7969669054559328321544) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 6051198666989325418510) (lf 4764917767)) (node (lf 97318390292645) (lf 918828892922937388) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 7379472335485979164702) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1130494775867523092) (lf 6778560549) (lf 6778560549))) (node (node (lf 25839664226311) (lf 3178833) (lf 792723704437309462) (lf 25839664226311)) (node (lf 64325255864341) (lf 918844288233209928) (lf 64325255864341) (lf 64325255864341)) (node (lf 14966907023) (lf 1008906378532012072) (lf 14966907023) (lf 14966907023)) (node (lf 7584194605) (lf 11141341222) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782210711) (lf 3506557) (lf 118758262374436) (lf 118209782210711)) (node (lf 499755) (lf 112155286634512) (lf 499755) (lf 499755)) (node (lf 65426780905495) (lf 7527172397661583638574) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919390896) (lf 1130531064315183192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29140078338053) (lf 1008892084880957468) (lf 8560262142076933308496) (lf 29140078338053)) (node (lf 1630403) (lf 900805692213231644) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 9372026965513663807564) (lf 1843421) (lf 1843421)) (node (lf 2056427) (lf 828759097586679816) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 114358336749576) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 900806791725080606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8264925057125391384604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 1130512367248523272) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605864921497911300) (lf 3408175) (lf 91268994875406) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 963877534318641198) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 9371756724247253647390) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 1130504671606538262) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3514795) (lf 107762206408726) (lf 44531361882121)) (node (lf 65424767508531) (lf 1144026463994478627) (lf 65424767508531) (lf 65424767508531)) (node (lf 12396716465226405969936) (lf 7527055302971760164908) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 69826572574767) (lf 1130512370469748792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933637640) (lf 95668450738192) (lf 882806693846089784) (lf 1261056277933637640)) (node (lf 2056347) (lf 1080959575597105168) (lf 2056347) (lf 2056347)) (node (lf 9076798002144061472918) (lf 7527172400960118521908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 16846274670) (lf 2007269) (lf 2007269)))) (node (node (node (lf 872488965) (lf 3178765) (lf 82472767504396) (lf 872488965)) (node (lf 31338833158153) (lf 1144021518340046878) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 7527172387765978988572) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 138000521592844) (lf 876645) (lf 876645))) (node (node (lf 24740152582155) (lf 3473723) (lf 129751902421006) (lf 24740152582155)) (node (lf 8781442908838841073806) (lf 963869287243235380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947140) (lf 8265105202209998159902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 16845553686) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 91270471270436) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 1144037459110920259) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 9371765739143089799212) (lf 1728659) (lf 1728659)) (node (lf 16040943791) (lf 972885277557686299) (lf 16040943791) (lf 16040943791))) (node (node (lf 14832345237) (lf 123158389325840) (lf 107764488110136) (lf 14832345237)) (node (lf 4228309039) (lf 963880277192015888) (lf 4228309039) (lf 4228309039)) (node (lf 15101272265) (lf 8265042165009354391606) (lf 15101272265) (lf 15101272265)) (node (lf 17114783959) (lf 6051198663690790535176) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 936845488912203788) (lf 13221601413)) (node (lf 11745452171) (lf 123156241842216) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 783713199668396062) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990851) (lf 96767426281486) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3342663) (lf 936845489449074708) (lf 112711552835717)) (node (lf 12148170899) (lf 918841538581725238) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 1008901980485435432) (lf 14027415751) (lf 14027415751)) (node (lf 15906726091) (lf 1130504672680280102) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175955) (lf 3211639) (lf 8781532974780047196196) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 774706000279355408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679371776148) (lf 7379508373079091216430) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507192107217) (lf 13288824902) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 319523) (lf 810733699330375708) (lf 118760409858116) (lf 319523)) (node (lf 1564857) (lf 6641539521041959993372) (lf 1564857) (lf 1564857)) (node (lf 1728715) (lf 9371864833728054919240) (lf 1728715) (lf 1728715)) (node (lf 16443580633) (lf 6125057697579801018376) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 6051207674188580175886) (lf 11208302727)) (node (lf 97318390243469) (lf 963877534184423468) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013061) (lf 8855211861385427648542) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 1130511268542185492) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961376916589078724614) (lf 3408215) (lf 7969732112650693017622) (lf 9961376916589078724614)) (node (lf 93091568025198314593337364) (lf 1008916280780783688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071971074081079438) (lf 963880277192015912) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 110016382146554406048989228) (lf 138001864065092) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851410) (lf 3408255) (lf 129753378816036) (lf 963870386419851410)) (node (lf 417835) (lf 139646432772112) (lf 417835) (lf 417835)) (node (lf 103367511432038939215052822) (lf 9371846805035894243374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 1130537661385048152) (lf 7986913395) (lf 7986913395))) (node (node (lf 88255274414894044026257412) (lf 1080949679992627228) (lf 127557308317776) (lf 88255274414894044026257412)) (node (lf 55530505183301) (lf 1080949679992406044) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810589) (lf 9372026976508780085344) (lf 1810589) (lf 1810589)) (node (lf 208914457788476) (lf 11812274184) (lf 208914457788476) (lf 208914457788476))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 8707908112678497615880) (lf 1597573)) (node (lf 127005875298439) (lf 918841536971112478) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736542807803314182) (lf 7379508363183486566428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 1044920334828765192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 109960357789828) (lf 3277107) (lf 972874286065451022) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 1080959575597105187) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 8264961087021922041886) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1130517865746268182) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250851336) (lf 3228003) (lf 118757322850326) (lf 1225023080250851336)) (node (lf 65424767508503) (lf 1008923977362178134) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 9371729710346070769708) (lf 15101206729) (lf 15101206729)) (node (lf 13503521126143666995246) (lf 1044936279022436408) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 221203) (lf 100066497314832) (lf 1062950678941237304) (lf 221203)) (node (lf 4094074909) (lf 918833285130780688) (lf 4094074909) (lf 4094074909)) (node (lf 6510288983) (lf 7896125296833490157620) (lf 6510288983) (lf 6510288983)) (node (lf 69826975260759) (lf 5239505895649074839560) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 7231862344203410636812) (lf 1409392645)) (node (lf 10920724715757726105608) (lf 107214061027368) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874311) (lf 9371846795140289593372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 891797947766325260) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3547567) (lf 6789077440436839301140) (lf 24740957921293)) (node (lf 11879702701) (lf 1008905279020490804) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 9371954882630858309662) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282128667113555558440) (lf 882795697320525860) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1946329093) (lf 3285391) (lf 972874287541846052) (lf 1946329093)) (node (lf 135802102669479) (lf 85764591550480) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352197) (lf 9371846803936382615596) (lf 14564352197) (lf 14564352197)) (node (lf 17114718383) (lf 1130534361507938372) (lf 17114718383) (lf 17114718383))) (node (node (lf 10551816850382935736334) (lf 139646432993296) (lf 8707908139066776682552) (lf 10551816850382935736334)) (node (lf 8523341871) (lf 963882476215304208) (lf 8523341871) (lf 8523341871)) (node (lf 778315) (lf 8265060179407863906358) (lf 778315) (lf 778315)) (node (lf 16577650871) (lf 7969660047360073564168) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 3473693) (lf 101164465455116) (lf 1105927)) (node (lf 24741897609229) (lf 139646432772131) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527523827993837576) (lf 918821190502776862) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 1130533258372415502) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3162443) (lf 7674674278363839266836) (lf 918828891447050372)) (node (lf 16308920467) (lf 1008906378532118582) (lf 16308920467) (lf 16308920467)) (node (lf 16040730823) (lf 918833285130780712) (lf 16040730823) (lf 16040730823)) (node (lf 9224444023324234301610) (lf 972868789379727398) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691175943) (lf 3449251) (lf 8560181053094384680996) (lf 3691175943)) (node (lf 3825655861) (lf 900806791724777488) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854576788) (lf 8855247898978539700270) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507191877809) (lf 1130531063778312272) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1368227) (lf 900805692213452828) (lf 7969930297422576746566) (lf 1368227)) (node (lf 1548465) (lf 7895918118056491204636) (lf 1548465) (lf 1548465)) (node (lf 1663131) (lf 8855446071655795523656) (lf 1663131) (lf 1663131)) (node (lf 135256306680024) (lf 8560027915313891016712) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 792723703900438542) (lf 13355835527)) (node (lf 130304812884133) (lf 1008913530458210348) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502109321) (lf 7379481342685233922078) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 1130522263658627092) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879698046982) (lf 3539287) (lf 90170020102166) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 1144024264971190339) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 963882476215304232) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 118759068229720) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825393685) (lf 3539327) (lf 11812519974) (lf 3825393685)) (node (lf 1548459) (lf 900814488306286608) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 9371864819434403758126) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 810742502000967812) (lf 89620801191966) (lf 8707908156658962727000) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 6715389547731715719196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523620447) (lf 1130481580922486792) (lf 8523620447) (lf 8523620447)) (node (lf 1720444884563640414) (lf 8707691939896383438856) (lf 1720444884563640414) (lf 1720444884563640414)))))) (node (node (node (node (node (lf 90117) (lf 1148555360443678942) (lf 7674737322161552801800) (lf 90117)) (node (lf 1368103) (lf 878296495940796446) (lf 8781713156148537688168) (lf 1368103)) (node (lf 112713432342661) (lf 8855211860285916020764) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321431) (lf 738675560167014408) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122313) (lf 3457321) (lf 8560027918612425900046) (lf 1122313)) (node (lf 8707709976289488486540) (lf 1144021519279570988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906121) (lf 9371729702649489375262) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 16845537300) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3539291) (lf 828759098526203926) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 1008918477656555596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750395921) (lf 1080981565829988392) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218402152620) (lf 138004682637422) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3825377289) (lf 89620801110032) (lf 8707800042780114944038) (lf 3825377289)) (node (lf 1564827) (lf 1144008871808172048) (lf 1564827) (lf 1564827)) (node (lf 135804653068487) (lf 9371954891426951331886) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056519836713138) (lf 16846225512) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 3449251) (lf 6051171644292049518604) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1008913529518686238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 9371756723147742019612) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321433) (lf 1130537656016338952) (lf 15101321433) (lf 15101321433))) (node (node (lf 5033271307) (lf 3408183) (lf 8707691943194918322190) (lf 5033271307)) (node (lf 97318524477583) (lf 1144021519413788718) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 8265042151815214858270) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 1130533258909286422) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422740499) (lf 3211625) (lf 135249997512726) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 1144031961552699459) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353737) (lf 8855247897879028072492) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1130537659237564472) (lf 16175194343) (lf 16175194343))) (node (node (lf 1286173) (lf 112163272884240) (lf 13960085584) (lf 1286173)) (node (lf 1548469) (lf 900819985864507408) (lf 1548469) (lf 1548469)) (node (lf 1777879) (lf 8855401024664405458996) (lf 1777879) (lf 1777879)) (node (lf 69826975031351) (lf 76974940848136) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 9002749775282748817420) (lf 4630814725)) (node (lf 1400875) (lf 109955994943523) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 8265105201110486532124) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 1044920335097200652) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3293509) (lf 7231862348601457147924) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1144013272338382900) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1008900880973791272) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 11007123492) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 3482023) (lf 7969822192339821985828) (lf 99516339626117)) (node (lf 105015642742935) (lf 900805692213133328) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443449541) (lf 8265105209906579554348) (lf 16443449541) (lf 16443449541)) (node (lf 62129856913489) (lf 936857579513495579) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14966579351) (lf 89620666974236) (lf 135252279214136) (lf 14966579351)) (node (lf 2089151) (lf 1080981565829988368) (lf 2089151) (lf 2089151)) (node (lf 1810635) (lf 9371909859828724056118) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 7231799291609604079624) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 118756651761676) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 810742501865848876) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 6420241643651337650206) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1130485979774369812) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204107) (lf 3391821) (lf 8707908119275567382548) (lf 17043571204107)) (node (lf 64324987412517) (lf 1144014371850010678) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681671) (lf 900819985864507432) (lf 16040681671) (lf 16040681671)) (node (lf 59930564993069) (lf 1130534359494672422) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782145171) (lf 3416479) (lf 8707836070477622345764) (lf 118209782145171)) (node (lf 1515703) (lf 1144001175226662928) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 8264961095818015064110) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587536) (lf 13959913552) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 24741763391493) (lf 963856087936163868) (lf 118760544075846) (lf 24741763391493)) (node (lf 614467) (lf 783712100156768284) (lf 614467) (lf 614467)) (node (lf 761933) (lf 9371909871923351961676) (lf 761933) (lf 761933)) (node (lf 134155989614776) (lf 8560036922513145774088) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 548871) (lf 9408965512754617893054) (lf 7969930263337716285448) (lf 548871)) (node (lf 30239724199943) (lf 810734798842003486) (lf 135255768875116) (lf 30239724199943)) (node (lf 13758931077) (lf 7379481341585722294300) (lf 13758931077) (lf 13758931077)) (node (lf 17114587351) (lf 828747552714588168) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899086345) (lf 3457325) (lf 90169483231246) (lf 4899086345)) (node (lf 25841409253391) (lf 819750800632234030) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 7896017198347805163550) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 96767426347030) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 3440993) (lf 7674674279463350894614) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 1080976071694614604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843385361) (lf 1144046255204073512) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994217999302828) (lf 1441947) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1261038683465875464) (lf 13086556176) (lf 127554489745446) (lf 1261038683465875464)) (node (lf 2056371) (lf 918829986595848208) (lf 2056371) (lf 2056371)) (node (lf 8191327264458147414166) (lf 8264961099116549947444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675403390463279156) (lf 15838961772) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 1597587) (lf 3178761) (lf 792714907673067532) (lf 1597587)) (node (lf 31338833174537) (lf 1080971123556745246) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 8264961085922410414108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 1130481581190922252) (lf 15101272273) (lf 15101272273))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 118756785979406) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 900827139937992756) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 8265060166213724373022) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 1130538756467507222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3178861) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1080987068958376032) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12470512451469747699730) (lf 7896026213243641315372) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194287) (lf 891820483057057819) (lf 16175194287) (lf 16175194287))) (node (node (lf 10478164998020038606860) (lf 117660831105040) (lf 15973351534) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 1080963973643681808) (lf 12685058205) (lf 12685058205)) (node (lf 15101272265) (lf 9372026952319524274228) (lf 15101272265) (lf 15101272265)) (node (lf 16577880279) (lf 6789041405042750504968) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 8707610877302113878028) (lf 13221568645)) (node (lf 11745468587) (lf 112163272884264) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 9371954881531346681884) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 10403020812) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3227975) (lf 91269397528596) (lf 112711552835723)) (node (lf 3691405331) (lf 900827140072210486) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 900815587817930792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110461640) (lf 138000521805862) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 810733704834072708) (lf 3228021) (lf 7305793448880598712356) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 1080949679992307728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832672917) (lf 9371954890327439704108) (lf 14832672917) (lf 14832672917)) (node (lf 1657386792662138960) (lf 1130531063107223622) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1843357) (lf 783712101566103580) (lf 8707800059272789360708) (lf 1843357)) (node (lf 12819226783) (lf 1144046255204073488) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 7896125307828606435400) (lf 1827019) (lf 1827019)) (node (lf 16577798361) (lf 8559964864919107715080) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 792714907807285262) (lf 4765048839)) (node (lf 97318390292621) (lf 918841537910636588) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 7527046288075924013086) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 138000521658388) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3244369) (lf 6789140491931134230550) (lf 25840603766799)) (node (lf 64324987297813) (lf 963880277192015939) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040648847) (lf 1080963973643681832) (lf 16040648847) (lf 16040648847)) (node (lf 62129722466349) (lf 16845684774) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3539325) (lf 8707908128071660404772) (lf 118209782145159)) (node (lf 516147) (lf 117653515862032) (lf 516147) (lf 516147)) (node (lf 103367511432038939215151174) (lf 7896107279136445759534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367650955440) (lf 1130533263338471512) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 55528894341157) (lf 1008913529384468508) (lf 8707836094666878156880) (lf 55528894341157)) (node (lf 1663171) (lf 918820090991149084) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 8855446079352376918102) (lf 15101305037) (lf 15101305037)) (node (lf 208914994790492) (lf 936845488643768328) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8560262102494514708488) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 900827138461597726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 8855220867485170778140) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 1130517864806744072) (lf 17114587295) (lf 17114587295))) (node (node (lf 9195012228) (lf 3440943) (lf 828759097989333006) (lf 9195012228)) (node (lf 11142112669538808283150) (lf 1008901984982138926) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5167996939) (lf 7379517371482252951582) (lf 5167996939) (lf 5167996939)) (node (lf 7986798631) (lf 891797948437413910) (lf 7986798631) (lf 7986798631))) (node (node (lf 1224988445433233416) (lf 3539297) (lf 108861718052886) (lf 1224988445433233416)) (node (lf 34638441930791) (lf 1144026463994478659) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 7895990184446622285868) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324271) (lf 1130517868027969592) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261056277933621256) (lf 107214061027344) (lf 936849889374634040) (lf 1261056277933621256)) (node (lf 9224227824150015983770) (lf 1144009971319816208) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798001593970114710) (lf 8265042163909842763828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 16375832692) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 6125057699778824273932) (lf 1409359877)) (node (lf 57728185999397) (lf 94568939094056) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 7896107269240841109532) (lf 57729259987013) (lf 57729259987013)) (node (lf 876611) (lf 1130504670935449612) (lf 876611) (lf 876611))) (node (node (lf 24740957888523) (lf 3506491) (lf 130851414065166) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 963877534721294388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344237589254090412032012) (lf 8855401012569777553438) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040712) (lf 747687708499165220) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220629) (lf 3162479) (lf 828759099465728036) (lf 1220629)) (node (lf 105015777091751) (lf 1144037463741677664) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 7527172396562072010796) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 1130522266879852612) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832345229) (lf 131948912074768) (lf 108863999754296) (lf 14832345229)) (node (lf 4228309023) (lf 1008916274136809488) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 8855337975369133785142) (lf 778333) (lf 778333)) (node (lf 17114783927) (lf 792714907404632072) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 972874285931233292) (lf 11074183301)) (node (lf 15772016811) (lf 123151745310760) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 810734797835272222) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 1130511268139532302) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 3375433) (lf 972874286468104212) (lf 112711552966797)) (node (lf 16308936883) (lf 963870386754863158) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 1080959575597105192) (lf 16040730827) (lf 16040730827)) (node (lf 15906726059) (lf 1130511269750145062) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838659603) (lf 3228023) (lf 9076680879959936892964) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 783713199668314128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854691476) (lf 7527082325669036064814) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507192107185) (lf 16845946950) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 352291) (lf 819744752848519196) (lf 8707908145663846449220) (lf 352291)) (node (lf 1564849) (lf 6715326497336932417564) (lf 1564849) (lf 1564849)) (node (lf 2056403) (lf 8265105225299742343240) (lf 2056403) (lf 2056403)) (node (lf 16443580601) (lf 792723703497785352) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 6789077437138304417806) (lf 13355786375)) (node (lf 130304007577765) (lf 1008900880973791267) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 9371720695450234617886) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1130512368053829652) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448974183116652550) (lf 3424599) (lf 8560027923010472411158) (lf 9961448974183116652550)) (node (lf 93091568025198314593222676) (lf 1080973869248479299) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978771065159822) (lf 1008916274136809512) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057873101) (lf 108863463579718) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870385950048390) (lf 3441023) (lf 828759099599945766) (lf 963870385950048390)) (node (lf 11584834534455200006170) (lf 783720896249823248) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 103367511432038389123694614) (lf 7896125293534955274286) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896979) (lf 1130538760896692312) (lf 7986896979) (lf 7986896979))) (node (node (lf 99517413499013) (lf 1080971123422527516) (lf 8781713142954398154832) (lf 99517413499013)) (node (lf 42336097181701) (lf 1144000075715117084) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832738461) (lf 2056219) (lf 14832738461) (lf 14832738461)) (node (lf 1711431637323710524) (lf 7674674271766769500168) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 127552476479496) (lf 1138823)) (node (lf 819750800901554310) (lf 963859941058854942) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 7527082315773431414812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 1130531058946473992) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13422895238) (lf 3375413) (lf 1044931880103510030) (lf 13422895238)) (node (lf 11142328850567594819598) (lf 1080959575597277230) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 8855256897381701435422) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 972862741730230294) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250834952) (lf 3260771) (lf 127553416003606) (lf 1225023080250834952)) (node (lf 65424633258023) (lf 1080981569252753494) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 7379508371979579588652) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 1130531062167699512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1286299) (lf 107214597963792) (lf 12349472824) (lf 1286299)) (node (lf 499765) (lf 963869282075574288) (lf 499765) (lf 499765)) (node (lf 5973401673) (lf 8265060178308352278580) (lf 5973401673) (lf 5973401673)) (node (lf 69826975260727) (lf 6051162634893771505672) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 7305649320498383061004) (lf 2483134469)) (node (lf 10920940896786378440740) (lf 98966985670696) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453641) (lf 7896125283639350624284) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 1130512367516958732) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3178821) (lf 7674521155976508391444) (lf 42333143965709)) (node (lf 132503030849709) (lf 1008913530995081268) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871693) (lf 9372026940224896368670) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960348811304) (lf 1130511269615927332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3557007381) (lf 3342703) (lf 1044931881579905060) (lf 3557007381)) (node (lf 135802102669463) (lf 774704900767711248) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564352149) (lf 7896125292435443646508) (lf 14564352149) (lf 14564352149)) (node (lf 9372026984762366017710) (lf 1130537660042870852) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551960965571011592206) (lf 139651063988240) (lf 127555697705016) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 1008918473160097808) (lf 8523341855) (lf 8523341855)) (node (lf 778267) (lf 8855355989767643299894) (lf 778267) (lf 778267)) (node (lf 140204310421687) (lf 81372987424776) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 107761535320076) (lf 1006706695)) (node (lf 59926403915789) (lf 139648916504616) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485861384) (lf 963857187447570462) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 1130537656418992142) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828892453707914) (lf 3244363) (lf 7969822183543728963604) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 1008913531129298998) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027382927) (lf 963869282075574312) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 1130522264866586662) (lf 1941613) (lf 1941613))) (node (node (lf 5838921751) (lf 3187075) (lf 8781541981979301953572) (lf 5838921751)) (node (lf 3825655849) (lf 918821190502694928) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 9371756733043346669614) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1130533262801600592) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1400995) (lf 900827138327379996) (lf 8560226107782356140102) (lf 1400995)) (node (lf 1515697) (lf 8264852999531353325596) (lf 1515697) (lf 1515697)) (node (lf 9224371956932425629850) (lf 9371954905720602493000) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135256306679992) (lf 8707601867903835865096) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 6789140487533087719438) (lf 11208417415)) (node (lf 130303739076749) (lf 1080958479508570156) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 7527055295275178770462) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 1044920335634071572) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3359067) (lf 792724803948953622) (lf 96217938911371)) (node (lf 101716973625493) (lf 1144024269602144328) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395977) (lf 1008918473160097832) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823917) (lf 138003206242392) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5972877333) (lf 131954482479139) (lf 7969822193439333613606) (lf 5972877333)) (node (lf 1548443) (lf 918828887084204048) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 8265105211006091182126) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026919682631049378) (lf 86865915215902) (lf 127557845188696) (lf 1026919682631049378)) (node (lf 11953940559313576148996) (lf 7379472334386467536924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510338079) (lf 698139315229851656) (lf 6510338079) (lf 6510338079)) (node (lf 1720444884563640382) (lf 101164197019656) (lf 1720444884563640382) (lf 1720444884563640382)))))) (node (node (node (node (node (lf 286725) (lf 1148555360443678910) (lf 7969885227341442498568) (lf 286725)) (node (lf 30239724216359) (lf 783715955963707422) (lf 9003074085033454960744) (lf 30239724216359)) (node (lf 15369576645) (lf 9371720694350722990108) (lf 15369576645) (lf 15369576645)) (node (lf 1843423) (lf 747682759421771784) (lf 1843423) (lf 1843423))) (node (node (lf 1140924423) (lf 3375405) (lf 8781388847497343172622) (lf 1140924423)) (node (lf 8707709974640019669132) (lf 810743593928343587) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769540) (lf 6715425577628246376478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 738675561106538518) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3318163) (lf 936845489583292438) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 1008918473160097859) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418129) (lf 1144031961552699432) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 138005085290612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972860937) (lf 86865915133968) (lf 114360350015526) (lf 5972860937)) (node (lf 2056383) (lf 810743593928343568) (lf 2056383) (lf 2056383)) (node (lf 135804653068439) (lf 9372026949020989390894) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 1071986461069115419) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 3482023) (lf 792711609138135052) (lf 1335435)) (node (lf 31338833174565) (lf 1080950779503992862) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503909063) (lf 7379517370382741323804) (lf 15503909063) (lf 15503909063)) (node (lf 15101321425) (lf 1130538755527983112) (lf 15101321425) (lf 15101321425))) (node (node (lf 9597722763) (lf 3424567) (lf 9076626824669780443150) (lf 9597722763)) (node (lf 131403519221927) (lf 819754099167117364) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921869) (lf 8855337962174994251806) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781959) (lf 1071941933532561430) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570224147) (lf 3228009) (lf 792724804888477732) (lf 5570224147)) (node (lf 93696104730989123407855638) (lf 1144031966183538774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 9371756731943835041836) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 1130538758749208632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478020865789331144716) (lf 117653515821072) (lf 14496956504) (lf 10478020865789331144716)) (node (lf 1548461) (lf 918834384642424848) (lf 1548461) (lf 1548461)) (node (lf 123709622509769) (lf 9371909858729212428340) (lf 123709622509769) (lf 123709622509769)) (node (lf 65427854778423) (lf 5534662808028219293704) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 9076536751577721241612) (lf 9463472261)) (node (lf 3154485291) (lf 109962102112296) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 8855401011470265925660) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 1130531059214909452) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 7969732111551181389844) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1144021519816441908) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1144008871808172072) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145189) (lf 16845668388) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537312389) (lf 3506545) (lf 8560118002699601379364) (lf 10537312389)) (node (lf 135802505322663) (lf 918820090991050768) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564237461) (lf 8855401020266358947884) (lf 14564237461) (lf 14564237461)) (node (lf 62129722695761) (lf 1130517868967493702) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8191210140077751713934) (lf 774708756574732316) (lf 7674737355146901635140) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1144031961552699408) (lf 12819292335) (lf 12819292335)) (node (lf 2056413) (lf 8855446061760190873654) (lf 2056413) (lf 2056413)) (node (lf 16577896681) (lf 7305586267904576503816) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 8707908114877520871436) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 878300894926897196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013063) (lf 6641602572536254922782) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564549) (lf 738675560972320788) (lf 7852564549) (lf 7852564549))) (node (node (lf 25839664226315) (lf 3457357) (lf 129752305074196) (lf 25839664226315)) (node (lf 31339638464533) (lf 1144021519950659638) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 918834384642424872) (lf 13624729743) (lf 13624729743)) (node (lf 7584194661) (lf 1130537658029604902) (lf 7584194661) (lf 7584194661))) (node (node (lf 100615985488007) (lf 3441021) (lf 8781623046772594769956) (lf 100615985488007)) (node (lf 1515701) (lf 95660598951952) (lf 1515701) (lf 1515701)) (node (lf 65426915254295) (lf 8855256906177794457646) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919587504) (lf 16846028880) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 55528357437477) (lf 963877533110681628) (lf 127556637229126) (lf 55528357437477)) (node (lf 680003) (lf 810733698323644444) (lf 680003) (lf 680003)) (node (lf 6241755165) (lf 8855446073854818779212) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 8707610875103090622472) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548875) (lf 3162371) (lf 8560226073697495678984) (lf 548875)) (node (lf 56628540203047) (lf 819744752982736926) (lf 135255903092846) (lf 56628540203047)) (node (lf 125907840311429) (lf 7527055294175667142684) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 1130504670667014152) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926016521) (lf 3506477) (lf 792724803412082702) (lf 40134926016521)) (node (lf 61026049810471) (lf 918841538044854318) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 8264952079822667284510) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 138000521674774) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898509) (lf 3473761) (lf 7969822184643240591382) (lf 44531361898509)) (node (lf 1499191) (lf 1080976068271767619) (lf 1499191) (lf 1499191)) (node (lf 62128917192721) (lf 6641611587432091074604) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 2056368) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275651919880) (lf 94568939094032) (lf 129753513033766) (lf 1261056275651919880)) (node (lf 1400987) (lf 963865983540641808) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061571222) (lf 8855256909476329340980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007283) (lf 16846258284) (lf 2007283) (lf 2007283)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 6051207673089068548108) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1144003926154002462) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 8855256896282189807644) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 1130484879725854732) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3391803) (lf 8707908115977032499214) (lf 1155085)) (node (lf 7010555477762724118670) (lf 918833285130903604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 8855355976573503766558) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 10066550806) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3195245) (lf 8560036937906308562980) (lf 12013723795)) (node (lf 101717107957927) (lf 1144037459110920227) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761491) (lf 8264961094718503436332) (lf 1761491) (lf 1761491)) (node (lf 17114718443) (lf 1130512371275055172) (lf 17114718443) (lf 17114718443))) (node (node (lf 85837127663780156267462668) (lf 123156241842192) (lf 16510222454) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1144014369366392848) (lf 12684992669) (lf 12684992669)) (node (lf 1843417) (lf 7527172402059630149686) (lf 1843417) (lf 1843417)) (node (lf 16577880247) (lf 78074452492296) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 91268860657676) (lf 10000375941)) (node (lf 11611234443) (lf 117660831105064) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 9372026939125384740892) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 16845471756) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3260743) (lf 828759098391986196) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 918834384642424867) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 918829986595848232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 828753594659684379) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3277173) (lf 7969876235535350530084) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1144000075715018768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443285653) (lf 9372026947921477763116) (lf 16443285653) (lf 16443285653)) (node (lf 1657386792527921232) (lf 1130533262130511942) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 15033680028) (lf 878297595318222876) (lf 114362363281476) (lf 15033680028)) (node (lf 17114325167) (lf 6346391615862070296604) (lf 17114325167) (lf 17114325167)) (node (lf 2056415) (lf 8265060189303468556360) (lf 2056415) (lf 2056415)) (node (lf 16577798329) (lf 9076473698983914684424) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 6789068429939049660430) (lf 9597689991)) (node (lf 95119232770189) (lf 963864889196724268) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 7895981169550786134046) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 828747553519894548) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3162451) (lf 7231862349700968775702) (lf 25840603750411)) (node (lf 93089501971846011145191444) (lf 963880284506996808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978771065159878) (lf 1144014369366392872) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315693613) (lf 101166882185272) (lf 7315693613) (lf 7315693613))) (node (node (lf 819742003734659206) (lf 3359103) (lf 9003056033251550101540) (lf 819742003734659206)) (node (lf 516139) (lf 123151745089552) (lf 516139) (lf 516139)) (node (lf 103366625961301253300994070) (lf 8265042160611307880494) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085497268139327664) (lf 1071975468972752984) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88255274378863047984037892) (lf 1080949679992365084) (lf 118761215164496) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 963856087935942684) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 9371954913417183887446) (lf 15101304989) (lf 15101304989)) (node (lf 208914994790460) (lf 972874285662797832) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 8707836055084459556872) (lf 1204357)) (node (lf 100617059360903) (lf 918823944785068062) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858498) (lf 9371729701549977747484) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843297) (lf 972862740790706184) (lf 1843297) (lf 1843297))) (node (node (lf 109960357789828) (lf 3457327) (lf 882802293517877262) (lf 109960357789828)) (node (lf 11142328850567594852390) (lf 1008901980485607470) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12175328511995280900106) (lf 7527091324072197799966) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 6912794663) (lf 1130512368188047382) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389073414974177288) (lf 3162467) (lf 8707800033984021921814) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 1144026468625399884) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 8264925065921484406828) (lf 15101206733) (lf 15101206733)) (node (lf 69826438291503) (lf 972878684984377400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 237595) (lf 98966985670672) (lf 972878686393663544) (lf 237595)) (node (lf 1548349) (lf 819754091852234768) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 8855337974269622157364) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 16846323828) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 792723703766220812) (lf 2483101701)) (node (lf 57727112224777) (lf 107213926793256) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 8265042150715703230492) (lf 40136939708425) (lf 40136939708425)) (node (lf 942147) (lf 882790748511567884) (lf 942147) (lf 942147))) (node (node (lf 15944059559941) (lf 3522875) (lf 6051207677487115059220) (lf 15944059559941)) (node (lf 8781505959783715618958) (lf 1008905279020367907) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 9371909846634584522782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040680) (lf 138000521789476) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1946329107) (lf 3211631) (lf 882802294994272292) (lf 1946329107)) (node (lf 135802505339063) (lf 1144046255204073539) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 7896107278036934131756) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 1130531062973005892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8117414155484147122316) (lf 131954482479120) (lf 114361557975096) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 1080973869248479248) (lf 8523341879) (lf 8523341879)) (node (lf 761939) (lf 9371846809433940754486) (lf 761939) (lf 761939)) (node (lf 16577781975) (lf 6789068426640514777096) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 11812306956) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 123158389325864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 819741997224230942) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 1130522263255973902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907278172292) (lf 3408201) (lf 1044931880506163220) (lf 774704907278172292)) (node (lf 12282388627) (lf 963870381587324982) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 1144009971319816232) (lf 14027415695) (lf 14027415695)) (node (lf 16040943819) (lf 1130512369261789222) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 3252619) (lf 107763145932836) (lf 3691241495)) (node (lf 1515577) (lf 810734797835190288) (lf 1515577) (lf 1515577)) (node (lf 1098997070428668052) (lf 7896017207143898185774) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507192074449) (lf 1130522267685158992) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 417827) (lf 819740898585133084) (lf 127556503011396) (lf 417827)) (node (lf 12685090993) (lf 7379409283991684235292) (lf 12685090993) (lf 12685090993)) (node (lf 1728667) (lf 8855401035659521736776) (lf 1728667) (lf 1728667)) (node (lf 16443449529) (lf 6789140484234552836104) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 82472901722126) (lf 10134610055)) (node (lf 103915728511117) (lf 1008900885470511148) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 6641611579735509680158) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1130517865612050452) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879765196810) (lf 3473751) (lf 8707601875600417259542) (lf 9961448981879765196810)) (node (lf 101716973740197) (lf 1080973874818842696) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065127054) (lf 1080973869248479272) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057873069) (lf 138001998282822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870386419851398) (lf 3473791) (lf 936845490657034278) (lf 963870386419851398)) (node (lf 1564861) (lf 810742494416699408) (lf 1564861) (lf 1564861)) (node (lf 119311441748167) (lf 8265060175009817395246) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896947) (lf 14496784472) (lf 7986896947) (lf 7986896947))) (node (node (lf 125906229502117) (lf 1144000075715338268) (lf 9003074071839315427408) (lf 125906229502117)) (node (lf 11953940561512800755778) (lf 6420241642551826022428) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1826911) (lf 698134917183275016) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 7969822176946659196936) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 129751499767816) (lf 1204359)) (node (lf 1035927981531652258) (lf 963857187447791646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430052551) (lf 7896017197248293535772) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457348688) (lf 1130533257969762312) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13422895236) (lf 3391797) (lf 11812323342) (lf 13422895236)) (node (lf 97318524510375) (lf 1080971124630487086) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925323) (lf 9371765731446508404766) (lf 1925323) (lf 1925323)) (node (lf 15638257831) (lf 1130522263792844822) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3309923) (lf 129752439291926) (lf 1204243)) (node (lf 65424633258007) (lf 1080981565829988419) (lf 65424633258007) (lf 65424633258007)) (node (lf 16175079633) (lf 7527082324569524437036) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 1130533261190987832) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302683) (lf 109955995164688) (lf 13154779204) (lf 1302683)) (node (lf 4094009373) (lf 1008905279020367888) (lf 4094009373) (lf 4094009373)) (node (lf 6510288969) (lf 8855355988668131672116) (lf 6510288969) (lf 6510288969)) (node (lf 65428660084791) (lf 792710509358055432) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 7969732107153134878732) (lf 4630618117)) (node (lf 10920940888539839889416) (lf 107214463729704) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57730333745223) (lf 8265060165114212745244) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 1130517865075179532) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3195205) (lf 7969669061156398088212) (lf 42334217707533)) (node (lf 16174686383) (lf 1080962874132160564) (lf 16174686383) (lf 16174686383)) (node (lf 121510062301381) (lf 810742494416699432) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282160193960214593576) (lf 972867689868099620) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 99516339626131) (lf 3375473) (lf 11812503588) (lf 99516339626131)) (node (lf 100617327796375) (lf 783712100156669968) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443400389) (lf 8265060173910305767468) (lf 16443400389) (lf 16443400389)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 734173611149213724) (lf 129754720993336) (lf 10551960982613777399830)) (node (lf 1564855) (lf 1080976068271767568) (lf 1564855) (lf 1564855)) (node (lf 12765570287955020955674) (lf 9371864823832450269238) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140204310323383) (lf 6051207670890045292552) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 108861046964236) (lf 2617319431)) (node (lf 11068316684945203691532) (lf 139651063988264) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 1008893184392364062) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 10403037198) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980775231620) (lf 3293515) (lf 101165002326036) (lf 7527046286980775231620)) (node (lf 1482805) (lf 1080963973643681827) (lf 1482805) (lf 1482805)) (node (lf 16040845521) (lf 1008905279020367912) (lf 16040845521) (lf 16040845521)) (node (lf 7584194667) (lf 1044926383417786406) (lf 7584194667) (lf 7584194667))) (node (node (lf 47832447049751) (lf 3219847) (lf 108862657576996) (lf 47832447049751)) (node (lf 3825639465) (lf 963857187447488528) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 7379517380278345973806) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057856689) (lf 1130534362313244752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1466531) (lf 918820090991108124) (lf 8707800060372300988486) (lf 1466531)) (node (lf 104466222612656) (lf 8855148809891132719132) (lf 104466222612656) (lf 104466222612656)) (node (lf 6510321741) (lf 9372026963314640552008) (lf 6510321741) (lf 6510321741)) (node (lf 135256306548920) (lf 90169080578056) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 7231862345302922264590) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 1080971124496269356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668971721) (lf 7895990176750040891422) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 1130531059751780372) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 3391835) (lf 6789149499130388987926) (lf 10671480971)) (node (lf 134702591025317) (lf 963882476215304259) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418185) (lf 1080976068271767592) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 127555161251944) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3825393673) (lf 89620666875920) (lf 8560118003799113007142) (lf 3825393673)) (node (lf 2056381) (lf 963864884028997648) (lf 2056381) (lf 2056381)) (node (lf 135804250415255) (lf 8855401021365870575662) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 1130537662458789992) (lf 16577880275) (lf 16577880275))) (node (node (lf 1026915284114751620) (lf 107212987236382) (lf 129756868477016) (lf 1026915284114751620)) (node (lf 11953940561512599404548) (lf 7527046286976412385308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8523604055) (lf 1130484879457419272) (lf 8523604055) (lf 8523604055)) (node (lf 1720444884563509310) (lf 7674728314962298044424) (lf 1720444884563509310) (lf 1720444884563509310)))))) (node (node (node (node (node (lf 90119) (lf 1148555360443547838) (lf 8560181037701221892104) (lf 90119)) (node (lf 25841275035655) (lf 878297595452440606) (lf 129757942218856) (lf 25841275035655)) (node (lf 13490495621) (lf 6641611578635998052380) (lf 13490495621) (lf 13490495621)) (node (lf 17114603743) (lf 1130494775062216712) (lf 17114603743) (lf 17114603743))) (node (node (lf 1140924421) (lf 3391789) (lf 9002749776382260445198) (lf 1140924421)) (node (lf 8707709976289488437388) (lf 810743601377476654) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7969930299079227113608) (lf 7379508364282998194206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 747682760361295894) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 3375457) (lf 972874286602321942) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 1008918479804039244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192777) (lf 1080987063388209192) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218401956012) (lf 138005219508342) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5973155861) (lf 107212987154448) (lf 118758396592166) (lf 5973155861)) (node (lf 1466539) (lf 819750793317302288) (lf 1466539) (lf 1466539)) (node (lf 135804116066455) (lf 7527091336166825705524) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852679221) (lf 1130534364192292972) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1597579) (lf 3514795) (lf 6789041407241773760524) (lf 1597579)) (node (lf 22542605918217) (lf 1080953531370700830) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430036103) (lf 7527091322972686172188) (lf 14430036103) (lf 14430036103)) (node (lf 15101305049) (lf 10402988040) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476770955) (lf 3473719) (lf 101164599672846) (lf 11476770955)) (node (lf 131403519221903) (lf 900818892459933748) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140421) (lf 9371846796239801221150) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577781927) (lf 1130537656955863062) (lf 16577781927) (lf 16577781927))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 6789149506826970382372) (lf 82814444134824463330082835)) (node (lf 93696104703966975552176150) (lf 1080987066810892384) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 7379517379178834346028) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 12349300792) (lf 17114734831) (lf 17114734831))) (node (node (lf 10478164980977407000588) (lf 117658683621392) (lf 15570698344) (lf 10478164980977407000588)) (node (lf 1548445) (lf 963870381587218448) (lf 1548445) (lf 1548445)) (node (lf 15101272279) (lf 8855446060660679245876) (lf 15101272279) (lf 15101272279)) (node (lf 13798700558169410289718) (lf 6051171642093026263048) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 90169349013516) (lf 10000343173)) (node (lf 3154468875) (lf 109964249595944) (lf 3154468875) (lf 3154468875)) (node (lf 44535120437257) (lf 9371909845535072895004) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 1130533258238197772) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3162439) (lf 8560027921910960783380) (lf 95118293049483)) (node (lf 3557187603) (lf 900819991971561526) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 810743593928343592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241481) (lf 96768163627035) (lf 15638241481) (lf 15638241481))) (node (node (lf 12147990677) (lf 3178869) (lf 9076626836764408348708) (lf 12147990677)) (node (lf 135801968320663) (lf 963856087935844368) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449493) (lf 9371909854331165917228) (lf 16443449493) (lf 16443449493)) (node (lf 1657386792662171752) (lf 972886377069330459) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1302685) (lf 878296495806578716) (lf 108864805060676) (lf 1302685)) (node (lf 12819292319) (lf 1080987063388209168) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 9371954895824997842998) (lf 1810587) (lf 1810587)) (node (lf 16577896665) (lf 7674521149379438624776) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 129751768203276) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 900827139401121836) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 6715389548831227346974) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 747682760227078164) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204103) (lf 3490125) (lf 6125057705276382412822) (lf 17043571204103)) (node (lf 64325255864357) (lf 918844280247222339) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681615) (lf 963870381587218472) (lf 16040681615) (lf 16040681615)) (node (lf 7584194637) (lf 1130538757541249062) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171532423) (lf 3473789) (lf 9076770951952484466724) (lf 118208171532423)) (node (lf 516157) (lf 109955994943504) (lf 516157) (lf 516157)) (node (lf 65426781003799) (lf 9371765740242601426990) (lf 65426781003799) (lf 65426781003799)) (node (lf 8892402629997261095088) (lf 1044953871208480856) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 29139809902597) (lf 1008895937198424092) (lf 129755660517446) (lf 29139809902597)) (node (lf 1614019) (lf 819740897712603164) (lf 1614019) (lf 1614019)) (node (lf 761885) (lf 9371954907919625748556) (lf 761885) (lf 761885)) (node (lf 2056435) (lf 91268592222216) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8707800026287440527368) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 878301993499017246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543813) (lf 7895990175650529263644) (lf 15369543813) (lf 15369543813)) (node (lf 2089183) (lf 1130511267736879112) (lf 2089183) (lf 2089183))) (node (node (lf 4899282953) (lf 3359023) (lf 6789149494732342476814) (lf 4899282953)) (node (lf 61026049810447) (lf 963865983540813870) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443753096) (lf 8855247890182446678046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 828747553654112278) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 3490145) (lf 101165136543766) (lf 44531361898505)) (node (lf 31339772796967) (lf 1080976073842098252) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632368042000) (lf 6715398563727063498796) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826572574823) (lf 1130511270958104632) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1261056277933637652) (lf 107213926793232) (lf 130853024677926) (lf 1261056277933637652)) (node (lf 2056363) (lf 1008901980485435408) (lf 2056363) (lf 2056363)) (node (lf 9076770979996205891734) (lf 9371765743541136310324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662517) (lf 1130538762373087342) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1089541) (lf 3326217) (lf 792716007184711692) (lf 1089541)) (node (lf 57727112241161) (lf 1144001175226966046) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 9371765730346996776988) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 1130494775330652172) (lf 843877) (lf 843877))) (node (node (lf 15944059559947) (lf 3440955) (lf 127552879132686) (lf 15944059559947)) (node (lf 8781505959783715651750) (lf 918841538447507508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 9371864810638310735902) (lf 59928551661581) (lf 59928551661581)) (node (lf 57731273269289) (lf 10403102742) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14161207443) (lf 3244397) (lf 8707610890496253411364) (lf 14161207443)) (node (lf 101717107957911) (lf 1144037461594194016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 8855256905078282829868) (lf 1990867) (lf 1990867)) (node (lf 140203773485231) (lf 1130517868833275972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537312397) (lf 123151745310736) (lf 8707746009480191049784) (lf 10537312397)) (node (lf 1564735) (lf 918844280247222288) (lf 1564735) (lf 1564735)) (node (lf 1777865) (lf 7896107283534492270646) (lf 1777865) (lf 1777865)) (node (lf 17114783975) (lf 5534689829625983565832) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 828759097855115276) (lf 11074117765)) (node (lf 15772000427) (lf 123151745089571) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 774706000279437342) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 1130494775464869902) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 3293511) (lf 882802293920530452) (lf 112710479093893)) (node (lf 12282405043) (lf 918834384642531382) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 963865983540641832) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 828753601303609382) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563219) (lf 3309941) (lf 8560172045895129923620) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 86864103194640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269854691524) (lf 6715425586424339398702) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507192107241) (lf 1130537660177088582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 303139) (lf 810737553593761820) (lf 8707836088069808390212) (lf 303139)) (node (lf 17114325151) (lf 6420178592157042720796) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 8855355999663247949896) (lf 1826971) (lf 1826971)) (node (lf 16577667257) (lf 82472499068936) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 81373390077966) (lf 10134560903)) (node (lf 130303739125925) (lf 963864884029186092) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 8264916051025648255006) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 1130504671472320532) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 3359063) (lf 7305649325995941199894) (lf 25840603750407)) (node (lf 93091568025198314593337380) (lf 1008916274136809539) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999913480043151502) (lf 918844280247222312) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315497005) (lf 138001058758712) (lf 7315497005) (lf 7315497005))) (node (node (lf 963857191810515078) (lf 3383707) (lf 127554355527716) (lf 963857191810515078)) (node (lf 516123) (lf 131948911853584) (lf 516123) (lf 516123)) (node (lf 103367511432038939215151126) (lf 8855337970971087274030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 1130534362850115672) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414891845003001860) (lf 1080953531236483100) (lf 8707908152260916215888) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1008892084880736284) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 9372026971011221946454) (lf 1810637) (lf 1810637)) (node (lf 208914994659388) (lf 1044931879700856840) (lf 208914994659388) (lf 208914994659388))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 118756383326216) (lf 1335429)) (node (lf 127005875364007) (lf 918821190502998046) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664485213765386246) (lf 6715425576528734748700) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517712) (lf 1130522262853320712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 109960357789828) (lf 3506479) (lf 936845489046421518) (lf 109960357789828)) (node (lf 11142328842320922066958) (lf 1008913530592428078) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679563) (lf 7896026205547059920926) (lf 1679563) (lf 1679563)) (node (lf 16040927463) (lf 936833944711200790) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250851340) (lf 3195235) (lf 114359276273686) (lf 1225023080250851340)) (node (lf 65424767508519) (lf 1008923970718318659) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 8855220876281263800364) (lf 16174948557) (lf 16174948557)) (node (lf 110621361578709332567834670) (lf 1130522266074546232) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 253979) (lf 107214463729680) (lf 1044936280431722552) (lf 253979)) (node (lf 4094074925) (lf 900818886352863248) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348809) (lf 9371846808334429126708) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 16846340214) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 6789140486433576091660) (lf 4630585349)) (node (lf 57728185999369) (lf 95668450738216) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 8855337961075482624028) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 1130511268005314572) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740152582149) (lf 3350935) (lf 792716007721582612) (lf 24740152582149)) (node (lf 8781505959233624260750) (lf 1008905283517022260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 8855446048566051340318) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 828752501791981604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29139004465171) (lf 3244399) (lf 891809494249029668) (lf 29139004465171)) (node (lf 101717107859607) (lf 1144046259834699888) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 8265042159511796252716) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 1130533261996294212) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302559) (lf 139648916504592) (lf 118759604551736) (lf 1302559)) (node (lf 4228243487) (lf 1144024264971190288) (lf 4228243487) (lf 4228243487)) (node (lf 778323) (lf 7896125297933001785398) (lf 778323) (lf 778323)) (node (lf 16577781943) (lf 7674512142180183867400) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 8707691942095406694412) (lf 13221798021)) (node (lf 1417261) (lf 131952334995496) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 900806791724859422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 1130531059349127182) (lf 1876069) (lf 1876069))) (node (node (lf 918820095354028164) (lf 3457353) (lf 11812372500) (lf 918820095354028164)) (node (lf 16308953267) (lf 1008906383028650038) (lf 16308953267) (lf 16308953267)) (node (lf 14966988999) (lf 900818886352863272) (lf 14966988999) (lf 14966988999)) (node (lf 16040943787) (lf 1130517866820010022) (lf 16040943787) (lf 16040943787))) (node (node (lf 5838725143) (lf 3277175) (lf 7969885242734605287460) (lf 5838725143)) (node (lf 31339772813353) (lf 819741997224149008) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269451923604) (lf 8264952088618760306734) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507192074417) (lf 1044949473161969744) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1351843) (lf 878301993364799516) (lf 129755526299716) (lf 1351843)) (node (lf 1548473) (lf 7526983236581629083676) (lf 1548473) (lf 1548473)) (node (lf 2056395) (lf 9371909869724328706120) (lf 2056395) (lf 2056395)) (node (lf 15638143161) (lf 7969732104954111623176) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 6125057700878335901710) (lf 11208351879)) (node (lf 130304007577741) (lf 1008900880973979692) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906181) (lf 6715398556030482104350) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 972862741596012564) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196806) (lf 3490135) (lf 8781388851895389683734) (lf 9961448981879765196806)) (node (lf 99517816152213) (lf 1144024264971190307) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978770662473870) (lf 1144024264971190312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307900154029) (lf 138002669371472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675913) (lf 3506559) (lf 1044931881714122790) (lf 1543675913)) (node (lf 1548467) (lf 819749693805658128) (lf 1548467) (lf 1548467)) (node (lf 122610110881991) (lf 8855355985369596788782) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896691) (lf 16846094424) (lf 16577896691) (lf 16577896691))) (node (node (lf 125905692565637) (lf 1144021518205829148) (lf 129756331606096) (lf 125905692565637)) (node (lf 11953832472922519257092) (lf 6641602571436743295004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510338135) (lf 1130480481410842632) (lf 6510338135) (lf 6510338135)) (node (lf 69826975227999) (lf 8560117987306438590472) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 130851011411976) (lf 1335431)) (node (lf 1035923583015338118) (lf 1008895937332641822) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 8264952078723155656732) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457315920) (lf 1071941932593037320) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3424565) (lf 7231952417295469838350) (lf 1138699)) (node (lf 131403519221931) (lf 1144009973803499566) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663115) (lf 7527172388865490616350) (lf 1663115) (lf 1663115)) (node (lf 16577847527) (lf 1044920335768289302) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3342691) (lf 130851950936086) (lf 1543675923)) (node (lf 65424633159703) (lf 1080981571400237142) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579145) (lf 7896017206044386557996) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 1071957876786708536) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269907) (lf 109964249595920) (lf 13288996934) (lf 1269907)) (node (lf 499757) (lf 1080962874132037648) (lf 499757) (lf 499757)) (node (lf 15101272279) (lf 9371864822732938641460) (lf 15101272279) (lf 15101272279)) (node (lf 69826975162455) (lf 6789032397843495747592) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 2483200005) (lf 3326223) (lf 8560027917512914272268) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 100066497314856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933166964745) (lf 8855355975473992138780) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 972862741059141644) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888517) (lf 3227973) (lf 82473304375316) (lf 24740957888517)) (node (lf 16174686381) (lf 1080971125033140276) (lf 16174686381) (lf 16174686381)) (node (lf 130306155323589) (lf 900814488306286632) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 1044925283906158628) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537312403) (lf 3408241) (lf 7231952429390097743908) (lf 10537312403)) (node (lf 135801968418983) (lf 810733698323546128) (lf 135801968418983) (lf 135801968418983)) (node (lf 14161584277) (lf 8855355984270085161004) (lf 14161584277) (lf 14161584277)) (node (lf 62129856946281) (lf 13154607172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 711654507528044572) (lf 130854232637496) (lf 10551960982613777399822)) (node (lf 1564847) (lf 1144026463994478608) (lf 1564847) (lf 1564847)) (node (lf 1827037) (lf 8265105215404137693238) (lf 1827037) (lf 1827037)) (node (lf 140204310192311) (lf 792716006916276232) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 8707800028486463782924) (lf 4764803079)) (node (lf 11068532865973856059428) (lf 783720904101576748) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125765) (lf 1080950779504033822) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 16845488142) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828892453707908) (lf 3342667) (lf 8707800032884510294036) (lf 918828892453707908)) (node (lf 31339638579237) (lf 1080963977066709046) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966988943) (lf 1080962874132037672) (lf 14966988943) (lf 14966988943)) (node (lf 7315742797) (lf 1130531060959739942) (lf 7315742797) (lf 7315742797))) (node (node (lf 100615985488019) (lf 3375485) (lf 114360215797796) (lf 100615985488019)) (node (lf 12416639157) (lf 1008893184392282128) (lf 12416639157) (lf 12416639157)) (node (lf 52232775720983) (lf 7527091332868290822190) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057660081) (lf 1130537660848177232) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1351717) (lf 918820090991370268) (lf 114362497499206) (lf 1351717)) (node (lf 565315) (lf 9371657643955939688476) (lf 565315) (lf 565315)) (node (lf 794717) (lf 8265105227498765598796) (lf 794717) (lf 794717)) (node (lf 1108019664322756792) (lf 792724803009429512) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13356032135) (lf 3408169) (lf 7305649321597894688782) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 1144008871808172067) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 8264925058224903012382) (lf 119311039013001) (lf 119311039013001)) (node (lf 9003074085041038983332) (lf 1130533258775068692) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222795) (lf 3473755) (lf 7969741119849947774998) (lf 11745222795)) (node (lf 103915996881045) (lf 963882483530252364) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 1144026463994478632) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 138004279984232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972877321) (lf 85766403489808) (lf 8707691956389057855526) (lf 5972877321)) (node (lf 1564851) (lf 1008900880973791248) (lf 1564851) (lf 1564851)) (node (lf 135804116164807) (lf 9371909855430677545006) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 1130538761970434152) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026919682161262724) (lf 774708756708950046) (lf 130856380121176) (lf 1026919682161262724)) (node (lf 13758963909) (lf 7895981168451274506268) (lf 13758963909) (lf 13758963909)) (node (lf 6376054815) (lf 698140414741495816) (lf 6376054815) (lf 6376054815)) (node (lf 1720444884026638398) (lf 8707745983091911983112) (lf 1720444884026638398) (lf 1720444884026638398)))))))
set_option maxRecDepth 524288 in
private def p41584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e3e1d2827ca71b1ee42c7538b808e024a9c3d38726a54e2620c938781e64e1641e88caa70717442e58588917b22f44ae936780d64d9a9c0c04501254dfe0228094a6fb0c54108537387ce01449b9537b85121c629bcc49709e51a4e0e88692a6ef1b34378537585464a4a9a6d34d119d4dce26284108aff15fc2ed53718c12176a9b7c3df07f54db63468418a6d71ea432a434580be4d4a19fc33f068a0e4a9b4c4610d95230e4ae89170c6d08860ec82208b031604461536791924bba979c1d100ba1a4e34992f2a6cb0ce411053638ab60c340b9536187be00dc1fd535f908e21829aec25307254d6e01b8590a6b3074434a8210a6af1a7494b5355919e4d34107535387c21a442b0841aa6a30a9494942758ee21e9a135c27504d60e4a9a7d25711914cf64ae933ca69b241443d5307a60e22ea9a5c64b0e754d2632c86b8a68f4d0c35c534588324d0e96789208b230f7c33283fa882f0f8420b458f8b1e17242c853418a5a163299fc7770cf2195299ec8bd07f54cbe18f932ea6771a442b4841a905b241441643518d4a01cc215434f869e0dfc1a852c3839e4b0a997c1d1265d4ce6024933780e6026299ac1d1062e08b410892e30d7520f64aa883ca6670054008816ca66300440b7532f8d12019c108532d8906026a185c7b10f6605c2184c30b06ee0c22995c1970bf20eec3fe921903794ca6304841d0b11495603f9254a64f183c3938802a4b70f3492d4175808a024c00d80d882e305d400e8170a52b1ecc94a532583ae013c0fc5323892e13ba385c12902951c1e385863b0e0d4c862f180bd25661bbc98fc263263b259c445c94311154c6e34386b8a633091414c53178cfa080229fc53f0bb54c5605280d4866b0cd41988392a62702f482f5311878a0d22987c12902dd4c3631c863b0e754c2e33a84c50e1548a69148298a61302f461e530792b6231c20c5305828e0c1a981c0a502114c0605280d884471a9c11152af877e4aba4bcc979116b0dcc45c88b4a5ff0c944b988a592b2229297ec33b0b154bee05280d6a5f314bc3c152f7919225264ae8948a5eb076c126802ca5bf017c96f52f3862e0842978c01f0ca94bbe34a841987c21062976c3e100d6106a4a6c93912994bae1678392a5d307643518654a5cf245441552e580da02a2971c91512414b8696788e8a5bf0f8420c8091118e256c41552dd88a610e470852db84960ab296cc739021213ba96bc6550fce1df42ed52d5826a003c435895b101925860e7924f03e120864b0882125a7242430d43f987be0fe2968c3e108294b3e4ad88c6a59b171c2ec84c8a5970c5c67141ed839e07b2964c06f01294b163f392c4a58f0f7c32e844507f14b163bc85daa5870b9432f803f03dd4b0632e84490d7102a612580a90211037e30983cf1011036e06d801301bd4afe2818116a57b17bc1ff84c8a5771f9430587bf100d4ae60cb83b302aa06f295bc6c90a3e1db295ac3c30fca1ea440352b3873e1bbc3f852b18c0e4aaa957c24b05720aca956c5e30dce4882955c7e507862022954c49d0fd2183c396880907021b62953c2bd0ec902760eb80490cf60bf40ff409b813a004404d48138a6a136c2c54811801e204c40852a58fca1ea440385c90f054a8e30e92a18ffe4a7e90b8906a53b242c428c95910a14a6e1e6880aa53319c4365529783b20cdc110487387d221ca94ac3c91009152636782848a7b14f42a485daa527076434e821ea4f30e9c0e6400b8016000493c529185ae0e4a947c5ef09954a363ca87dea5170b3c1a5528983820424011816ea50f256c4905285825205ca405c7e510154a0e29685da926717bc2ed481b92b624ca2c0c81b129d135e26884d70b02176a940c86d124549fe33e8057082149f648288c2a4f707040b68023021121b64ae886c90e715ec232842a903f207c43940ab834202aa150c2a1053a0e4a93cc65d0d7249de92483faa4e717ac24b85150991499626d927290bf499442f52758e1a0aca414c85f1052241c30e527389b20aca938c7e504461a8c353880aa4df1a9c110526d83b2088a935c12d02d949a6094816ca4cf041c159526592de241a931c145027e00b2930c10704960aca92fc5ef0aa1497647b861ca4b71f943078739101149660ec86a9044520d64aa8834925f2554497525792ba22f292ac6a9044123be4b788eea4a7211c484488792c6221a47bd21d121123ce48888f69047208c479525191ee2444454524f91862414438524d874a48f2402c7e51009492e35c9249917a257449152478d9e1c0a4a0c9410e91259644f895912c9491612582aea487484c4b4496d815a1b6c91e494192da25bc49e4825904a2502919c39d2465490690b895ea47f076c0ee8392a47b092c141523b86f20aba42ac825108a045a423c96310a9209e4138846913b258c44e523987d60fb42ed521fa43e1d3291bc1330f0a154a91ac6e904c548ce2f386e90fe148c6167824b07520e4a917c1950bce06a2916c5e70fdd48ae435891592b621d2407c80f122a18da914c7ff12ea22564a18894a44f0a6449e888f92de223a912c1290059488e2968552a4431d243f8921f927e48764b18960a43725bc42f521992ee219e4888866a42f25bc4b65215815a0a0a909c82710b548460ca80b90356045c310c85512c6210a30fc6210b66187a907c49d09d9) (q (ReplayFast.packedGroup 6 0x450aa16d0ef21da40b403280a109564e6e9cd80f2a857430c0bd914ca60f451481b9307227d50a60a08130a72f196c35c5089807a4e5a13ac7cd21120c7c13a5427a84a32840aa8daea84b056c0ab8c92925349241fa483f907e24a2a11c611078e0712862c17903024312a10c04b283f19bc208541d8d121a548ac541b8302455a99bc04b266d50660208590a82f01c404b5271a4e244caa0ac551282717442645411892e1322983c03d272e1a1c983540f80e248d2a06c8eb117d1af643485bc8d77104433c85528c5f1af431786baa81740b42b1903ca813248435954078cea4f5aa02c07312b9500e30981c4a7f3126c05553f780ca4fe49fb926f0d3a087c14480f7107620f492b88cb083218bc3489153208a12ac1fc53f780ca40cc89493f7014203c49cdc83b107a495c465939b07f150063e88556a7ff043481a53fd8a0233d29fdd3e901e14fe603292ef119620f407880a120694fde81984ab22514fd692493b2a7df44fc2559036a7bf21e441e80f0a797495c9b753b38cba1ada9d5c6a108554d36977934d26b14e5e25592c6a6ab00e425583f6a4f749ec977533f830e431a99dc5c90ba213ba99ad26f21114c864b89289a43a48ca925c4ab007a197492592c6a4f7234443e820ea4e344ec1169124a46b0a94908c6a3043d256e2df895a92df24dc38c49638d5210aa4aec69b0855256e2e184ee92b31a2499a4957873a48424aac04d27bd250e34493ca92731a349aa491f873e4c8248ec07524f5246e03a9288923307649384911873e48d2487c3e727dd24160368092920710f49d949018d2e4eaa47fc3e7267d22e61f0933a83e301ac9cb41a9832a06a20dcc197037106fe0cb81be839f073c0f841ef839e07ba0d5c195035506b60ca81ac834b06540d241a7832a069a1fac3df07e90fde1ef83f687fb0f7c1fe41bd832e06f20ddc1970375084e0e8821288370f8420d420f83a2083a1fdc44907f521a645c886890bb22e442e48499172212246cc91111b1239e488890e916f2444473481d916e207241fc8b7107d20de45b8836905f22dc41748ad920a22b240cc9051031233e48288ce91cb250c47248d79286235a441c943110521164a18844913f256444f488192b22202459c9631165205e4b1881691c7258c47148db92de236a093c96f024d22864b788a0859b24e416648fd9272255a458c955116123ae4aa88ea90672574419452b92b614aa457c95b115d20364ad880c8c6f247c31b48fb923a18da476c91b0c6d237e48c86368b7b240c2de48dd91fe16f246dc8fb0b79236648085bc916723f42de452b91da14aa24ac8df092922c646d8494915f236424a48ad91ba12521b9c8b306e522664578372909722c41b94817915a0dca166c8990599049e4258126801f205c0074815902a003a406c80d001d206640c800e903b2074007464b8c961c0a9b6c06526d94fce0379380a6b301ac9ac4345887e0d1298bc1d7262d4be63f392f8a64f1f9499352ef80d64bba961c233258521ce03e8872a5331a7494c4131833e04c23c1c7e70f0509560ed825490071f9440148078fca201a404c7e51011087e0ec821e843b076410e41b5833606d2100c1d7040107fe0eb81fe83f7075c0fd41fd83ae07f210dc1d904351b663f486d888570fa421542db83ba0b6a0fcc1d703f107160ce81c4a45b0e84916441187ce1042937c07b24dd160e3078582a7631a949d8535780f64d5a9bac07726e94aee1e492ba81bf1f9406f525980fe496293fc3e724fd4fc6032806b20ed4fbe2608410a7db00b4323821e882b1a1c1f0934708294fae2968588a7d320e445d533d88924cf29f3c6310e31084634481d125c60842143c07103b20a8c10f428185020de414353e58b8613ca9f1c73f0d654f8605080f287f701041fd53df835e4f760a5802301a90d4623683e90af20d429bec047250f01c404948758d0e21d4943931aa6e719d49b95231878a48c242dc85b06e62444459536380e24a6a43ec8b710f9231e116937c90eb07441f08875118e08449b1841aa7b7156c0b953d9865a0e4a9ebc49709954f563049322a7a71b3c90753d182e64f3e00a8092a79b1a7c3678654a67b010499e92c0a79708b434992e3a5c61ae2937c1d9068e49ba9a1d3430d6d4f262e88592a78f076419c86a704394f1630893b5892e13b294dc1d925350fee1ef865d07f5152e1f093b48a7f152c29f53c383a20a44107533d92460f7c32e933ca7830744108537d83a21a249be53bf854a088a9aac1d126da0a449aa53bd82160242111c07b03b20d1c11153bb8d0e106219bc1d9066d4ee607f802ca76f17a431653b58ac6106a92ac1d9068e495219bc33724a94ece32d931aa6cb1a1c9a2529b8d4e4d92368c6d10bb549de1ef803724ed160e39c929a8aff160c2bf453b8a76176a274c4e90bb54ec61f4807d0b0e10aa48bc7190c6e24d44ae8916a75f17bc2a952a38bf24a8a9d6c3bd06994eae3ab86ca925b257449644f5892e176a278c4f10b9613d29d4c6650f154e9e0db816e9073256c41c493792aa24da9d2c71910fa22dc49d53a3838205ba9d0c04b01294e7e3079238915725bc4558372899f17bc267539d8c0a18b29cdc62f08314e6607592dea72f0c549ac539583b249529c9c04701294e463dc834e8ab3011c2aac5550b8215629c3c0a1270d) (ReplayFast.packedGroup 6 0x1aca14ec275053a18c40308511218a455a288c63100c2001c13a8071271648d404d842d22be44e487990ef21ee144475c463184ea026c8af8631106644ac85a91568c6344fc8a8827500e248d4278827500e248d404d842d22be3ae49c09287008e492c45d88bf107220d447590f520821446341865d0e861acc491925707f6432214ec27500e248d404d842d22be45a414e800700c244e427890f321ee1aa475c8743043e0a24318851109564e04816513984ea01c404d915f27e6512400a804b008e05cc0b78485036e1aa410f828901ea20ec92b9138853b44fc13a8071246a13c414e9151a882451214ec275250e011c03893810d52087c9ca809b08c648d4216915f0d0a3ae414e865d117622fc92b8839106a23ac49190f50d661d0c820513f84ea01c404d915f2892012c24286a9043e44fc41990b5225544fe0389449002a05bc0db828901ee20ec92b8173008e012c9f99139853a4cfc8a2429da4960a7289ac5cf0bb213ba861c6430e013aee03892352702410275cc27500e21aa404d846322be44d49ca821f053a04349c09038853b01c491a91510e860a7475c8ebb218644e41ec833e91d318440e246318d0623a4475881b124a18c289cd0ed22a6159415e8bc2a18744fca248047030e430a053c6d7014e0952318c7190c621aca895d12b22b2120c8ab512b88da11bc8b050b580e210b42369139246a4e048b290b5207943168b3925521e142d63a188c7a11212ac4635087a4921aca83bc7950a9d09d613a913ca06701cc04948cd89524b1a463d40d0a2120ce419846d287120ce8ab8463229909d604d842d22be231c241846f08f620cc83b908120fe41f49f88695206641c42b1841b119a23f40c0907b04ea1f4c8435033a7e65124811802f095622f41fb4833a262026c4638483085a457c031903325de23244659257106620f4475915d216a43d481e804527024fcc00d90f1286643140d780d504ee0fd43319162a1eb0434a1f50b5a2be026c216915d25de232c475883d119220cc92b806308f64d5487a810d216a011c049801b2256411a85ad15f00c6026c21692ef1192495c41988cb107a23ac8ae847b26aa43d4086916d216a05ec86450f5a2be026c216943f21ea011c049801b274e06bc06b80d5094209dc1fa866322e14e9e816818107b640da87ac09b090610b48af916d216a43161ed90c4a16b42d402083f7094212a40ba827721e945b69e7916ca6ab232c475883d119220cc92b806327e6512401780470b224d54086902920860fdc0c387d327dd4d56a1f9046a2db40b49aa90b4a2bb026c23d9154a29f09dc0ba514b85120b02819c09b118e11bc241903327e643bca0d944ca25706bc06a80d704ee44a62f790c7892e131a819c09b118e11bc23d914b0906455c216915f207640cc1ed90ef03024502819c03d00c6074403793a6918f422c8ae9129013610b48af944b090a44ac1f0806522620744a0e92ef20662324468810d24ae21f4463914f207e01149f9938121e6006ca23916b04ee05d406a84a1035e431c020811f07f2204433280e522da084c18a87d52289511e254866307e9231e89892ef11a221f4a0e944727e6231aa23d13125de4b3c49088c924ae0434a0e90390cba1acc28283f4a06740cc8b7543f814200f425580f10186143c0db81a3260f18540e65033885a44ac81992ef11a221f4a0e88c7918e0f6c8a45033a5de234443e88cb107a2324a0e81d100ca0f8403793f3288e50fc07880a1207240cc1ed9306a25710b48ac912b22961a24819944d87b64502a25c47922d150fe92b806303a206dc0b78171261e0474186821301da2044a1f9039008240a2a1fd0890072430a463c0632066231c87653fb81424fec84450338cba08b435c89231242495ca1f908900de4e04819515da1164574898544980de024a8aec3db22b9511e0379381207e028407881b702de4c3c08e90c700722072a22c6750e014576894809b0b2a1214025915d228a024c0379440a2bb026c8948595090a012c049806f22ba4522a21c6590e8a1aca8aed41d085a08b487c831522b950fe0318915259e231c97790eea25344c4894908a865f0cbc0b9542b80ce231a894c3db22514f3e0bd9028a4970feca1f5129a252018c0e8809b08c601cc216915f24964f3c9c0903f288650ac8795443807a4e9e1ef810d01424e9a9e7c22d22914cf646d8852a497453c116913ea253026c231807308da10b48af9381225245848a6924b207944a6039938100c6074489493cf267a43cc81f942b814200f4255942b2716431aa15c3df023e2034a21533d80e61a24960933d1246495c844938b20514f3e9c5942b21d944a6039938100c6074489483df279e40fc08680a1007a4e9e25593a7288722ec1fb53a790722034078811d274d4f3e344865d25824cf41088923061a495c942943ea25301cc9c093cf225205baa20c18121e550fe8449028a87b061c834543b8bd21542a1cc47922954d0e20c8743268550de96792eea68f1a1c20c865d268d50d6020936ea2bb018c9e0887b119e4bbc8ae5433894212a406c827722c540ce81d903320724bbc32e92cf12424c6a925c689249544a60b981b7061a44a29efc65d042144a68a791292072018c34493c1021a02849ef5431892e4af29f4c0f327d20fdaa17c1792191431686290c102f6))) (q (ReplayFast.packedGroup 6 0x486c1dd948f037e1c3407084f6a79318249e484f6a95f14b4304841d0b424ca42c594ad8f2e053499554ab8a2e4de2a54c39d017206aaa53c497099947268e4900d086a476a897c42709e13f6e7ed916b045e44baa52c609084e13da15ac7b10c16201a158c2b507020ac2993c7b1264d4ace2ee943d2565528e39483cd101152864b987fca93f223c149549d8d4e0872a4dc245123d526629a8130a92f01dc10d5495a72a13c2a49d3b112c60d2aa48c711291f0eec30087fea91b127c055548b815a0972a44c67703f9513e099944ea69719149a554878bc61fc293ac0e124e9225e44b8298a90b183c9555483a27a46a4a40c67703f551fe3d98806912f219c44b547d840a0a4aa3dc37105dd51e638887faa8df1ba41cf9233017251baa3bc88d242606b2a3ac24504c551ce37785e30fe551c62f192b2a8df4c741334429885213c2a36c70d0ffd4c4610a9310a8d7206447d54698df61bd432a53e7a7ce15baa33c7110ffd51961678306a8c71e5c0a6834ea4a3494419254618aa6174426548b7916e12c24b2c39b12ca1fbaa2fc8a510c55176351821ca8b7485c3ff5459844e45daa2bc67703fd51561d085e728a71b6c3f854518a5a162aa27c785060d51361028322a8970dfc18354478e222502a20c505255950fe44a88a6a87b25a44738616928325043ff5439a63a097a425c2c5040a212ca19c89505294fde3d182c527ed50b61dd87fd283b48640df541b827606a24b2c96505e150363868d6501c24abaa05c52d0a9d50161c0827ea7ff16e425a53f792f220029fac7a30ff94fc60ad8324a7df0b14455426585c609929f4d3e90965213e427818aa7d3239442c53e791e625da9e7c7970ff922de45b8968a77b19ec0fd53a792ce239425a484f908e213a9cdc05303f14e260a6879706994e1e33881faa70b07ec0fc86390022087a95fc0bd01d606fc95f9371908a21929b4c04903f94d562379404a68719bc9b4524f808645649278590a44b01d4912533f8d2a083a095c12b05b514ee03b853aa52f141494b53358eaa1b2a973c67d08e2243a20bc077082d4b7e455889b05e14b4602781fca52f22f41fc516180a6458292ac669117d1dee1c9877b05b5492e03d9296a423014c33d830103fd45b6478856a8c7718ec12a839280b700c402d93bc8aef0bf40ff45758aee15d42ed481f809a06bc38582dd103e4dba41cc2911071459e1368392a2cb117448751638d064d0a487c051121d237647288dc89d3139427451618ce2457617d81fea2b30b9c8ac515b8cd20fe289bc68f0062042c89b51598cce07ba8abc435083145463469150a2a71d8423986caa2a300c408892de8933126436c514d8d361b2a89fc2cf069920aea1b882aa2731a3c02e810f226f0a4404892e7041d41fe03d907ea2571aa410f480d901a20c406250f787f2492435b50f580ce0c549e050f3886601a49a350ef8cf607fa876c043086607bc940931a9d733ae449150c9859e0f141a650c58b7e163285ac67103f942162969370a10717bc9eb481f918a207c0f75081a4821ffa0f6c66903da493c9b7507f8d3a19c4110821f03fe48c40fe507d8cfa07fa838c381050541164bc87faa08720d440a504188fe026a81fc7610d9540f60258475012d40ee33e81fca07309c40fe502d809207e2814c60926f13aee30485889d7321b40f749378092024a465c5f3218d22fe021936e90731a24117820e8a97228c1924541a822125c2df84ec8a770aa4351926c882f0aa490843f7805a057c0844275a7ea4222079c3c70699001e2a0853a8007026c13a800301e641fc038800720e211b48408093008e05ec834400788da0cdc83d8071000e4202079c00304ea01c404d842d22be024c017804b008a41f481184ab20f248d4842868d082e420c241908107ee22ec96792d101e6158499a9070882f1a343a1829d8cba421c84440f380d2152a003d38b2879000e13a8071013610b48af829d08de1a7423d821f05124e04001810d27fe024c81d90391d7600bc346936d1192232c92b893707ee4dbc28293e6800709d414e807127021a7410f8289013611ec2378483085a457c8208065000e20e4001903d014212ac01e939a800701c434e821f05124e0441c8065117e502c81684171192232c92b883d01e6000c2c8904303021f4c81b48bf80ca028401e80f3285a20f42b188cb082d20e60328eb910724e1420b4007a08201948af8275053a01c49c0869d043e0a2404d847b090610b49ab926f207e4d44003903d22ce02843489388800f019485a88bf261e06dc00393f7107a00f44659353208922fe45f9037030e40a245fc065117d42d60329039270e454a820c275053a026c237807109e24d4489b503f81360a7423784f09d7345342b190ec91d70ef41ee48c78c3622cc48448bf814200f425593e8853b44f414e841304ea01c491a84f090671a9c10f429d81360a742368595225620cc13a842d22be44dc03892352702456c81d8743021a231a14ec29d227920e6876903900c24f8207bc2530ca903d62e485d109e5001e07b800701e90a761ed829c8c6304c4016429d84ea01c48af829d021a18c49c0903c8c63457c14e810d0c6209d48af810d00e24e048168181206d18c613a80712716026c216915f27e63aec81d903f20521a0c3a18eb907f6197484345119246) (q (ReplayFast.packedGroup 6 0x17fc0ab81bcaa7b166430f523b857a48ec1ee553b8bf6187495189070e1a486c95780e1037d54e630d9537a53e1ff2a9ac613079e201aa98c72701bd54be2f381aaaa431ccc3d78802aa3f1bf41415509892e145426555058a0a045aa81c155037154060d594f190ba25ac3f854e18a3a18b2a6dc5ad0c594ea69d484f2a8071cb432a53e3905206fa9efc51727ad4f2e05d81aaa7534c0c03c84eca6d70f343948804a6a31ebc9b5532d879e184c06f88070e424daa978c3cf28054b36187829284f7013c13d82008653197493b931a864f0ca41b583268e2f1b3438b5255a4ae495293dc65927c513d69aa860908de50842f7852d09e949762f784972109458e11693dea0f301bc9424f6da0f242341138fa89ecf0ee414c4f1985d607ba78ac06b22c53bf602193ca9df3144c9914ef3897e1c02776c06d09dd3b660358ed8927301ac49c4a39833e068451b8a3900593b7601092f09db31a5493d4ecf82760692760c4e12a113afe32e83f89d7b1174a784e8b88ba37ea728d25d0fe137ee25f927e8b4b16947854901809e24022d2cf8b1bf616947288ebd0cd609cc3ae8e8b0c87190c3814e8b84e65434732804f0eba544c3838513259939467288ecf1d163db42d28ebf1d8208c40bf95051e3d3b3e34e9235054a008403d950104393afe335869d2a1a09cc00881fb26a208841b095031ed939462e7870d1ca2536c2ec8ebf1d93119c2794ebfa9b617642e7870d09ed16962d28e269d6f014ca864e7b8fa6154a732c0572a1937ee6fd8f8a9c3325343c54dfb87b616946fd8e159c2a399475f4e159c1639ec70c4dfb8b4a3a2ca8680531d6e382c6fd81871c293ade75b8f6703123c6275bc2371cda061478a4e8b8b4a0dec1c494e307b63adc33b950d04e6014c0fd83070fa23814a908ec89c0b3a2c70c8e05045a382a764c5d929c63adca8680110b9e54ba75bc3db29c616942ec85cf1c0654847648e0b1cf63adc70c4ec9a9c616941ed8e032a4217642e78ec91d6e3afa764d4e30b4a0f6c70195210bb2173c7328eb79ca211ac2774e039d6e380c70282251c153af676182271dd116062c093a89d173a2c75e4eb79d6e08c41158eb29d6f3b3c1138eb69d7f3c6411a8eb69ccb08dc7324ebd9e3208bc7674e8b846e08ac76e4e7b846608dc7014e659c3208c475f4e518eba1a74a8949018cee09ec0fe45a59ca224040379531033e066c2e785c7033a3c2c0b79533013607342d2862d2a6a49bc73d4901aa6224040238efd12024cb404d819b033e011c0a585c70baa11ec83b4e518336173c2e3819d0136073424084830c592406732932d120211eca704901aa623af4a9b866b0bb2173ca0b809700da01cc72889011d91394674585cf0baa162ca98838907060d241c683151db20ab477c8ef31ca2158c7768ba69db319ac2ec85cf1203240427b4e8b9d0e089474595331d093af6a98951f1db23af4a9bce8f1cda05ec78a4ed9aa3e3c2c3ae866b0336173c2e3819d0d3a1b2c240862d03993af60248ed91d7a06047424ed9844a3b64743551f808a3c2c3ae804b0bb2171ca718483099253fa732d5312a6e01247328e7b9cf63c6475f82251db939ee73d8233045a3aca73dceb704523b3a732cf0b281e39ec7328e8f1cda05eca8f8f149ccb3c2ca07804904663994a8f81871d7939ee74f8e7b02f23c62a8fd4e32a3d54dea988efdaa6e3c6477e95331d7e08949438edcaa6f3c2ca9895332a6e08cc11492871d9d54de75b822d250e3acaa9ac5cf0baa026c234847f0b1154ce024950ca29b1d74335914caa630f6c785551980da5462a86c27329113b66a868ed8a9b701dc15194da8aef19ec2bb4a5f8fae0c1a4e4c9c90172297aa97d23509e554b62ec819b0b8e068406d80d500a2131aa95c0e109dd54861518077246a5482a94c2270121549e2bb81ff05f6154aa92c601037d548e32c822f0d6d54862ec85cf225613b2a8fc5d90b9e026ca8ec46d09d9546e2f383a10fe144ae03f912aaa3301cc277551786ca0f728a8c43b22a154560cd819d0399540636786a307060e24335950125d21eb41a655138cd61b2aa88c7b10b11543e63e81551ac154360bd8e669ddb3b247458383071206747768349062a325ca75c0eb1ac119d633a804b08ea53aaa85d38b060d54261578108aa0f2ebc5a180c116f154169ab8ea4aa030764a80550383123c7aa16c6012859540633583890baa1b3c32a87d30f9a1e0aa7fc66b21861b2aa7ec0530aad53ee1b08306a9f3015438554f780be106aa7ac6cf25d153ce1f383e9091553c633a94eaa9df1a1435c54ed8cea11c4a75c4bf082153a63218708a9cf1cfc35a54dfa9be21c2a72c04b008e1542a71c19b033a18ac0e654e18b8e17542a854b38bf652caa6fd27d07f94e969d2820ea9bb0fa427b54db8342067408454d9818206aaa6bc6f30df21952a6ac3ed07d2162aa69c6750ce6153aa68c60d0f7205a42c646d58fd21b542ed54cf8bc2506a0a4c1490f2a1552a66c16102ce00b2a65c5f9032a178445954c98a5a16842a854c787ce0fac26354c58112046aa61c5e1295153062f094a924a6186aa5fc5e12952494c30e54bd90be187aa5dc61f022e21264248912a973023408d44238d82108c24254b7819e06d2a5ac5d10b961632a59c1bf04cf217c30d426184ce0da413054b1a42e) (ReplayFast.packedGroup 6 0x3452b3ad3cb295234f2933c72b24cd59ce82a810b213959c69af95c2851b0a343fd566f859e48c41e287e92af559b63ca8308acd71a7c3e15579875255e4181566982163feab33d5b723015996364848ca65b037c38d932c88531cdc01693b90851598e12995deac4f13fca5c46d7a14e525c8c0425587264bc436b82549233589c6684735879a1cd415786a72b5514ee48c853b2b5558d63939634acc31bf413f565f840a31faac5c5170bde562ab2eccd101d63172b2dcc6f196e55f45ed56599b8a55f46155657883a13c2b2ad21903794e26aac938903795946308872b2ca1594e2e085d10999594608394aaabbb0774aee564f8576092c1e6872926d657543539244ac9b341ca438cfaa4eb523c93a9524abc31ce4af0564b81c223a2b24c7e9049e0e4ab23c3a903ea1e4c18256458c1252aaae1c6012b8516ee2dd8294ac87352cac38c4aac8301b404b55f58f6657d2b1fccb7122231bab19c3ab110e205cab982c32c663792b1ecd152afa3042b1dc6e9048a097ab1ccd492b0e3122affd5ff1b01576606995d8ac6f07d43c98308ac6b183c4045633860617cc0ef948b0369215642a8864ac63045c413888cac5f1b6c3f9562d98de561c5ed562b9a2a561c6085615ac2a34b2afec1032bf958a63c286db0fd94aa69549350ac4f3174acd8d00ac4b090c13f56238bce1fc2b10c2c311550a361b8828d0645587e1db81bea77304149dc41018bce0e84b0c81a881f7040407d54b7828652dab0ec35b040a586e849949722e5566e07583b72b355866921922cac2f222c42c5615ab0e30aab09cc2b279636e2b08d30300224c0212ac0fd04a9583e6bd93f11ac558361ff94c88b031dc42c0560b8be248e2b04c07b043d581e4478852827b04f40a1802cac0b17bcad9560387fe133ab00c30920761552982c3ab26091b6636c8654abff03ac65b55fd81fa00b248cc223123201dc97847258b521c92afdc203251514ee29d891900f60712afcc5f32b2d57de1218392abeb183c40355f3870e0de41c680f6abe30e1c1bc830481f703ec01654dd87d65372af7cdbf02ae3262af6c2d30f0516062c09418abd70c14183805303f957a653a8a790ca9579e5938b2b0ca957963748d3ca54b0b4c3c792a4abc7178c2f38c3cabc30f34ad5824b020e553493782b6abbf127436c55dd85a200b2aedc7930fb5563e2f783ff2b1e153aa78c39f0bce53c4ac355d98be606d23dec85103211eee3de87baabaf17bc26355d5855e5734159552d8b8e1764a9684caaba7014424740f7a47e03dc1c955d1809e42d2053c0a7099d573e03b929aab9b01dc11055cb835e0a02ae4c7850fd9571e1698392ab8b178c58155c381d606faae0c5f1036956be1d495aeab7f33ec9e58beeab7b2484967936c8efb1df432a55bb81c2053447455b980da4bc2adbc071043556d60869054ab670ffc26355b18b425142ad7c27f05eb0bd41c955ad8a26562aad5c613079e202aad4c78b129a23b2ad3c1470369569639a86548f771eec32a55a38a2646d2ab9c6ef2ae512661278498ab43144c267559f82661e14ac0c5af2b01567691681330f0a1552acdc5ff037d566628992bcab2f144c9eb5595875a034c141559381a6420aa81c0eb2a0540e60279038ab2305742ff81bca43f1b9c282921f290d563e2e884c6ab1b0ea40a380d30369521e3739486ab1702b49eb55898b5e051cac055878bce52a2ac2c7950d9255faac1c4010cfd56061ff8554aaff16bc3f1555b8756556aabed2330bce490ca54557b8caa55d410b834aaaf30e1c14255778dd246a2369c7e90da60e4aabac7ad0f6e1952ab9c0bd04c555c638e87230ca903ce16780f2aadf146c3b5556d8c1213caab5c0bd29891c9620e858e8e3f1c7c3928654a57f0edc95f54478772511a94bc50b252d4fee08693faaabf17c4aaf55418c0a550291dc3bf24750ca621983289e2b10e478a55238d12548a876c66921d909d62228274a26f018c89b51638892458a9a3c433268d556e3ca955aa8cf0ee4a33554b8be2552aa03c497280d49ee341927a9e33196ca7746678cce3c628abc05f22ad506e1cc941aa2a719bc8a953a380ea4e8a41cc05d107107b602181ec865f04b419741278332049a295c3e50a550b360ea82cc91630f8c458449587c61252456c3e3115922be1f188aeaad30e74a6c55598c0255629fac3b527e9554e3029552aa8b1814aa2552f874254baa90c60f2a4154262f59508a2b7010c8ad533f80d64cfa9a1c69b2685559e225935aaacb01bc9875473873e51ca45cc06911715536308954c84f719dc13d503b80ae40eaa10c47b2841258e03f8962a62f015c98b53cd87864aac9e68806aac70eec90d92170c0255640de8797029a1632ab0c5dd0a021872a3dd47b04b953662f294d8a6e749fc9b9827caabf240433b81ff2abb05140da555b859e051ca7d555987761ff2a27c3a10bce211c90e81a9289e48b29fac5fd27e9555e3d687b729ad555630383c9100d554e24b851509e555462f585210c59553e300921b242e06f418c87fca79717949e5554d8796041c0e25105a34205fc882554b828e1e542a95407a80e1322aa4c5f70bc2186aaa3c72901bd38fe7208e3f0bb5508e0b49422aa8b17ac28a862c8b77485c3ff87fb0b760c6c4555543837e4dc408c55418a3a13cc2e1862caa7f)))) (q (q (ReplayFast.packedGroup 6 0x3faaaf8c79506094a9624b84f6a41b175c27b509b9f52586c11b909a810f0ea404383dca11b59f4037816ca08b0a2c192501f9fbe423408590489c2b424c48e9102861f0c3c8224919883a213e30484ec84d70e1c13e4143acde3f9a043c3db010e076442782cf1232050c1a686a7043e008403b807104d60b3c1d48e150f8a59241828271203e3972135c2cf075209acb248e15859e5b8a135ce1504e209ac80fce270216392a0a1d01f010e213c48c82cf075201ec949821f0c8e5b9c0e6819b028642bc1c982692cfa4bd2857cf291f0608dc714501f909e0b3c04389192dce06741d490af02ca4a4c80f50af833a0b3c1d4834d0d4e087c03b81c50b9a0e4c13487952be1407e0448ffb203638a4119839304d23f72527c6a700ee087a48cc2cf04060afc1d48cd11a0e293cb2e8c5d076e1e8468487e525762464432889505360a4c38682432da24aaa527c2bf1a0e080c1d481c717de293c684953501be49bc20b92f0949f0b3c1dc8711289e25c44489467053617f407094231a01213e043912b057e0874a2e949d2b6e086ca4b869d00f6213c8578805149e4f2480f4a4f84d6293caff80eb19724f243888cb10f464832857c8050f35213eb72808684d73eb48578237214d021e04392a5109e09aab34d66920b1213e167834b06921eb43dc87b7059e591c1d4967f039a066cb248edd02de213c015957484d74a941678349029a021c15f83a919a2341cb2e8c5d076e06e443087a11a121f94a278bef033609aab78d0a72ddf56fc7fd56ed86b608148c055bf80da56fc04956e180da025cadfc01302114a9604382bf254a5b841d487e5039a066c91f82b502e25bb456d95beaddb592c1028c7f06b6055488756e1857e021c952906fa55241bc63f80892d6b0d6c0aa910f2d463fea837d06f2c954aa65278d62a54b1e6c0e68147254a294452a92a8ab7f4a9486581472c6d54863869484a85f54bc3108112a80718041dd910f037a0c5c43389772ab14aa6b1b90cb8c1e5484a018808a0df0814527501f9ac635ec6c18c7f166717fc1dd93f502ba5952527cdc51932371c3d0c3b72d711e6e6688d0719d2317468483b12d71021e0ce8087059e0d240b481c7059e0d24b3f834b0f2e0ea4b2496db2c8e1e6c42795750f422a5a427d23f011238a23d0cb33163227ac1dc85fd2dc11e6e52a8a512ae9021e0438cd10112358c668835b1ff64604b77942f221e01b40ad81c50c1a35ea36bc3a1109e48ba188c3a1034656fc921964c810f1b5c15f81c7010e30ac6748089033a0ea41888fcf1fce3fec7148179044a3eec7ee82690b6f0bdc1c9432b8a160462188c3a119d202246e281c11fce3eb47fd8291045a089480f901b243e3f7434b8db903ea09c43658fa30a26043480840878dae049c043428b9142214a093c0892dbd021e0e382bf1a0e5bb40e0814d17de179c1d0819514a6293c5288a5507621e54b5a906f026648bc429885d242e25ac3f886db0dba1b9486580e501d20a2c684871128ce1fec2db87a1062e1e6c18881271fce23ec0438818851722841d8953525521e5cb2382c311560a2c19550cb9f5a022c0c48cf30b5e42aa837ca5114aa0ea4b1b8309060e09cc161906f2552342438890451fce060c865504587620c5c1459044a5534aa4a9a506f9f5a060c83756b59ff64604853808b021e0a44b5a8cf2addb5bb4b788fe702fa4402b78c3151f9e022c0c48cf30b5e4462b76cffb221e022c0ad817f19e634042d491b6ad6b46d4956851319f51b5e36b809b2dda59fc037944905a25ad40b956ed91d201b49c5942f219646040bc9100a85f026c049938b03e65bb4112942f21f15bb688790dd02f616bc8db564b86b6460236bd6ef2c965bbc67496ed22021b5c848817900da4e2c86556ef80de5bbca2456edadda01b404996efa7161e540f98308addb429c18a9074acff0ea4037967f01255bae8c08fe7046244c2b74d2132a5d5b9e1d492872cff07ccb3f56e58436525c03d88e8adc7591caba56e18ffa513c4b84143875207cc0a18302adbf08141ad8fe0adbb46dc88c817d202d5b6e16787b306955b663868808adaf01bc0b947358e6a492cae692f0adab0d2c3cb8800ada701ec91a56d18b9e0e4ab67c07501515b364bb88672d21486612582ad248a038438692192a495b2e070872b05655b26a2e949d10095b1e037806d03894f4603793d0accf599c7fd56c5a0a63fb40859098ad870ea41ee56c18036035ab5fc107255d207e021881ead7b1654b5dc7950fc55ae638895c324334864a4756b791422132b5ac04b0b520522b59c7b32a695ac66838d811b8a5abe04496ad840a5aae7f895b722f15aa60448ff0ad4f17f4a3356a58db6132aac6c5f32b195a8e9999448ad430aec12592678796499ab4fc7b92d3b05a41a6569b82aa0c92b4cc1132d2f02b4ad3426b84d6569e2f895a6ad2b01b447455b1883a56c2b49c5a32d0d5a4630092b8ad1f178c25687f0a813203ca04568da7ea3404aa5c5a30a5a552ab45d33b0b155a261618302ad0f527492c821b00f6163ab42c089011633cab37cfdd0452406a918c2cf2c8e48c43f3966ead07056c3d18326a8c317bca30568185260dc4190567f808e0c0a29dc613079e14eab3ec2d102520c0ab3dc51b0135202e3df880aacf3222c43248978e22225ab3bcc6f2b86) (q (ReplayFast.packedGroup 6 0xef418283071d6e0f728d7c0a7038e1e540438d1518de0edc6a5967710ce25dc43188a510ca225430080eb014e0eacb2d8cc3015a0224b4095431a5a13e416783052bd640ec32b8671099e1d8c69e870d095a12ac27f829b100246bc8e9820712855d5604496850a3e33eaba0ccfb2d0236e2b44d5c32a06371ab40c155040a0d6cb40565bae5231bc6a58cc301d659dc04493710225583e1ee95f787820732adbd5f72ea9247eb0b82628db3080c1a545bb8cee491a053c6d91822021c05385bb07865d622ddcc0118921ba41cf82451896596c1dc8711078216ec14c8891112a48744ba97410fe116ee388839f048a03842dd9217024e5a9c615973d188516ee3748885127a5a22093c3b9111e16ea053d665039a0f040ce86d91822312c1dc83a3010e30041cf82450f2a583cadb82cf060a0c1c48f8c3d0c22145c1ee81271cbe52ac1c9903b1d6e029abafc1692df55d3e05686db251d56de6088c4b07720e7c1228c2b1822049c5f7808906b608147d595b7211d583e0e683c10db20e8c6088087180209144f589e70f2a038430888e92e9e0b3c0b2815f060a0c1c029891f187a52acb07875307b95d3e36c8c1118565d3c5f750838db6083628b908284170834105946aaebb01d40b65755873a0c1418381df02665d52146c3b1242e228414688aaaeb702e4122825cad3b35246a583b90e225a9c3fd969d1a851b6636c81cd0782021cbacc3a32eaf0b041ee57538b46488aba8d25d1a851b6636c83a30f2a021c0e683c12ea20b3c18283072bd6077c09986c50fc61654ba9839d01720914baad73103495d4e0438cc3074248bc044885710a206340a68a4f11d15d461d186d9039a0f043ca819507425d4405c82452b0e214c42c888b04ba077c18282c3115658d4b9d5751810e330c696974f81125d361ad82052ccd583eafe960ead3b1e5cb4e560f805a126c2f786110a2e508c27796e3098e0ffca495315a9564f5c263805126291b66043963d010e58ac42b885110b2222c42288531142345405c839f152e2a4c1d187952e9a0b0c1bf838705a60b3c1ee8d63039a334404494c506b650bc27c80e10db204cc18481df04ba5d3c1b682b52a6a1e5cb0746d983261b5c2ca814d0fc6071436285cb0db15d3eb15885911065c8412086db0d5a1d8c3f187db0d3e1f0c2be860d03895d3604383a30f2a0c1418381df2c56216444588451a2a0e7c0e6951507820f74b92825d19a240ec75b8243298a0e4c27c85c50bae131aba5c7b3069958f6b1e8d80ae93022466857478fca48fcba157458a16046aba1c7930f1e432ab44c9111d9b04343a4412787820e8c0e08a4f17de30aca4b820506b6049c1498ecd00da024c9c58891102e0124b4457418b661ffaa39c39f28e64c74ab9573f8c2252aab9ec60d02d20712b9dc3b10772371ab6cc3b72436223c0df82990bea5b629d6c2cf27595ce69098976acb75cd4b94965b2e72312c3d08c48ae73091405c958710a6216490d888b2b8624446f857378dd21fb2b9acd4b18de1e846a45619ac32561ab99c3c307b95cc6b0b825ca59b21844328817112a4b32b2cd6591a595cbe1199176adcf2174b73572d817250ba527c2cf2df6293c1a6572bae52330c5f78d0918ba59c6b389586ae530edc1dc8cb8accb0f0cb1a4fe389f2146c08b8119011a34dc05c8c349fc3146cb3246d98eba1d5c35f86d89fa33f847e882331fc55c9e0ca885aae4b3454b9086ef1ae95c8e2e985c50aa15c866088d152c565c7e05c885911160982b8ec8530772486cae1571b90b202e4122971991160972b8bd2ef23655c563099238ae271a9c3ed57098c42046ab60d30300224beaa2cd381008a5b0289dd709227651647f75709ae1208bc11a9124924b24bc492571180da01c4156570f82163fa2b86c08904715016a0283dcad2b5124b4a8092ae173fc48bc822722795c267e982291fbd5c1e1dc96b918b95a66351873a8f77183c40488070e5a1eea7e6c0bb034d3b2676484f6810f021c1df8fccacfb0e849e5556f8d9255bab09c70d291d426e3de88629f9b021c1e18fcca1230e84917506f8d7e1f827e6c08707a2021c1de906f24b2080cb83821d28ba5274a4b821b2b6e1a7403d83bd07823f346b18ce9193203ac84d4fcd9f9a597462e815520e93f36848909b01d64f2465c8cb101123f32848cc7f2cfa3342837d06f2e0e021c1e083bd075e0e041d490911ac632646e380eb2b8621844328847108a500c67483a901125a62a01cc2b074254bca019612acff1bf4b25c5170ed157b629987ab0f1e57b2a8fd4692bbe1952a01c0ad2a3d424604383c1077a4244b25808707820dfc1028c7f06b602240aa910f2cfe3fea848d65d18ba3424a168155280624748488317214d500ea019100a0df021c1e083bd20de1e6ab83c3d3010d3f363d1815b1f995c161ad919aae075124714565587761804b2a948eae031ce42c186a72ba95bfe044835b1fe55bf6b488c5c810f0d9404356c38866400a043c08705725b0a90cc3bb24315bee1678348ab7301bcadc408786ca021ab7cc50509695ba605696e8adef486cb4855018742179ca8056f5840a3f7ab79c17b1f755b9e4b587f2ace759cc7f856e3abfa23a2812cfa9204a044484b56d18b7e170c27b567d81120d6c0aa8fc0acdf382477782371dfd586e7d48f9d021a) (ReplayFast.packedGroup 6 0x29c15e9775039a0efc1d19515010e42346748dc50dd20a7c04d8db1203a1ac480d866b0c86544a14fcce9053e3fec80e8707258a144ca868fdd044a3f9c15282a329290a7e56d8ad724b64f5496285130126006c00e806d00e610a499184f10c120a7c398949f0caa1f0c36395daa7ab1c1cbbb8db8a11b5a7c1ed80a7057a5dd40e683a3010e5a3462e8cb706b61ba47fd91bd01361c1ca9992c50a264234049910f00da01cc9ea976ead1b029c92d81cd2ef23424b48886712ee5a32bbcd69f07b65ad2bbbc0bd02ea419abbac08718de34b4b5a8cc2aee719c43368308aee31074b45423d840608f2b45c6092d1555de38395771bc95dae083976aaedf056c0aa8cb0aedb04cc0da576b8e560ac29b8d37103715da6a4a82b0aecf2144431569f86ca5a7abb2c3ff24bd5d8e0b29310aec319cc38157138d7e5c4abacc25129195d560ed81d9055d5d366848a4f18b95d1e24e9084ae870e7c3748911263a1fb2ba0d1992266096c82757398756569c825c14720955cdea2f8320a83b523c1dd860128395cd6181889103f95c1633b8702adf71e8c400569f814e5a5e1d1963f877e0f72abdd7390ffd1e3e16787930f1e55ea9aec7e926b958ce39887370ca958761c5925cac3714b42d095fb8bde0ffc2a755c9a4ba1c1aae3c6392ba9057e0b2815f0059540e083954d28fe01ec15654b78bde5d4a18ec3b50c02556418e81bca93f1f9cae350b3a166330aa3fc2b3055a1a8c11052838bde4a0a92ad25512454c269848c01017634f2a39c08917dd4fee9c08045003603529d6c089198541460448ce8a04b586c812810b021e4142984c0b926114e2692e8d00a5a3066416588aaa58b17cc1d594b6a48f026c7f851af908e52a2053c365014d42ceb0c8beea16314d42ed50a5a436223c0dc8293029a428e1018348a0e7218c832c851031d2c1e1e3969e96072c0c583802ca0af1e54982504b91224b441814ecd92be1fc2527c6010776293a70ad471263a5d8a527d21b242e4e2244bc3c928fd2246181867b060d1ef63cb85928f3701f40b94747949e570a369d557069d049e182839303be090c12f40a7810e1ef405383ab024e0f0cbab45b381d61b4a093c087014e0eac0e387bd209616cc1cf8747048a1e6c65b8cb90e222244093888520ad049eb949217111e049c3fd829525521e5cafd48918e2209141cf837f077a0c1464c81df024e2214b1d479b814e0eac0e387bd010e1e6a3a3c087014e0eac0e387bd0f3631fa2d9c0a70756071c3de85b30786225c0cd87e5247e1e14043839f1c2a0914a398ecd196e548465586e90be61d1c832889105320a5c1d8820319324aecb7d891b216242cc3399246a0cb0eac4439057ad2e58fa3a3ca232a4232dc1e1878501d2183c24b92ab100e4b143f6869f0e5a259c32a88ff1116209433991d72c7e1d1c9fd87489d9b09141cf83c30f0a03acb6c895f2e6e09141db8197073e3b3443081472c653b361db95032b36371495d8dea9c2b029c1d583c3152e066cba3489783360eac1e187e5247e021c53c97428b671ef405381c7010e412c2d98c7f196e32e41229729073e1ba438895c912be259c447888b104a0a64766963e8b67021c05381c70f7a412c3c290571c2a16ca369c8972b8516ce0759729010e412c1228785014e0eac0cd86d3059e16cc4308865243a2254149820306961e5c832942d1be141961cf87852e6d16ce1cf80eb048a570c0df81b91be216cc0a686e92df61fcc101949f12bd1b4e825839f01d65ca412281972d124aa4430886502aa4b3440b889505860a4c18d90650ce61b4c3815065848a5ca414c870d0f0a51cc887891d20e6429485181710dd218242c392a51bc938560e39729077a5a240758245032e0e7c9548155259a0f4c70a50579b0636041cf860107761ba43f6895f2436485cb4881bd2ab2358c0a6879727591e6e16083dd077a1e6c66897051ac51e6e075879b2c3a4aa2825d7351a291ef6b3287bc949f219c1b947bd8f2a293c3de80a70756071c63f808718ba3e8404482cf2e811ef605383ab038e1e548d78a4f032e021c7d082c306fe0b3c1ee875d0f7a0914b94968910c20e7c40b47bd814e360c6688d6301125d640aa835b0fc6218c2ca87bc9f430c1433b95ea949f46bc3ca8a4f014e0eac0e3808718ba0224ba682cf060a0c1caf58053035e06c43388fa127be32aa7d0c0bd0dde419482b8fa1045a4a1c825574d98ba022463f9741ae9a3262527d76101d6029c1d581c72e5246bc1228795010e5d94527886110ca218c4228895114a0a643869741059e0c14af586710ec613e408b8119017a5d52ba0c88701d609140cb80a70756021c1cf9573102e5d041618305060e40ec0d784cf09f2147cb428118949f03acae181b92d1234240a682cf01125bec527834d0d4e087c0388facaecb5d8407580a70756071cb9491af048a1e54043837f077a0c14af596890ce2219444a82990e1a0f4c3b257618f2a46bc6c180a707563344044975910c22194431888711062144bb082cf060a0c1c0ef81af03625d8c9ef8d74aec702f43778260aec3358c0aa835b03160644099859506121f8c0ef86ad04815d66b488d63059e4c12b2dc86310a2062a8d7d665010e029c3ca8d150756071c63783b701d6352cb3b886510c6225445291af076e330cb408d2d059e))) (q (ReplayFast.packedGroup 6 0x7844f589e70c225d6c4428889111a485c44788511102209c12082390d5a080cbd681131fc63d9c984870d29561d8c0e086d2af5b0ee407082912e7a23a4621814d0bfa064440085952f571e5c3f0575b9802097412f80ad21064c22b3bd6350742086c04396772f3e2164445975b2e4a0d74b8d575b810e34541ae96d583c202e4a3c5677874206540438d571a4236a4ac38245011218441dc885310b25cb490b88ab1116038416195732e7a23a46cd8da102ca52ac2fe92350e1a5b52b38d6351895590e36d84ceac07147cb01562faeca174495e562baf52021cb158c1f18020784a39835d2c5b3fa48169132ac5758acbd4821b077a0f741bb821b23360d7458383a1010e355c69080b92b0e091404488592e5a211444580e1298a098cab984f90db6366c30888e9256e4c8c0b29492ac57466cbd4821b077a0f741bb96352ce258acb94962d2e52352cb218cb9048a214c07590a4ac5b0e842f396772c5a48bca9796752b860ba405688610bde4874b1793deacef214c42c921b111659dcb92c1e12eb558aeb388a93152e58ac6c18c7f1a2a157442983bb0c02078436d921b2e4a06f428b814d0ed21db41a6871d0d8a55d2bd4c21b2f4f0ef41d283dcaf0b1bf4106420b8f0e1e24105421baf0a2fbc10d83a507b2330c05c8ce9010e33741ac813b2f4b413c4aa90ccaf47102433f55a58f221e34ad257a1adca4332bcfc5e728355e7634e95ccaf3748bc8a482eb24595e663c887e2af0b086c1ec978523355e4ea0d885310ae2174455889f12d6090cbc9496d8742179c423921d12d94fc61df93f0a4eb0eec93a519998020784374913329024662bcbc04702955e5642b885d113e25acbc9c2ed0fe2077c36d827ea7e3092c9f85701acfa490ca435591876656429f8d7010e7249124b6d52f12da1fc210dc21b27e20efcb1f83dd05720a7c6615791a4b634229f8c21b19d233441d8972717de179c0438cdd058a5e440e6819d07820f7415f941b10a6485c45097931a1254d415a879727e23402bc9c3111e524fd49c457918436021cbc3ccdd06b233a2b8fc24b0796540aa3cd059264a452210dc21b077e0f7415c963f2c2a51e485982c5010e5c7ca39978b2e4340b47fd571f810e5c6c0f09402ae374eb4bc354038736500cac350b3810e42caa3cd4792c2b021c6c58c2b1b8a34b4b0a86e903c25c7aa3cc08706ae42ce60f8d212afa369a2aec0870aba355a83ec05720f9086e043821b2166362c6968d632c2a30ac1cd971aa80704ec2afc857113e0bb22aecd1503c25c8210dc21b010e42cc6c58d63185606542f39403057e0f4c0e6978120a204eca0d86d710a6216442b814d242e211442881930b2a1f743cb947925e20ad40708dbf285e04642af859b0aba02b405d84f91b62236c6dc8491257951e66e28dc72e7651e2bc7d5b927155e36423921d245e0ba491654039ac60f741c083af07860f046e392a91932570c9af9402a167086c043978521665e241029181293a087434e87daaf133044ba4978782763fec86e96e5a716011c00e814aa8bf05742ff832528be06f2859c0871aae0814044966684371e14b7290b304365b943c297871a5a30ac05c96e70dd23714b1fc2bd2c7d5e1e04396e5277a086c3c283bf07ba0af4bc38357058a5e24bc5cc0103c24522bc3c087183e369c69080b90dd25b9ab93c08719ba330c6688ce917de0b14122839f2b0e0ec4b93571b83c25c6ab38c087183e355c6468d211b525ca4b385785810e5e061ad835d1b155b9610d95f7877e4b7e15c83dc84371e1404395f7039a086c12196e519ba33446748bef07360b141ac83b1032a04ec96f56e5810e5e04bc296e52dd9086e043821b0f0a021cbc38cdd19d22fbc16283592f13179c09d8964af0f1e1404397812dda5e166c58c2b245a179c3bdc9692426506a10dc19d292e086c03d81c5003a17343bd5783802a007404957819aae30446b1835d02760b142f38964aeff1e4432a56e78bce0e84b73952ea1df013c877577d804a005c06b577b87da0f9c2a75779ad2237c2b87d04f2e1e424aad2c72f2b4907be32f81eeaeef13dc20e8524aeeb022462e56fd82aa4422b4fc30700a60c12b46c52f0bb556de013801901a9568e30083bb0379553e1dd954eaa4b0114a0b550b877654929eac5ef099a17442ab4fa1885a456a14fd3d51a0d029e39594aa810f568c0ce80a7053e0f14167969f010e0e8c1af82bd038e4d74bb18fa1014e0b3c1e2935d010e5a34adb86e92afa279c4f594730f1e542c80e55b7814e0b3c1e2935d16562c9c2148c490f1e02e418395b7271638a2b46c2cf078a4d7453c8a7519864eb43c795eb060a0c1c338938b215e406c7fd82a12c0308b47f34fa1aec23e82ad1c29f059e0734043835f2e71544e3778de4a93f184c083954d092e1ce42c1949589e64a9428993b095b7094406493f8853f5a7c14f81c7014e0af40438adb275a10a4abe947295b75a7c1ed829f038e029c15e8adaa11b2114a624adb814e021c083954d029a2b6cb2c8087211a0d6c66193d5aafa2fba846cffb214e4fec04d905926120434ad14adb810e37146248d072c720d6c42b86d710a204cc0c887950b2a580214fc1cd014e5a7c15e829f20a2029c92d8087275a0e7cb4280891a125bf4430921d0f2a5624b2644298112341a14fd69f07b6) (q (ReplayFast.packedGroup 6 0x9400f8108853f0dc416190a305250a360e6829f208a578414657b786b20c92822c1cd17de179c0438cdd19a20a3414f83a52f6e33a41d8821b058a0f0c15a953507ba34043cb83552836056c82257b9908e506a10dc3db04355edeb59828c85031b6c14053ef87624fba44cc13b0732065444c82eca79b184ca9a877f2799216ea0d83b1058a216abdac39303be0b0cbd9c3990276157e2af941aae030e84b8057b1892e001a3c0c7810a6a0b6a446c3112a05157615c83bf074a1572146c28d053e0e9415c8bef0bce021c66e8399049604eca0d885710ba227c4b596230db609fc0ef888d19d20b14bc957afa6661c2a9f2c5bf27c911a623480948a6f14dc3c152ff876a5bec3d1815b25fd5eb67f890550222468abd4c5af01295e9e328802b05b55e96011801501ad49d690d921724e95e566dc94871b895a362f7819d0c22041c24b92af2c661f9cb46579386b20bb2b7dc5fd2df50a3614681ccaf231b6c3c287f2af1b1074246578b8eda13843b25727a45e48b40999726af130e6ca43573d8c1a5cf29a1c7970f721ff42fe8d7a924b2494378496589c223a2188c36307b9082e1b882c304150a366848cd1053e0e944468ce9051a021c66e82c517de179c1dc8399032a5e2414f428d810e33744468ce917de3424668829f057e0c4416285e70732065409d941b06b22594429975b0f0a0a3468087970c1a168c29685ef0fb2153c9a18588911b0d8c446829eaf1304ec1ac9792aeb7056cb2e573d8b464d02b95c13b0732179cbca922e8ff70ee43fe87fb0bfa1c446f556f7a436485ca85948f01c21c3415b480b8792202a2d9c3b70b65585e34d8654a9b351d4b0b94d89133227c44c56759a962ccc6a196f70742179c429895f245e59d491681330bde5c9e3c29752ae370ecc450921b064206e410180e1055957d61e495f4a0cb419442b53dd809a4f72b6ac3a12f19420e0569082a7ef14c429782da8da741644aa90dc84170d2c1018294826f1c441d882c507320654b5385fd0f4625c44b9921727ee211c90e88a50da6091c124952f245e48b419180b5026e082a98ac5ef262959666968d4b076a021c69082c518020e640ca979f2cb2214c45088ab04865534083814d055a080c190568581160632b2ec3b50f464bfc9fa565986b25962852c70d0f2e1fe2767c8b512d61fb214fc1cd053e0d545f785e7198652a442c888b10a6228405c808719ba0f041ed836319d25c9c1628ecf1a1254d4aa382b50f2e341c680891102b60db41924ecf99ba33a41628bef073206541da88ab0486540a14fcecf17de179c66194a910b2222c90980b9010e33741cc8195214a04ec14f82bd19a20914ab9825d04c633ec36d95311a120ee41b982df092e145c2f793d7098e25549fd83ff2d0a3ed2852c21b078e2fbc2f38cc32952216444588530172021c66e8399032a0f7409d8379214a499c14f52df8f0a1f6a852ccc319ba3344122825d2f4a0b7c45596b307723422767c1cf0436223466183bd1d9e429415e829ea14b31745f78cc32b0e214c668965d2e560914b6c4ecf97de330cac3885324360ef41ee837706f2429414f8c5d077a3b3cbc850a598ba330c668965d076e0914852488d97de179c0438cdd039a506c42992172f4e0ae415f8cd11a0e0c44b598d092d4e223468041cf839e5cf415e92df010e42cc1ae96d518023124374978b290246f2b6ac0872daa5c6ab16c35d03c258b2b9ec1cf039a4b7cb9e835d23355cf6859963f2d970de493352df839e086c1de83a525bd5a7613e8fe38cee3f8ab3bc33d055908f612586db247a09fc05681df0226046c0708745047a0ab2b38c27f2c57013cb0ec67103fd520e16b93098f1a4be296ad055264a44f28cccf8d29023b1281ec6e929053f8e02481fe9d9f5b2ca854871a436485c527838724e91b4e1d0808710a6257cac3922f245a0ba4690455d849625b44b8886124e9073e10d83bd0da615740e781cc8537011cb4a41cf8436021c14d81cf183e5acc1ae839b28e631246258f671ff6026ca0796952302011402491490452487c8dd8c3d090250c20e7c21b2d66086c14d808710e2073c044813b13ce05347674f678e2246fa767c8e902062ad67fd938b21b9279e044888982761b5a0e7c2c104ae2ad455c8da71b5202243888ffb237e503c8c09695040e00bc0228049008e012c82c914921ba46c4057866925aa073a438c35d010e0e8416082571b4e36a40448711111202b405d8d9b13ce48bc09a88710bde0e842f38087111a3684b53897112ea487442287f102322c1e36d84f927ad22360ce888c90e302ec6cd85ef015e02d40568ab9156a0e842f380e101d2043440c922110e2125c47486db0dca073c26584cd02ca40f4204840b03fe3f724f3c3b90e22214c42e921712d65a9c3fd922d1b421e5c3c2973d02d24e449ba87da8537021c6ab835d2f110a5e14d836d052d15760e686d30436021cbd4855d2166279c624835d2331279e1de83dd072a0ddcbcf885310b2485c44597252d665a72446d61d160d22261dc80872a5e222442980e1242e5cf4b538da08abb34542ae86e91b0122261d085e72a5e50bc429885910ba08ac447884512d60a6c08b88818e821fc2413d725111a484c76746d3ac560afc10d83bd039a59dc6089671010e307c1cd9473010e307c1ae8c01048a) (ReplayFast.packedGroup 6 0x22360438cdd0112355cbee8d8b040a5fa4b554429845e45e20a2c5f1075a0334aae410d826e10a408683a5077e0ae41ee8355038e021c188888d01120512446c24b18ba33a41cd9275058a226c4af97d92c9905161aa8ff101365a8c884824b03363c341c982c30736051493a889b12be5f640aa9794828b092c64c976f0b5246940bd90d7035e48f4aaf827c821b10a40e38145127a2234043810d25525e0453983db1fe25aacb5182052212055463f4a73ad6a597cb33410d828a24f409b8363021924f6bba87a12e910436446839b127a31fc1ae83bb1ff6026c0868d750a0a521c90f91b512be1ab423f921726861f82086c19b01a65efc2899059021a46d249ec88d07361c443d0944119560d740698497156a3fea446d70719a110a609b84290572092c1d284a5877e22340e64429851a5f7c1b183db085251cc49e96aa88530a34043808914e50516683835d026e0e940a2824b077e0ae41888dc5058a0ed4b958c49038e32dcbbc921902aa218c10197ba828b10a409b83a5028a071c65b84a506225ac20a2c429010e312409d81452fbd37961da96fa965703acaa14b278772570a49ecc11040a30aa252c137057236041dc95c310ca2114aff8113015a1804aa184f910c62294428889510c248740cb839b074a2cac5938d0706ba5a046e28363127a37942f184ff095a12943f98dd911661e1429385f12f7a16bc2a98deb0266055c0c5493dabb217ccac986f7282204cca0381932aea16542a687dc90e318349a045b3878a21c2261cd0703c235220f1d3bd29024c9498b939b27a904de09b808719ba42cc04481c7191a078c1b183db1b1607967f881552d4644220f1c0871b4e42cc0e38c8d1a421ba466e85b3077e02241d3819b21161c1ca4085f3092e07940da813303c6130cbc0893d1fba2ad6acc809a927b021c6d386010776065c69086e9073e08cc12c8ab5037a542ca9f814d021a36843a687b9127a58841a64ab58e0e21844328817104a0b0c3a6935d09f21fb6a038702898718041dd8ffb2cb62ad4bf3814d02ae01c46c593911b41078e0f190471f4608940239287209907960cd83bb0e0e17cc0f281af2616032406784c3156e2aecba985570aaa368429885af02ae4ee4016809b1f9e01f499d41e59a42369c374839f0f0a19ccbb087ed0fd2257cbe0921b2a7e36820f1c70720b245247fd930b2702130c0f181e5236201c403991b5207a4602845ccdd011246f480e809b2116419c05e95f91b35422e0d793f321ca05e488e503da52e46ca539c13b028b0f6c7f896e521ad04de0a2813684370d748a4414584360e9c0a28a731a5a0b141ab903d275a5d6c6a185f1038e422c63780ad2eda5f9a845d3ad03360f6c78690551fe249740ba503d9a5a071c63793ad2d6929ce04381e114e63b3c05680bd207a0f6cabb503d874e17cc0da83db273644f2767c3db25a929ce0f083a7010e5e04369d47922920cfc056939b036a17cca89414584360e9c0cd8363038e1b4c9d68c6f06ba0eec3008ffb14e602b42f881b502660514b2d92872892055c9c88d4294e73ca482c817527e6497488781571a851b4e10d81e106c6021cbf086e906ba0cfe8de94812291086e10d8ce9058a330c68386e903360d64bad8d010be2168c19f83db1e1a57248d4433f8a5a46f479494d32f81086e6618d070dd20e9c04383bd06c60c440e382c118ba065c1dd8601043602b405e8cfb0be606d49cd833f0976466462e8a5114aa066c92e8145027e34049dc8157211643e408595651fb912ee1cb825905ce0b7c767433f998602f467d8f290266294452a819b24ba051409f8d012772055c853810b2cb5086e62e83bb1986341c37483970336021c10d919904c22214445921b12ce54fc9c4964c8437317430083bb0582330c68386e9072e066c043821b05ce1fb4ba1895f12ce090c90d974d108a5bdca9f81bd07160a9419f833d054634040be93c9023610742858cf28437330c68386e9072e066c8de8f290da6416438382eb036612ec3f6908512be340490d953e826f5fac81e828d2fba585409b8c01051a5854b3a8c6f0782086cb2c4137980259d4637819d2e0234f453b8a73058258f478681372ea15f76bee828ca07b5fac14681e1010e073c1ed903cafd70a340438c491a9202e40f092d52fd30f6c0e745b3810e369c0e385b2afcf0ed430081552cb7596c0de57e38f7205babf0cd071a9207841d383bd06c6071c1ee8cb7058210a41ae97e3015a02f46f285f3036a4e6c7ea938b042a01bcbf057e3afc65f9699281f900923e7abf1cfd5206e011494393f32fc343ac9c881571bd55f7e0e7828cafbb0d8c0e74311877a0c42bedc29122f15f661d680d32bb209f409981df05d95f5e0b4954ca387168c3ec408182ce109c04047fba3861ee43fd9342afab014498057d38f5614cc2c457d18f0a1f62be7c7ab0f6a51a2be6c5f121094b5e35292d6af9713fc08d57c990c62294b4d57c787660eec6e357c5848a0e5c40b55c182665702be1c6fd2b295a6e16283592d355f06842925d093a1c12bbbc6092eee55b22d9c0871a4232342d98d56af7f3ca4853925d1af6246c0ab910e8b6709142d957bd8f7257962d187dc8db321844328817112a0b0c36c8292aa27544c37395e4aa27544c6a457bb914a0c82bd1c7912f45428e33b8700a08b))))) (q (q (q (ReplayFast.packedGroup 6 0x6429d6c9a309f6267a9c4d66f1dea382477f83291de14da62ce8b78a6cf2efc27d8bb682630eac09e95dd02614d0ea4b8833227d4c2ea388b50a5e319b43388304a5ab23dc3f752a98bf254e294bc3ab2bba0c1c18281d7027948be2f984c6a43f088c2c451e981762f328ecc59d18d1466620880170ca945f61689428a2ef19043278708a28b19dc9b451418c7253a2133c5fb04ce06ea896cb872b222e32180d03b0aa20c042a75127802600440845107a3b247a4220900a90bf217c0de4fd98bf6099c0de42f98092590217ac2f905e93f467ec910721d208a411a8fd0a20f3f6411b822d1fa143a67ea822f224d3f667ec90e9044a08c47e850e9a2fa089c7fb4fd9a28a44b41158fd8a1af1a0c35b4fef9fde45cc8bb82371fbd3fbe86b8fef045a3fa286bc22f0456465a869c52d210a13442c550b3a4364ae2850c8e70c39423e37e85172b2542361db94b2a1172864a388a029ad314242818d68a0a30ec4a264131836a00b42e08130a09b174427b5047811a5bd2822c8a71fda060c869501fa20e3fb40bb90d2965b239c30f48a7a32a3fa40c290cc8ff71674045850908ad15ae2fb856a86af022c7e4433f8f1a5dfa14dc0c10dd6536211ec29b24b6183c0868b6d171e2e741e188070f2e4aac38687e5112e2ea41ab82c507620814a2688a7112a0a5414b8243048a03845bf83a505de2d7c162823c85df067459681c4853704345ce810d17920a6c086833f05de2db45d48357058a407c15c83bf038e1fec5af82032431407e5d482c516da0d5c5c782050ff70ed40e387fb16bd0bbe0868b6d16fe07841cb810d0536071c5af833f17520b145b68357076a5a444308863113a229417782ed2d361e1409987a3178217c4ba9433f85360e9c188810d1ece0cfc15c8b8f05362db41ae819b07b6071c5af860107720e6c794946712e225dc90e8867290e54fc5dd925d17810cfe7b3810d16da0d7419f4f67821a2f1a44cc245052921fe81d9481264a133a14dc29b0399212e37580c104c11fee0aa901e867f2e745b68b7f03c20d8c19f429b821a2db45ce835d078204345a48b6d178e2e745e4829b1ece1fec1b18ba92a060ed41628243049622640f08b7e8ff704345e38bc9173a3d9c5a48399032a2db45c7871107720d8c5d482c51096090c1228b7f07ae5caa14dc10d16da2f1c5ce8bc905361fec0868ba916da2f1c5c7820507b621fa14dc10d16da2f1c5ce829b0ff70ae41ed8b7f03c20cfe374833e853704345e4810d1692179c5e38b8f07722e7409d83c107322db41b190dd03520a6c429885d1ff6485c4b5808f0ff65a9c3f78bb30f2e2f043c285a10fb90a061d08847243a54bcb1180ad050108f615a823d178140f6a339241290d407eb9b96909ecf0f040e383dd16920e541d2813b16fe48bc92192329d8f179c261c77b24650a36202854e821b021c08683c3051a183c40384c31d8e0ad41858ecf9a924422763c3db0986043476783c30c1e201c14682b506163b1a767d7812f0d3b1e8878d49aede57ba65bc3b32f91279e82289e70ca9312698b82010cee131a596c12d07252ad6539975c913717c42a84735879e5acc15a8172825b0d040964331acd2429a146c1c7039d09b602292fa839f2ad408683c3039e0e941ee828d010e0d8c15a81cd0e6a0434309953507860e94a8a87e524b65b2444d81c5025a0e4c13693d1203e0cc47f8489b820624dcb544735956a073c1d2810d07860f740e695350f9a1f3c3f29515247e0ad41b1828d010e226c125827f04fa1cd41c982ad2f4e09549e680150dfe4bea44dc10d01be0f0cb64913b2b725e0c04d96d701264bc4025889a956b0f6cbef4a7380460074084477da4721df42ed49e79dba009c084493da11e41ec11490a0913713ac2708484911b183c26c92aa898757d40864331a0a20814ba4412d825a09563bf82da847b0ecca2f41cf821a073406f8739010e0a340e7835509860f5c08681cd01be54d43cb97e92a2a0f0c9e3825521660a34b0a82c5047a0ec4102944d1d8e228c42397c52f3e300211ec28d182208f468a42558fca0cc419d8254898731246d38d492c72130c1d09403017221641b8971890ff3d9ca2e918088c70574b2e432d875a576209bc1552e3504360868463065a04dc684808910fe092c15c83bf1fe20514b88809290ff021c6d48d0906ba022465c8d832e5203ac43f83632de121fe0438da906ba371cb4482c502aa0814b9b46d383165d9c0dc4463810e04346d48d091a96078419683a706ba118c76786d288c7021c0868da91a120d740448d4b03c20cb41d3813719722cb459880ad017a02dc0588de70be606d49cd846306c60f6c6e38fd302aa011ca2490e888c73f5404d80472892024c943842d21d601640399127029e45044089366865b04dc0e6423d83c251ba09bc1c7026d07968468858826f0434bef83551896179c0438da907320f0468483631b8e04ec4f3941b058a05340ad88572f6637b444f81df0c1a14b42d182f1038a16342c587852fd21f34ae7807922764e2c04d84630aa904360438137021a369c11e8c8d07765ae46ab81cd075a066c1258087191a33741df82b91e1a48641ee8393065a362c04481e4847b071c043810d1b4e04dc0438c1f2e02366c66e8ab715760e941e08089111a0ae44b6884310fe08f48d486ff2d19) (q (ReplayFast.packedGroup 6 0x1dbc04f86552cb20422275c18526b24374186926883db1f340f6919a88df061486e41ed8f9a1f2c8db846f1ff607b4233c17f221d09a613895d083db1f3423391b523621f2c8db87c5238211bc7fd9567118a20bc45d92cf006e5bfc4b086990b22121c36483e900fa49bc8c0805d03da46fc27590a7021e02441138185229243740eb8053025207f4016827104d252320f6c05d236246dc8e095671182253445d89150cca3c9c386868f03da45240eb903f05ba1e2c3b78655030a437475b805305fe0bdcaef81fd0702592281fd61d00a615522c8d3b12e0e46ca233c9610d321d8436587cd23621f2c8db87c5238211bc7fd956711764b3cb7f846723661644976918102fe49bc88745919ff6559c45d92cf2e2107b611381ed041e095c8a5446fadfe1f143e687cb236e46c48e089610d32466c23791b50ac7120481f446f8cca11bc2ad93552366158c887926f2302453c464925707ea1644a1a84a9008643748de8eb72291453e9aa971688df199423791b3229e0fd445d92cf25da46049378071221e4e2c0bd90dca29f128425484ab237a453c82c446f88de026a976c69525d95c462b1910f2e0f49bc9779180adff1f348d887cb236e258434c842d088646d481f919aade3473421891dead6b142c27e8b68aa4b54943dc87b31bad54966d787b11b69502e0389392a53f17bc26652018bd2153a8c6c09b202d45a62fd861d253e55627b3c1e106ba44ca4b0c961240219bc36286710d8e1f343e287cb231a45a4a92940b0aaa04cc6ea85991ece072c0e48c37194a17fc0ab968907760ecc6ee87b31b6554963dc852d0a9e17a42f78f670a4a529ca92859d23d954965da96ff1b65540e2e885c30a9d537e0a58554a94f529c5da84fb1779529e28485031b9d4636363809a92c319ac4b091a90f9a19c4335920112c25bc480e918d294e45c24b0c7cb0f9a1b148c687c50cae1b1c338866b0cde48044b09524a2ab17e4a814fe78bde153a4b0c4a101363f9ca05809b0dd225845bc4fe781361ba425094051fce55148aa89612d6a557a8aac10d17653f9e15c809b1fce112c8aa823123614636a9292010cde19c436386570f9a463404d94df0dd21b9c5d78961811240047ee8ffb00860fd41ae89609fcf40047ee8ffb08620894804912b1fcd5b96283850d175d4636900866b0ce21b1c3e696e4a2e346f48b8822523195b96b7296f1a2e208c48de56d78f724e52a92d2010ce21b1c3e687cb013645a68db96d722d1529e34c807104421ee49aa866f0cd61b1c9ba940f2a4a5b44a5356d78462405a900c66f0cd61b1433886c70f9a1f143e596d72a8a4802a02c3a52809537e04d940ba816062422591b0a81740047fd8431249f060480493b11f9d480635687cb0f8a1f3436386710d8a19ac33796d70cae537c900924f0dd25bc4a0583a5280a177c15c9707015a034c2f785550a9e04cc2e485d10a5a575c27c97110b2e17dc5f4861d0742494c0d6571197da333c1d081ad10b220943a5870d0e224aac68257078bde529aa05ccbf0b2e17bca058cc0ade304345b656db82fa478c9d89118a9bf1f2c3e287cd0d8e19c4362866b0cde5b5c32b8cf51a0e5b6c900d1d1094245a490091b70086537c8ac56db8b2e5ad468156d7adae5c1c67a8d070b3a5c1c67a96f11a0e13ecb6d5707ade21b9c8fe86e7249f48248de917123ae493c21891e72762060488e56f199de33ec2ce8cfd19de33ec28396db8a4a47b2b6bd6d719ea33bc37391d7237a45c49279208adaf026cb6d8b690116405c2cd96d719f15b6eb6d91d12de25bee37391d6adb75b6c22596e50dce5bc62cd85e90a9e14b468156e581364072b6dc09b202e5b6c0458b6eadb71b9c8fe56d78bd2502ab5ac5ef28155ac60aa83b31fb1488e2f4859f24455a8e2f3861711ee48b2b46c909108e4874a97951b2c8702b4b2146d1a9a61c043f486d0ad1342449af81bcad03506c9af953eaceb0b14bad56698e9220944864805879a2012b33d48f253e187a4bcc24512f2519ab31c5a703995596ab284f0acbf0ee4954565d835e155aaf1c3612db53f362f28fccab131e54ac446678bbe578a01fc03f0ccd533e1cc94ce8a6f03fcbac42d985b214dab2cc7312cc521d60358874aa770eeca9d547b872e51eaa58c60129610fde03a83f69ca3177c728549380fa524a846d659154642345185659a5420eecb26c3b9140d4a862fc92a10c3558f62bd95b8a16742cc4835639873e1fbab11c39d03554fb60ec93eca2eb3fac1139174ac4317e42fd85f71969587e2e684eeac2b1514aeb55ff8a860c1aafcc0eb211957be2fc85fb16c54b4e2fd92d2abbb490ca3855d980f64c3a90ad44f2a5e0e1c90a512da25a2d4aae7c0eb2c3d5726b3e8c04ab8717342eb84f2ab7b18242c5504d8b924132adcc07d0855569e42f861cab271aa432a55778b3a34e2ab2d56d0855557e2ce8599176155769378588aa7356f493d55378f2607d433f551f8caa093ca8f55138ba2170c2a950a1a14225daa81d5370c3953a624b8517245d536624f84eea92f517410f83c702ca23a2a3cd2592846258aa39c05d12b151be3ca8556a8bf16bc24642f5a2760bd477f8e09045e3b2aa26c3e928514d0e03b9342a85317342eb84eca807140c2848c30a7e7005416881412e694f361d595a6a2fb14c48be53c78116) (ReplayFast.packedGroup 6 0x75c08e8e0f0cfa1b7c70381d12a521a8471085cd07d217143f485d707224b5c7128681085a015c4398e1b0af2384c74581311c3a24bc36688df0ee2388c90885771c1a150c6fe81871c2d15e60e895290d0241f416e844f1c2e150c71187710f16251c40786cd042738747328e08826354a43508e2124fe128481d82570cfa21cc70d838f06fa3a2c48782831c3a5c6c9bb411d83ae1f9c3f483e9023a195435086810b9a17142eb839125ae1b7c41e84450892113432e83df085a4ce470b8e131c0e389471084db1bf20a440318e0903a25c6cb828e1d0d9a1c6449a893b118621f43b8820f1c4608b43ea8e0c823b20f42228449089a10b405093391c25028633d86770cba0f7c1c2838b09b6028402c807d00fe01cc7008e071c2e38747118df90d12136471086cd0522047471287cf06925c5a08ec1d10ee20c7c31b887d0425028633d83ef0b8a174ca7e86390856136426d867b0cee19741f783e9071e175c1be85cd070a17140eb80991c2e38747118df91c4258f42bc873f0d061b3470081c51c4a01843b8811d01561334050851d039a04c40fc82bf0505047631c84db085658f41c285cd038a19ec1f481d7023a14742e285d32cba073208ec62b0a4a598c1c585d3035e032431840a19bf20f7c1c785d71bee02ac01e84af014200b4584811d28d520f6439883d1c3610b499c487383ae19c4b0b483d8896111c1f7842d1eb23da4a49883d10e63a843e78f7f272a3b7c18f838f070a136426d8f7b056e395c148808f199121ce3e7838f070a0e2c1a9912b07b6499241ec7cf1efe1f547be87710cca0f7c1f7807d10e615ec19b93ab0d02136c76f8f7b1cae074402e8291250a0c34109887710f2230c41e86cd1ef22404722810b27c14a162e285d3250a155aa49c083085a0e3c1c2838b1e36564cbba807d10e615ec7bf93ab0d52524c26d8f7b1dbe0adc72b822b062e0a4466457178fce1f943529716ae33136c72d5593ae323c6a466c03711991b7e3f487e707d2564a1a3c57d068d001636f8005118557fe2a295fea6934d24317873d2f023bce3f48f011de63bdabc0c7431e054d1602f9344868f1f9c3f286a7068e1f0abbfc43328315966a9496590cb63c12b2ccef708a6596435b52e780ae0e3c1be92e6a9db196432d8f891ebe3a2c7a752778d123bc432e86b90cba49da973d2e729da0a0abbcc1851cf95dd621693b129195dbeb7f8f52ac2f1fa43f383e92c2d5db6027827126014d96220805f26c95c163af9704aecf19742269360aeb71fa42eb83910b9a171479e8f2d10eb0fa496b405b88824f8c4938189105a21d402d80751ca95d6601880331c595d4603a8874ae9b3b849058f6b00ba11544ac572983123b6a740d5290cfa0f9c3f485d7072217342e281d725ae1a847408f8f0e7e482a740d5290d420fbcba68f871dc6196402e894308aa5ca42a281831d015d3639f81891ed61514ba4c1831cfd3c56220805d26c9240e344865b12063c5435b8f171e261cfca768f1cae8712bc1fc573789b6396276aced71da63b547458ee0ae5705f475157058fd25c12b94cf491e663dbc3509528ae371fa439e873f1c3a5c161399704ae3305f475057178af21f0ab88c441089a3cb2a73c65929cd5c1e7b484411c2d5bfe7a084351c515bc6b788e171e9210d479956f1ade2383c21f8f2cade310c42258e10add7151c3ed56db8b521622b3bced700d63d12b2cc7431dea559e3508f02aa531fa43f381d707ce19f432a548d9e963cd421a8e1aa86f197432d8f3aa86b0d94b1f54138a021b9c72842f78dd21bbc5de412b85ee04aa9f1c6890d714d562f794130aad493e17d9324a3830e1cb3b51bf8e224a8a8d9c50d01d646ca8dac39f0dd239428d9c5fb0bbe4f8a8d8c5fb1ca1454e4b0914f8d321b2a877c3c3100d41ce0aa92b906b241ca499c497126540fe01b866326dd231623f937e91830bf487745638ac62314804476f8a0e14245cf45598f96027c3b7855900aa012c41bc837202e061c7dd48378312060c870482fadd608ac1128fdc8ab31dbc3e287cb106e1564417446788ce477c8e3844323c520de0f689610d3210b43658761013e1f2c2b188c1118a4ec48ce844b106d23168e3844b23c523064b086990d961d847f8482f905e400480b8443202120be417845108964732417d1d1088e47b23b7c7cb0d32258404f81ed0ede10b441796db202d20de0be9118905f10b44b087cb0d32027c0f6876f0312493c04f482b83023f3a3b7c42d0d96158c208876f086e10fc80891531fe11dbe80b843b0a2e47b22b1c563202e10d48e84563886210fc800446788ce474421791ec88cf104c21b96f083db10b404d409f92c21f3434c87cb236e3ca479381ed013e119c7fd84f5236610dc8da85632335119e216843f23664ec4233409f8f9a07b404f8ffb08f6026a04fc7cb0f9a46dc23381ed0f9a027c8d98461276113ae3dc816c813f1f349379181013e50dc4a3409f83da1f343e291c10f9646dc4b086991056027c46892ee813f017c41b809f214e466c8a991b5021e13ac82c876f04d245223b7c0352a511646138903a89d7043c018805b0142089c8a4903b1cca095c8de84ad0189027e03a883710fa0f9c0e084eb044e466c8a4915303ae40ec02b8e65236a095c13881ff237a416416e8661095a0444018878b018a))) (q (ReplayFast.packedGroup 6 0x1632e87710d66248c92b976726de0fd40028e1c91733e0c08e86910cba1acc491892124ae4b3c45c976701363802319cf6b207218ca4a1c2f92f56087c7a08009176a197439e8691023a3ca44a182370d66248496788b9161238a25dac73d0d2204749d98921259e22e45da8e91005e455c7064bb5823a1a4439e93b312424b3c45c865d12862c248ab8e28961300bc2c08e88928701ac4a148bb8b8a174c04e854e8e2f3b7c3cb838507163c6c1a5822b062e33aa152c7e90fca0a94b4c402f809211fc964400980120be47c18f771f223d0478687171f1a04743f487e5005e18e439d8289054a3bac76c822f208238a2017c65d023a00bc81c8e4d095e3afc45d9257259e248c45c931b1d622c245da96d31dd52ed6117970296131fa43f3801900924ba4714822f1dd500be017803d03fa09c47264717ae0a3c32004c21f00121cfc355c7171e19002617c80090c72087c3488797023a1aaca1b87db0d66248c92b897b14bf3e547a0977f1d0525ee029915c8d57104c17c80090c72087c7bb87970e1a1aac348811d0fd248443ea8f411d06197402086b31246248492b92cf07f222e42508eb10e0201ec7c684af1c9a231485783291c5125be4928f7092a73c7411b8e1c8b03012423f9416843f0be47c1400985f21fa43f381d712de002432a8edd0b023e0c34883e1023a1f9410f865912a5087e3ea921105f2104c10f938914be5c14ba48f1c843f006410f458183ae1f9c3f48655003207fc76e869105f2104c1f0811d0fca3e0ca1b895312f6160410f8a5f9c3a5c149c445818fca04741f08691286e254c16e82fb023a16024bdc7e5023a0f84348943712a60b744bd82fb0b033e34b828e6b1de2160478249538e7e254c2d48af492f7104c17c808327121c5eb828f8c843f11fc04c400985f219dc0048f8d0e7e3e0a004c2f90cf619dc32b8691023a00247bc8f371f121acc491892124ae4b3cbbf88b926da39fc7518e59025201d49d189370ab653dc70e400992de168c33d865712de0be408e8f830d9a1a441f087e50d662484967881b11724db4004880f0ee23a9c72d807512f61e646ee87171a1611fc1448e23043e08bc772497b9baa53dc23f8e2280131a443598921259e00249dd496f8d221e5c17c841307c204742e685d31ed23ccc2c4865d12de19dc33d8f6b1ee21cfc36687710d66248c49088c3259e074445c8edb0fbe492c74e496f8cba04743f487e70fca075c32a89531ed65c1477d49538e7e1b344bd8b37163e1e64a04494b83123bea17cc2f908fa24ee49289318ba617142a7492d84564bca492d2112e4518ce2578e3e8aef3d049ad8f9485f30be408e87e50c663c34b8287610aee4a644928cf719ea33bc38886e71db23b82492c089176a2ebc3738f8c90f333dc67a8711199518ce33886331e0619c431982f9082604742e685d30ec215dc8a985251f1e18ac2c48f6f0ac233c40448bb085f338a424082f90b9a104c3388633241920f641e843b086a3cba41ece13085e383a319c697266915de0f685d70b8a5c1413484cc83db175c2e284c91202131a08ec1ed023a5dbc319857722c24844a9485450d321f72319c57703da04742e285d30c6641f4a0096f08c670df42e2838b0ba61e5452f85528aef18cc0f6811d06fa0e2ca468e1b1e9641f421f843b2e0e15dc7ac46afae2238442198e0e8c6704740f6863306fa0e2c41e8e11087a10cc70b86af1c1d20f608e81ed0c660df41c5844d088211547968f490d5f41f42bbc5770a8615141ed83068c674b7470984411e8915e6319927e8aef4b9c81d41318eb61b2a08ec42d023a4ce4098411d823a21cc21685771e6a49fc41a8e650c663de42bc86611efa150c3578f68906b21cc77f46338bae17147328591099515e62bb8873023a3cd4a9486a11ef617341f481d70b8a1fa42eb83910cfa4b5c7bf86df1dbe1a0481d8257085a49fc83e8e8b121e3de472286cd0c663da435785791ef91abe90897788af300c40e884a105ba15e2319c57710e6047479a867d085a243c72280312a521a847bd8e8b1ef21b3481d81d70dbe3b7c0e885cd07d217143f485d707224b5c7bf927f09421a0483e82dd04ae150c7be85798ee21e2c045800d928e252c4078835001a03122bbc11d085a114c22a85790c621ac43578237045e15dc7978f331de23c3c76997050f9e1f54895939512c63cdc79e8f3b05120a94186855b0ee23ce43d386cd12de254a2bbc3e908261fa42eb83910b9a17140eb8057207619f483e952924fe095c36f92d705ba1a842508ed51da23b9c771857726ee3b9449887711c3118c620981d71e8240ec33e952924fe095c36f86810d4212843188f912a521a0433e86330d6a539c39e8ef31cca3e32319d27f094240ec12b8923124224b448a88390c661c66366873f0de118ce31986359eb6399477b46339d165cda318ced51dc61b3439f892529cd15e608e84131e8241f43ca94ec826304744398e1b1c1e41f4098865b0f2a388a098c11d1c1e54a43508e21085a49fc250907d05ba40ec12b88731c3615e431986350262384c22787431c2e150c711878b129624bc3788212826315e431a811d1c1e54a43508e2103ae19f436f8e07085a1a0483e82dd207621cc70d838f06fa3a2c4878131050624c4496971b129a248c35a822d0f16383417e8e228af3) (q (ReplayFast.packedGroup 6 0x4740eb821f046e1adc4908915053a3cec33d86df2eb624b4769429d823a00dc75f81891ee219ec319421f9e1e3c5c79183fb242239ba002c0051eca1aac14380090e7e1a0c050802f00ca495c32c811d007b119401e8237207e18c201ec6ab0cb204741be838b1e1e00dc01e8ebf043e38ca032c6830e7e1b3432c811d124624d435b9523046e0bec768402f8d56196408e85111c1e1aac32c811d0b8a174c92b803d1bee40e433d80650b2a153a004c28701421a0c355873f0d9a196408e829d1246248492b8915103600bc00482fb054a383c711803d283237dc17c8dfc85f74dec89542a58012495c3558659023a0a9441c8ed31dca00f4a0c8e2f1cd20be6138924e854b002408e82a52e3100269088008854b495c3c28576805f0474704802f1d9608bc93b429d8d5619641fa428781421a0c355873f0cb2000408e8f2d1dea38441439087023a00f471d827111824c947a782fb283239ca143c0370d061cfc32c811d06fa0e2c78882372766248c92b803d1d7e38ec10fc4a104e2036c825932481431aac32c8001023a17142e980a11e5a3bd410f847f24f6248c92b803d1c7609c41809324843f012438685d70b9a590427b40a1809201cc23440659c2e1194050402f871e0e14932912a80131f54b9140058f0a24c2000c00500023d92002c21f000207b420987e90bae1f9c2e687e503ae22ec00286710d2e195400c90b5001200bc39d84ef082e0a9c0838f01070a1f942548b1524322862017c7571e1900263f4874f0e01001610f8287095212ac0028f7912023912002c2f91176087c14384a90956001400081ed082604742eb85cd04e600bc7bc8e471dc209c481c976d045a4c9433d8e591e3a0bec0048064850f22ec10f800103da0a742c08eff04ea3de4331811d054a3b7c143976d117a39122c0c29d000207b4209811d1172373c2448049120a160245cc8bb053a0be4152800103da09d400284130bae17343a28ee1045e38740f884ee85f3000449288ba853b22ec00081ed053a0be448082731c8a250c45c8e2a924b104c2eb85cd09de22e620b8ecb000a08bc45c42f9853a22ec002800103da104c2eb85cd0eda00bc492894305f25db4717822f03e237da17cce4f1c5608bc17c8df89287104c2eb85cd2a55249620985d70b9a39140278271260213ba45ec8bd00790a7610f873d023a3e0c343829c917307c470442758fd2428a10fc00103da104c3f4821f1e6a19c445c82751e6d22e610f8f3500023cbc20987e90bae17343f288b90e7a1d0479c8ef10d2e1cec15384ee917322e445dc413000250a245cc6db043e3cd433880011e5e07b43f4838f0fce0df40eb86970caa00640fe88b91c6e0a0c2568757161d22e610f8f350ce240e4778458180020a1e20985d72c3d087e0008f2f03da0474343821f1ca6019446789271de209cca218f3684e71fa433b82730e11087e0028001082607c4707822f1da6105ca1441f180922412032c065277500be20b84ee80171a5ca1440059e8200047b2800502665c8c0028133000207b408e85c50ba6155c45c85cd0bae104c27681d70fce047433d85af0b5a291c679957127f9001600081ed023a17142e9802f2422153c1438005095622e2002c287005e48442e985c50a9e00040f6811d0b02087c08e800512023914343800b03e100167bc86870009087e02988bb0ce2087c48090391e0122ee08e8581895222e2143c02f242200042e985c50a9e07b408e82871eb63bdc45d8e3d05f2160245dc4af117316bc6774581800207b4209811d207209c4338848919de1bbc65f42f984e205d201ec03d2e850a1e029950d1ded09d6380874f2851087e723950d1c6107c69a38e44805f000473a81ed0b8a174c2ab97230cf61f4473e87e90d0e00bc71682750e7a1d143808e7e805f40e4735400580164d1a000c001000a16544924005800216544984001823a001445c8001043e00bc7998f171ee607c411b822d1c2e3b6c77d86a72e0a503c1438f6b1ede54e472a41f19e2e3dcc32d8687272e248c4909257122a4b3cbbf8bb51cf2385c0f88edb24de43cc74e41f180d650ac10892ed1d3a0c342ad9078805f087c000811d005e11fc0f88e290d0e4e5c49092cf176a3d020f8c02f08fe22e417c90ae805f087c45c82f91e5200bc11690af0b023baa017c21f000222e47a0862b0cb61a1c3c28005023a1f941c586b919ee33cc49189210bbe597c9549257259e332c1da83bb14be2ed46718c5700a638a4bb180948003001417c80011ed23df43e38f7e8003000432e8f40800322e458489231242495c48a92cf12de00047918f3b12862ed4711802f1d4e07c445d4bb58d0e455a000d2cf1172001408e81d70cf648445da80011e7a3c3c7388e1908fe060c7074e19a59e1fa43f38a470caa1a9c9778ed2800304749b78001277518ce2eb85cd0b8a174cb828632961325bc34388b9023a2c2435c8bb5917200145da87c71e492ed611b822d176a41047034bb58b021f1c7124b09823a3c8c35c8943846e08b471188bb8b023b9245cc0051f2e1f3c7bb40099192495c52f400585f2104c4a18005001222ec24540098b5e00164a180091eee00147a043f5823a1aca002c21f05f21cf445c802f0faa1a441f085c50ba600144bd8556800b197408e86390cee492c0028e231f123b949b092492a45) (ReplayFast.packedGroup 6 0x5d446fc405b846e1a9c0c4817d1ee23d2476d8e411d3a196c02d402f801600ba01ec001001211cc77f8001001211d4239966f2a5200cc34f845d0d0219f408e8e0926923bd400095290d0204749a2403380020024239907d00164a32004c00b0fc600041be903b1bf60e3c33e890f0506026c00595290d02047443986970d321a743b080091c1a3c4478e8f171e423c9476883e10d9a0d140e888c91e4619843b888c280130e2c1c286990d3a0d2c3f2803d001200cc15c8878807b17342e985891c0e38947088e17062e15846d740338d3a08acb94402f9ed2062470d400b8016000483e837d071657fa005c005000240ec1ed92e71ded001600080570bae173427c800b000a11e4a8c8098800b0004a9480050d4a13e434f9428800b00bc00286ad00024a3483e402f8016000433e85c50ba600ba018c77126a64bdc3c5402f813a07b2002c00b000200bc23d80051ef2399477f402f89f20004005803d00ae175c2e68eed0131002e00280010062002c0178873106a39947bc402f805e0002005c00100620014005802f9e9a399477a400b806613e4000800b0af2117c10f400b83ae000433e86df1d960004a9486a12f0241f403281d70cfa1b7c35680a1005e17341f385c50fd2175c1c892d700660bf4018800509f21a0408e805d0016024441689272cb101960008005042500ce0198e09006600c4000952900ca1aa477a4065806600c403288351de9019601980311dea0004a94867d07ce04743f485d7072217342e281d725ae1a84bc08eef1d9601744ac8f06806700c400284f9000219f41f387e90bae0e442e685c503ae15e47328f4d1c3a3c7443986df25ae117c7bc8e812e9900c600284f9000254a42098f0d0af216447328e1d1c8e00c478e80331f0e45444a9822b1ef21a7477040338d2e517a018c00109f215e42d7821e805f00140888f01120238c2005c6ad000219f408e8033001624049058e7f12b225ec78e400b800219f408e80312eb225ec1394005800a002c70484f9007a000402b85d70b9a2414277400b89f20004a94802f10e6002a017c00120fa13e42bc85af043e5aea002c6db09f20004a948083000a00bc03285790d8209d2139ce451c5e3924a398e3280cb13e4000952900ca21cc350876680cb000427c95290016000427c867d07ce1f9c0eb95710ecd00be00280830db613e40009529050e019441a829d005e1234139429d8e823bfc34b8f0280cb001404184f9000254a42bc821f053a1d04004848d0d420192004c69700110a76002800109f2087c2bc82872a5219f41f381d7053a21cc017c697005d0a7604187e90bae0e442e685c5091a1b7c96b87171efd0a1e00280830db613e400095290d5a1d141398275883e1232139c0010cfa04742eb85c50ba649fc2bc8cf5099659bc460897b275d087e000867d00ae17142e9952683db25ec2a94005810613e4000800508ee117ca2f40a181060e3c1c8838505ea59ba032c7450e823dea017c4f928510016000837d0a8641f41c585d70db613e493f961506ca0c1a000c00509f200bc050912b00fe0a1c01788731dfe075c01780a10dbe195c9ca806510e600040418005023a1d1477888cd24ae248c317966f06723c1c34286b2814300bc4398f831e8204740008065000a1d1446692571246548c7754065805e21cc1f48001000a13e40f6811d0fd21f9c0eb806501423cdc7bc80370956391c10f8f870d42195433d8f8904e63b84344822f00ba3c04bb68e59021e02444168927272d09ce050802f043e3e1c03f92351e01087e0508f010142001401782731dc244ac38684f9043d09ce050800500ca3cdc2558e47005e21cc7bc8001006e13e40f6811d045e44e472c976d1e010286032800509f207b44808273014212ac71840a1800a13e40f680a080cb001427c81ed00ca3cdc050c2731de101960178873000a13e40f6829d000200dc041802f10e6001427c80a1091e07b408e865d258e495c491806505f209d4152873d21ad0be632e8065023a0be49f18ee085f31974032802f000204740eb86df0cf63e2478c920b0f9e0d1cb958f1c80cb00bc000800509f207b408e8065046e08bc1398f1d1dc21f3c03f923524163e1c34287430d65028601788730002001427c81ed023a175c677806504e63de41178ee122561aa403f923505465592032c02f10e600040eb8eff1e0208bc33b86df1d950006000806510e60282032c00100ca028670880490126001427c85d70b9a3bb2032c00509f207b403280a11c3a09cc70440a1814224ea152c3e9000a13e40f687e90fce075c33b82732ace1952050c0730092028214ecf7904e63bfa032c03d00c90a1e91a821f8546570a050c46d0131019603286db000a13e40f6811d1c36388470786590e8a12a405089292885028670d86890d0a381c712807f246a4a6cb37876d19f90196002811d007a386c70786831c1201946fb908924ae248ca214065800a1c3427c81ed2eda570a01ec04920650016017800510e63e0a002c005005f00047a94005800a3d9426c8f9080133dbc0c48f20800b3d9435586590d5a0474366868301420a1c00480051de23824777966f07be01940be8e8d12961f94232857b19ee290c9d88cf111861e6478340059eca002414380a10d061aac39f8659023a00bc0329257000a00f435586590002)))) (q (q (ReplayFast.packedGroup 6 0x1b6c267808f14950c1e032808f14a908461f383010a2247320e7c307095e29540e780190056009c0108b0300ca068c4d880d7017602347d141cf860e295427c80650bde084442189b1011a073c056811a839f17bc0d1864d0c8e18fc1f5865107ce160426687852c3257a437e81ce8b030fac1f383ed0bde155c26681330db60a1e1439090895f01942168630868f5774ab4430789f20f9c1a383071212211c90e90912a5e48b4a8d8133015a04763c2811c860f187c2ca8306868f00640d1802701ae0194216852509f216041a384af1346561c53585e7034607341e083a5057e506c1ee83650b2112be03283a10bce14449e589090c3e18742cb85f90c650d1e27c80650bce0fa4423885d121225ac30f951b08620d1c257905c88cb1194b3e463393564c9c4dd458180ca10b42c086318042006404a458180ca0fa41f391c7200211048ea87610b0116464cb967d155d16061f3919c8af3074c0ea88168aef0edc8d94273874650d20f6c5e7116e546a050c62b0c46189c7b18f652471019605080650b5607b2032c0a104e6019417a82dd1362068c015802100320f9c01385ef0aee2c0cb3e885d12d648b43c294de8aef16bc050441f87460fd6167835f289d0c1e1f383ed24be087c20f42fb8f0a0402152c2c52f6d019618380a105f60a941fa861f0b2a144c03243f585f60a9405083e71212211c90e952f2a3602b436d95a085f70bec1fa89090a23211c90e952f095e546a1fac3070142179c30f861d0b2a17e42fb85f507d20fb423b851b07ea16243d88b372e0226ea23bc3e9004200641f383fb8126121a1facb1f2e0226aa152c3070bce0a941a3c61d0bea11da152c0a107ce0a9217dc3fb060e0d1c050851b0122144c17d83f50bce0f9c152847787d20fb430f861d0b2a17dc2fc8aff2a222c521fac5e707ea26d4b3e80bb10b2211c4728909096611a62dc861c85f700ac0108019004e0bec581446581764fa220fc5ef2ef50fee2df80a104e70f9c1f685af04e65dea1a3c307068d0a9648485af05490fd61d085e72826521c37385b9116d02461a3862901210d1e1f391cc867304cc848433382760bd2183c0a104eb16bc13a429d8a1a268a13ac4f907ce0fa424286c904ea07b427c864d0c8e18fc0158021003219441f380272bce01943808b03053a5bea17dc64d0c8e18fc32889b12e02579a17ac9b1010e2aea13ac3e705f60bd413a42fb89f20f9c1f484850d9217d417d85fb09f20c1c1f494d507d6261c0e084ee860f13e4281850d00ca2c3a17dc5f90bee17d427c83e907d62c942768727163e14344d5427589f20f9c1f484850bce186c13a86c900ca0bec2cc8afe85f714042cc8b1e84eb09d417d430187420bf6423921d2d1e54ba17dc4f907ce0fa424283ed00ca1b2499487b1162a140459b427589f20f9c152897104e90be64c38503143109d61f583ed2652429448c40a1814209d4578899f05f213e4281806515d10be613a8af10142179c1f483ed05f218742fa85f70bf22bb4a888afa85f302841f382f592120a96423921d2b3a424214ec4ab09525402143d2432a3509d605081ed87ce0fb42f481ed04e7154410fc785026604020f6c3e707da4802050c3a103460064013859501422ba40f6899f01ae02ec9e5884710ba24244b595492a362bc41f3905b095218ac83042138fca181c91c421187ce0fb4423921d212248b409987850aad07b62ca80a115d208441d085e715da167c57881ed0c3508460508ae907d20fac2fa8211043e2bb42cf8af10bf2084a10fc5f507d20fac2fe821395f613b43938af52e02267a108c0a115d2084c27c83a10c3e07b648488472796267a050c1ed01420844509819d0c562bc42fb85f915da2bec3f2925c842317ec28a8af0814317d41d085e707d20f9c05085eb15e217ec2fc8a1315f64f14991870d0e4e03844cf8af50a1a4884b2194ba83db084427c862b03da2bc2109c62b15e108462f383e7014217ac578968d0c3507b61f3861f2d4624243c28847243a4244a97951b026602b408ec6db27a902861f583e7298e132436d809d815a5402048c3e71e7e3d04312923880cb0fac1f383ed0bde153caeb84c90f0a1b6c05696e680b716645764057874e071c1888a1325722b2a01ec3e907ce114421f91c480630114ae9400b86664f62004c39f0dd2177c3f840058d761542000c009000a00f4789800b1eaa0004a9485cd070a0e2c2e980311eb221cc34c869d0b120d2c0c081871d32062473a90791c2500c60048005007a3c4c0058f55006248440c38e7480630024002800b1eaa0004a94907d05ba04747af865b00623d7402b927b0c69015e0028009023a0004a94907d05ba002c7aa8f5f0cb60df401e838b060e1ab4789892312422524967878b0ee23d8435286a71e8a3b5cb3b8181045a08449768e99061a3bdc2ad9079091a15e201ec00b043d00c635086a30d3e3d14b3b80311ec100ce0438b6c805f1ed42c44009801200043ca907c8013000400580090cfa25ec2e285d30aa5002600580012a5241f416e8057023a002423a847308ba00bc7068f1b1e2e3c8c788865b00be00c4792869f0d4e3c84768822f1e2a240a017c00100121174239847506fa41f41c583070282002ca94811d00661a7c353803d0b2200bc02d8e231c2e38447108e070cb6060411689391c02) (q (ReplayFast.packedGroup 6 0x1cec521870d0a2602a427c85950c9a18fc30f89071212485c90e8701155e066c0e383a724722b2c0d985ec955f1acc03285f90ffe27cc4f08367290d2aae37387488e8b1374323864d0e76290c386874501511d5e21686310d5d1d162ca864d0c7e1d5c3a286990a261c040328abb01b91d161f48f5307ce10b43a2475789f22aac2898757155d2aae326863f0e022bc2357c6af2919290e5558a430b222c0c032851313b52c0e0328b031556084c0548927148613e438689f313c227dc2fc92a306ce504a14dc39d05352c0e1098aff895e02a2555ca4303361374b0582130152290c55584dd0e1a164432686470e762abc31f870109f22bc62ef81c715762b2c30e8aed8bf217ec5184acb920e242490b921d2116523c1834abb80020e3c1be82b904fd2abe27c851312722bd457d837d071e00042fc91b514ce0ae4069827c95571f940cd8a4309ba582a54ec3eb07ce17cc06984c89487084c054870d0c9a191c257873b042602a452a84af0b2211dc57d89b114260eec5214a5587d20fac308810709dd290e2ef92a28cbb0ae432e49e58c9a18fc1f395b70e06133a39ac5f12ef50a7614e8a428d031a044da44af8e4e29541e796b30c264aac15a802b00421cd40e3806513e627944eb84af02b6259488b4a97830642f214ec501053929f62f0894294f3177cb584a6b8746545a52fc13b216d295630787e50c2a0734a8a960a94872c3c28189b4944713e44f54a1980ca27324f5c60f07d200841f5802725b213b24d8c9b1136a142457a49b18a1a141c4cf4997895e27ca4b7d4a70a025b920e7c3e907ce073c8e4843308823ff20e7c3e907ce47140e791da92b31864472890c92a716640ab8fd8921f06744874903828e240a4a5c3cf0569252603289c08e4f0fa401083eb004e183c39384f72a62496c08449438c3224ee92994ce9273066c2f99238926b0f9c1f685ef0aad24c61db968092530d6c0f082c52f65249e2f085dd13c124961db8b2a921f1f94b8a49058d9253ca360c7e5273d0bd61f583e70dfa1b02054c63f00320bd416e80a914f208044d880210032295404988cd83c202241ae8fd506670f6c7e940a985ea0b74466863f003207fc15f806513d6071c51189b1074e0ccc01580210032009c52a809301120d742f88905035e09f412580a9152e4fb40758f6c920b0f9c1f685570aa21f547da49018db61332466c10d13610cce466813307ce23ac4d8833307d200ac01081c7144624042d785a315e22c640b7808b02ae3f142198fc2920304cc475802100325ea2199c33313d600640108901012a04cc2d788ea92070f9c1f685f128dd240646689b1026623ac0cd813307d200ac01083eb07ce0fb42f885af0b46155c57887d50fa2022ca468ff70bb605e47e5861102dd23ae1f383ed1135233603289ea91830d7c47548b987461e5445c48bd874622e245dc2cf07925d2a45cc2cf29f503764f0864d0c7e00641f3802701ba1c244e394710dde25a48eb906711ce12ac30f4873859e0d7c41ac3bd069120b6364876c9037494c30f471787724a82048c71724725dec0cd9515012216ac34c4717aef60f9c7a0866500023b141f48f53004200641f685570b5e1c5c3ab88bf1556495c17389231e521f5c7c1931b046a0264714475787d23d4c1f387458042006404a96fe8e2f0004762837d07160b7418287d727263e0c714823521d91b7e1f583ed1f263e542ed46c18be6034c26646bb8792578a312c5030c3917b615c923c842717a42f682130a464e72109c6bb0bda084c2c8801907d60fb401386c10ec218943ad85211e16267c57485db06fa0e3c000827f14ce036437780bd1c8d1b069ce86bb8b221a9235bc987291e26ea359c06513ed17b62f6851908ed1aae0108019012517b62c886052a8a17b431486a795d22bd4326863f07d60fb438086e71f163e342ed45ed8b22267c57a954515d21414302864d0c7e0064013862d0bda1c044ed80d70dce02ec82f463585724932183cb1528e22a0a109c3e907ce084c28c84848427084c30293b684270c1c2c881cb13b6072450986290d4e084c57d950b0742179c43088470c691a9e00c80210b220254523899f0112389a183c5910396276c00c8021012a267c1f483eb07ce009c070860509de145457480d701761a9c1838df51c7238d41948e428d4f0fa41f38df71c7638dc722832981120ca231ac1a9026618d2352c5ed0d3301944ed4681945603ac54e467b946203ac55146718ce22c3c3778a7c8ce31b9c3748a6a8cbb0efc96d465b87ce196c218843d23a9196e1f483e7238e11248f2463587ce0fb4a1d4591803210b401080950b2118ce59689688c47183c877459187d20f9c2b1458187d20fb475d4511936a1ba44c7430787d60fb418344af8a1a2602233c5fb0766569a217c5eb298d0196032803d012302441f483eb07da119c05086230c4e10bc7a88f530bb5119e04883e9095e119c7ba84311ea112be04883e91eee10c47a9446787d20fac1f383ed08ce0c1e31486250bb502461f483e7012213e423383e70c46189c7a08f3f2471084621a9010839f1134b61403d80ca10b401080190132073c032803d20220fa4108842f201108461f39000807b073c03283e907ce0c1c1088909007a187c223843b238d00f6225803c842301941f38847243a0844a97951b015a) (ReplayFast.packedGroup 6 0x284054872705f200f4326863f07d2008400c83e70e121aac24384890b2a07f48af84770ed2137615e92932022089c8c2447789ba17e452e42f987d200f427880e107d613b4308860f0bea11dc2ca80a101520be42ef94b30c360eec484921d060d024601e83e9012250a23a2c3e900420f9c9c0848681231f9405087450122164405487570cc713e42898a670cc62bea3abc8210e8b146c28b80910b22299c326863f0e122ba43778f8c8d5f268c377898e8cc717e48da8af4812317342e286630fa20242331c83d0e8a193431f86630a2e1c0a331c6af107a1d142e283e907d60f9c2668f010eae12841f38ef107d23bfc77a8663000200f401086871d6a3c0c021873f21ee08d44628e088d5f20f440d80e10e8a13e42ca85c5014202a41f483eb07ce1abc493875f099a3d3479b8f79015a10cc460475f8c9a18fc3af8702924f1d14289883c8d5f206c3a2883d01c213e42ca85c5014202a41f583e70db6133405686af0a3e52ec28846af8c620fac1f3883d0b8a1b6c26680ad10361d1407084f90b2a028405483e90d5e2306a5d899e907b206c3a2864d0c7e0fa400c83e70e1220847c6883d0a365904460490f88fe18c2460c6af15d21bbc533483d86fa0e143b087d707b92086326863f0e1219c47c6481b8b9a00f4a6e47f98bbe0e7c3acc8210fe11d1601e944c8dbf0e3c3a246b7a2ea457a048c0910dbd13f6785923906fa0e3c000827c87f745cc11491968427292c3778a34807b00f405480a18b5a084a01ec0a10d6e17e438684fd007a071c2ef8758807b13f405086b70bf200f43868927254618741dc8907242e17e41fd81c714311d6685083fba91e59343ff40dd949a2acc0f08a7081431c3435b8759014200f44d1872b13260ee42ee80dd25421d541f4802100320f9c2ca83fa8eb3140c01e86b701421cac546870d0bf20ee43ff897710ce2c9c17c81c70a0600f403289e08eab4eb4281850915d11ade0508727007a2c5435b80dd23460284393803d162a037400c8027057e26ec54180d90a0602f48304211a39a08448ef41cf8c62073a35bc5031375196e049882e81bb037401e80a10bbe1d6427c87270e1a189c32d85f9254618741b383bb076a24245078ad1108e071c4cd93cb13ad196e35b865b14611ade0e386b28d4b02240a1465b8bf6189c57290b30c39189e1d188c081bb02843aa80dd0b2a196c2ef80a10eaa13e4393870d0c4e146c57d46278bf24a8c30e8367120e242490b921d0ff21fbc3cb97d081bb019401e85df01421d643aa87270e1a00ac00c80dd029602843ac84f90e4e1c340e383a70622187c48392170c4e5ac45188699876a4a8a313cae5291e283a06ec5df09f2189c4fb80dd25460e941da831113ad189e47585af0b4613e40e386312c42189a33dc81b299d13f639580a08557078481a403d807a02841f583e709fa0aac91787532345189e30e8907242e1adc13a8a13291e2bea13ac3e907ce09d227ec2ab01421c9c35985f9007a1c341f583e70bbe4a8c30e8367121248743f886db2bad0aae28b80a084eb022c80084fd201100f61f583e709f2575c01e80a10e9e1bf436d84f90e4e1c341f483e704ea26ec2ef850915f6121439585950cf6423213ac27512ee219c4b8921d0142177c3f8839f1406263c593872b14c109d62fc80a10e1a523c3ff83b90e56281a01ec0a10db61bf401e81c701421c9c38689f7138e17e42ef839f0e561fc44e6895f0772516a01ec615007902860328699055602a405082750fca1a9430986268d4b09d451180a08d330aac054829d0141189e49c899689fb10cc80d44ef87d60f9c94f44dd946a4acc52540a19486028457f8274885f092c326863f074a0ae43808282855709d4521862b13d6189c48742758e1a193432383e70e76137452a84fd0d3209d41558a9d09de02a430292730bd610bc13b8ef71e1648e2277c9f314562cdc1dd85e1254509d613a82ab89fa1374326863f07d60f9c154c9e50e0648ba13ac6470c9a1cec26e8a550d3228ac59b84fd04ea0aac15482a7243109d654e89f307d20fac2778605015209d44d8469989fa191c326873b09ba295431f83e907d61a64302842f09de0aac15482a70e062a744a492190d651a6634c84fd0c8e193439d84dd14aa290c2ca870d07d60f9c054850d0d4a1acc91786db0d4f59a430f46a58a1a17e4353966707ce0fac2f984c9015a48bc36d8a9d0d4a280c49f888712820db41b382628d4f187c4839217291e2522352c3eb07ce48bc36d87488d331c34521864d0c8e1cec26e84fd14aa26ec4c383bb0d3202a435b897710ce239c2ca861f2a7e26c42d489aa8d3329544c383e90056008400c83eb07ce18142f585b10b4e13bc4cf8095135605bc15381571e1648e441e8e9489fb137452186990c0a1a9401080190b62025427e86a715ea2ba428280a08d4f073c27f850b161d13f64cf89b5134613f40e746a58c8e18fc352842d0d951a962d886a50d4d1d16000827e8d331374323864d0e76290c38680a90c9a18fc3808a550b2a0a747b28f630c3e2b2c125863f00320efc15c83a507ba09fcad781fe8bdb0eec95040dd80ca037226eca430c56137452187450bda10b42928939015213e42ca83e907d60fb430f89070d6652c44a4819d126517b63a284dd0bda149449c86988bdb1d14326864709ba))) (q (ReplayFast.packedGroup 6 0x4ec403f40779e520004762809b1c5208c401a838507160d14186839100ee3bac1a4807d00ff3d4c9ac887710da45640c48f951eee1f141f481ef1f0501de1a28f2900023b1404d8e29046200d43f487e70b9a0e1403b807f00f6086410a8e5f038a3d4c76e842f1f0611043438ccb2732315a217cf2900023b1404d8e2904620df41c5866d0cde4bc47ca96ff05ce335a1c8c38507160d2c03d834c868b3ca404d8e29068a01ec1f543458032016400f8f290fd2175c1c885cd0b8a3bac1a28f97085e3d4c03e971725ae3ac47bb89610fc619e418a8f8322c63d02217ceeb0d2a0d147cb8f2900023b1404d8e29046200d43f387e503123ddc3e38f9522b221ac48a933f21ea3ac403a857d1cbe1f0c148869f1f210d1677580591e520004762809b1c5208c401a83170d2621dc43d886d119e45647ca842f00fa3d4c1a2934c885f3ca404d8e2907d705f475843459c520d14b7f85431eed0fa60008ec505ce0b947ca85471d050f9e9c98e82860f00640ec87e90fce10f42188f831e821a743378654853b1f2c7cb41fd870a0e2c3cb834b259502a60008ec503fa3ca41188225015107f600c80011d8a1fa43f385c50ba6026c7148235044e3e0c77581d90d3a19543e9866f0fae153a054ce2928163baa050c0011d8a1f5c04d8f83046a38a2032c52d0b3e153a02dc1b50aa2154c02886790972104202bc425279100f64b086ca805707841304027803219dca7a4021802a4cc200cc02b0032071c010401980560064010c0651301006600c802b130e015c4da805b014202a40cd85f3153a1b0427c89bb0776177ca9d91bf132500660fe802b00ae261c02d80210032009c06b803d085e042201ec0a1015200ac4d185dd00ae0a744da805b007a0fa41f592af09ee264c30783b7237e26ea015c0a1015212bc18380a10ad2016c01e802b05724abc0e685f301a62a7426f84fc80570c1c2b48057007a1934323863f07d200ac010801907d619444f384f72da213c430484f90a2605bc04a83e714561a0458f8af502ae022c7d243e7814202a41f38a310aee2a8a1f3c0a101520f9c5038a910a230eeca9f859929790f9e05080a915da016c1f583e70a22511c0698900860f02842b481cd0ad207f605080a900ae0a742c88aed007a1934323863f07d219440fe89e709e2177c292861d120e242490b921d0bea240c18345f587361fbc3c285af0e690c1e02b80a101520c1c55f41fd80b60ae40fe459181422bfa2b4c0a1015212bc02b856900ca071c4f945698b22071c2b4459180b600f4b5f4569814202a428685df0d66084450c4511814202a4576850d0a22270451885e10421144605080a9076e03ac0df921b120e143430e96b90bc227da277c0890231073e1de81ce88ef0d7c945430795122b1417ac5f928cd09d62868211877246fa06ed09d2fb646aa06cc3bf0572491202bc0210c8e016c1d282bf062207f493680a1015200f400c809301b2583c0e385df00ae1dac7f784f9148227f40aa846680af191c326805b057e07f4328863f01b20e94050960f038e279c054872715da0bd42ef83dd07020dfc01e83e900321b243aa861d120e486c02b859109e21f443ad827f260a07fa06cc0210032024c323805b074a0afc18881fd24da1c9c31f836503fe5c2c1aa80210032024c52e8a41147a59d4526821101ba036452342118b5224120fec05b074a0c4401e8647077e092caea40918bf2189202dc09100b613e405080a903fa01944e389f3236a17e425789f6840304ec81541fd814202a439380912b6e016c27c86b30bf201944e385df0c3a242490e81fd28e21b6c27789e0839f0d7c89f40dd948e09d44c540d98fae1642048c511033602442f892390032009c06c81c7279a0284054805b0c62177c2fa84f90c3a242490e908b014202a42ef85f500b613e430e8909243a241c90b921b0e4e006431f82010c9a1c241f480210a3618240e780950b3a0c1c23b83bb2ab206f410886af011a40247ee856901b90846108808d203918c605485df0bea13e4338861d121248743f8839b073e29922c2c3bb2a7d14462c2819b012217c491c864d0c7e0fac1f38703099a06bc49a88eb00b6243c2ca80a1015217d430787d10cc609d428845858a2e016a2c0c5df2c71150604495428a23144410844dd8286089c11a918a8913022c08d4487a35e24221fdd27107f60894b9744358d921f821f6c3b912f10be60cb83bb0e8d07f690e81fc855350f400441cf94ce51c4574405b839e00f41f483e70a82016c2d7874484271b243b5405b839e193431f83eb07ce016c15441fd8fe2546c1cf89c680b7016c0e7803d07d200641f3802701aa150202dc1cf012224e42fa83eb07ce48bc36d805b0b22165405080a90422142431881fc84231fe44c741fd87d20f9c108405b814202a439381cf01220fac1f38a6715f617e42ef839f00ca276c91789390db61fc44b488e70bbe0fa41f6861b0b2a016c2c085852b79073e05080a905f21d5417c83e9004200641f381cf042647748e58097201e10d40fe42138c9a18fc38441fd95d2299c00c802701b24c4c4cf41cf85f200f436d81fd0ec6073c24341fd8db600f40fe87690ce107f617c86470c7e1b2c00c863f03fa457c01082f9012e1374109448794ce2ba43758af485f3121c17c864d0c7e1c1433891f6890f) (q (ReplayFast.packedGroup 6 0x496c6e440e38bf217745d585030c3a24244718907242e486c250861515c22b743288c9b032e0eec0de950b291e556407180e70c6205340a780e10e1a1e5c3458d2f27925ddc05e841d092236cc46d84b3096a0fcc1f887730dc651aa328c5f90bba140c30e8909108e59f40e38c2c8c9b211c90e97268c8f154ca7c854e88c311843ef463f8a5a4ca2318d50b164e5034a4746258e1a4aba2fac6db00d5164e28c939c8b23211c90e9091246e1fba13cc7330e5a0172137c26f04f20e4a2bec017003e024a2b4c10d1359029630792b48033029402680188acf1eccaaa45618d9e1a8402e44c9822618840d544038806033c2644547aa5e546c05686db2a1114ae1dd921b242e542c3ff80e10e1a554a27ec60327d5137e2fd885f0c3104c633581308033006491244c780324662260c019252d12fe00c951e827b006409e433f80320cfa0afc01902bd12e600c97ce895f00643c744a9803258ca253c0192b49128e00c9570885f0064865441b80325b8a1fbc0190f750fae00c93b887d30064afe40fb803203ea07bc01901ed0f9e00c95f2872300649964345803248c219bc01926a10c7e00c9556860f0064a34429d80321c7a10cc0192ae907f600c94cc83df0064a6b41258032498a054c01907ed01fe00c92f480bb006432a402d803200b201ac68900ba197c118803500fe4f041ac8eb927c501fe344865f04624b8a006c00d0f1501de2ef85f92552186c1b392d480d7177c2fc875880d34dfc0da406780023b2c75a82271c11010e0338f8300ee1f5c0338f83008602a403b85c50ba639ea021c0671f06010c7a980770b9a174c03487cd0fae01ac2c48f7700fe10fc2188e2902523d0203fceb11f2e0e141c583071dd60d4c18f8ce680d3019c7c180431ea601dc034806b8f9a1f5c7cb85611eed01a60338f8300863d4c03b8cf100fe3e44346806911a221f40928eeb00d6083c78682890bae17343f288790ec213b2092c5cd0ba64d5c050c5930f9e162a034d2ed08363bac03493571d6101fe00c8cf100ce3e0c0218f5300ee000476287e90fce17342e98697148a195432b866f1e823bf446492ed1dd64d5c4b0859280cf010c7a9809b1c5211040008ec500ce197c9b2931a80cf0004762823503f9010e03b80011d8a17342e98067008601fc7c182291dd6258c19b80a10b1901fe02180a900ee1f4c2e285d30fae154a021c07700fe3ddc02187d71f05010e02181ef024a3d9422993371c51049603b807f1eee010c0928e83043221b4491886f125e019c7cb84d91f220d14260829d1c990d1634280011d8a197c3f486b529ce1cf4a228f8c853b0004762865f094212fc7c6825b0e3108660008ec5007e1f547ca41ef80fe3ddc02180671f2e000476285430a8a3e547418f19250200fa092c04300fe15147bb404380fe3ddc0338f9700ee000476285c50ba63d0433481ef013638a402187d71f060494758963d09b21aa426d8f911dd6397c89b8e4d103e1f542ab412582ee3a0c0008ec50cd2151c7ca88bf24923c62021cf0d1eca026c71481ef1e8201fc7bb80671f2e37cc3f487e50432393467b804319de129c25484a31f1a09dc8a087090e0e453465f963d0ce61d4c7c194711d623e547c889690ee23c643fb88d9124204942b3852a808707bc04d8e29043239340008ec51e8219a402180671f2e1fa42eb85c50942131c8ad8277229a495c7c189230d0a43dc78c873d2ec23e5210ccf651e82175c2e280ad022212ac2648bae83df3d040f78f83089a07f20f7c07f1eee1f5c03b407f80fe3d040f7844b03fb026c71441ef8032019c7cb807f03de3e0c34d87e90fce07f4522865483fb16542e285d30cda153a0f7c0011d8a3d04342844924aa4b02094c04b259101fe033807f0d3607bc2ca8eb102f607f203fc59500ce3e5c0008ec50b9a174c03f8f830cbe04a4a778921122a0864758858d265e258c775421980ce01fc0f7c1ef1c5216540c281fd9d0615343ec41ef80fa4e82094c0671f2e01fc7c186850b2a01dc2e685d308aa113c7148f6500e6136433a84db08563e447c68e5f0b1a539c19b89211dd624541488063041d01fe00c85950fd21f9c337865523325514522859d14a1019e03b835500ce027c7c14067a7623ac403b87cf1eee0004762807f1c524d8c77582290d12019c094844f08923d947a084d90cea136c7c88f8d1cbe1b3439f8291274904a603b807f1c524d8c77580011d8a08a4039865f27c6248c43687c91f2a00fc1f3407fa7623ac403b87cf02fe3dda03bcf29013638a410c8f8300ee01fc7a993b107d501fe0008ec50cbe08c401a844103dd01de0008ec504323e0c32f807f00ee3ca404d8e2904623e5c34281fd068a3d4c220931b02fa060c4908eb11d064b3c09493db29ed07f610c8f970fb63e0c79480011d8a026c71482311dd624b40fe8877089a21b47a092c30a9a3a0a10ccf29013638a410c81891eed086614e807f00ee3ca40008ec5013638a411880350fa23e548ac886b122a24b4775869d044101fe03f82191ea60d16354809b1c523ca40be81891d6258f47bb4219803201fc0ec87e90fce08647c1869d085e195210cc0011d8a197c04d8e2908823ca4118803503df4c6c0c4818312463ddc741886d22b2151c7ca407f861a3ca40008ec5013638a41188035070a0e2c775834b0692) (ReplayFast.packedGroup 6 0x35e23a847f0aa9026604c81db03ba0f5c343409984020b9c36d86b70e32026453d86e714d20e9c4e285e70746298c1bd81d70e020d4453a8357121217bc9eb925d09f229b42fb861c8133035c364809881af07640eb80d68e331c6435b4099802e007c04c4719874e0b9c380905503ae096c89e4701802e009406a420185ce1adc1eb83a3040228cc3808a6284030e9c00b802504021c6406a87268e3307640eb825b0e311c9e0ec81d720923e74113903484030e9c1d18017004a03544c48681138628ec00b80290296080235bc1db03ba1a1a173cf0b247e0b9c35b47199fa644cc11591248e030f5c0ec81d706ba44cc7f4822722e51ade1d383a312fa26542f3877b2a350b9e785923f0c9e19048d4870322ee145c1d38017004a03541d181d903ae15f41eb86b7206a41248278225138628ec17396e68d6f07640eb86810d6e04447f48fd3044a3f7a343cf0b0725131e1b184c6850b193c32081db03ae5df438082848c5b1ba44e244eb94f651c458544c783b2007c01481dd077a1a1c382445d908e48742a34357a43a211c1cd96d52f350d4601480170396052c0e481d9003e077422e816f06ae0d444de8a1b098e13ac5068363106913ae0ad8a5e898f0f6c1ec870500ee28321a8c029003e072422e816f0b5a072c275870906a2131a275c9a712fa179cb4083bb076626dc2b38998898f072c0e4845d09d616b42f487090c0a5514263862c89d70dd41de8726898f00a400f816f03b2076c01284c71d8213aa1a8c3db07b20f4c382807706a2274c38c923f027639e2393c3af07a201dc4e98ad30e3f179cb4044eb802e007c04a802507ae0e9438280d52d8a1c640aa835909d51c66569859b158d131e32786490c82194c2638f0b2e4648fa384c5ad0bd2164a291c52304251c160ec81dd106913ae85c81851f810d5e014801f08ba05bc2d685e914122ac40ab8593132a005c00f8357154d11762d685e90c0614b4275862d08ba1542371c043126513ae2d38603003e00a4a2884eb09f9117632080171d7a11748b2950908210bee09d82fa8d83497424b80430d6b5d940d792bc8d671e8c15246af8b5a55121abc0950b360d5a189c60529c10b962f494da82e7180c2d393b680ef1aa40b9807700520d440ed801f03ba3ca41c983c102da0b94504417380ee0d440b983130d133ca491f4313803e00a41e0816d137a0b960aa83d3220505ce09d8029002e1aa40a590dd00ef00a43548351003e0b940b68173078248fc18983590b8a1f9401480170296076456181870b465d4c76d8785062e072403b8ab6862700a400b814b1d050b9601480170d52052c1a881d903b60774172831307260d641e08a0902aa0f4c85b43139cd20c5473142e586a20b941898317062a192432981870782446491f85a30fca1f0c755431383b2076c0ee81791d120f041c942e582f21aa41a881d903b607740eb83131d12439c1c982e5075e28244e7818721fe16b434485e1156d0c4e1ac83130d5228244e781870bce4464344c5a30b5a2ac44a98ab686a3076400b801f005206740cd86a902961a240b686af0d6628240aa8e8f1d0e398418b8183030e3aa46ff8e9b06a2538c3e585af1d263a5c74f8439154d1ace014801f033a1a240b68f2703b2075c35982e51d0a0c5475946b39cce0c5473046af8052007c0ce868902da005c0cd86a9029628344e98aa5027639b4730818102ae39dcb318ad28d5705547474689870606740ec801f0052077434446a983ba075caf8469394c604ec4e245838f7e160a344c3490d0f5f8c1a54681946602e44e14679878a092c159819b075a0e4c16a82d7004e031c066802c8ceb02f405d8c0485ef0bdc5bd86e7170119c63388fc72216060c85d46718ce23edc0be90d88ce305e40bb8ff28cd30464424861c8cab021c5d940d787f628ca00dc01b0022035a318c609083a3be22bad065212104f62fd85e10b3a250a071c5090c3d01a6b4584f1029a1c34b2a40578caa2eac0e38c9b0bf604f4318890b10a2241c90b921b00ae0d541d3819b2b9e359492d8dc90776542ca4795592a7e06f4070870d0f2e37040a693c901c6109c20e8dbb1b66010c2f984970b3a022c2ba8193202e04cc034413d838e326c0cd8adf09f22eac2818dbb0be6125c33a8dc90fca0f0ca42860f0e66496c403872d1aca1df4338940701a634ba073c8490231015e0e38c9b039637145d586691a5e19c46b2925b1b92015c6dd850301c6039c6e04057838e326c0e58dc5175619a469786711aca496c6e483bb074e33ac04485fb15be17cc24b86750c62550c483890d01c2486c90b884515b654fc0de948f2ab2046c6e0814d0e1a1e5c0568057294a06d4110938b027a0cc49cd882e8ceb125c1dd85fb09f214246d98675037e54fc0708dc10c12107499146758bf6486c433890712ee523c38689191b82177c339c5990c3519c62fd83b7257e03acae782451b76219490d8895120e0a64318870d09f214246d98497123237042ef8599296519a60e38c9b039637142fd8bab074e57dc6b295cf2436241c31884f90a0614246dd8db30cc7034ca18465583963712328c70d256118c62ef861c8047008c00e84c089bf1664aa443f38bf6573a156c41d2b79009e12582ad247a009c13e43f1892e52520a7c60721dd039e2ee81570b32137c1db83bb1aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f120eec5fb0f89070e92d802880ef15a41ed83d9061d00a632983db07b200a41878568805308041ec83db0c9e192432980290e76070c3c385df012601dc54f8a5b040a2b8a03bc1dd062e0c549958285038e01da142c7f9144d024e1ed8f27012507764cc8a8b04ea2b7a0b6c59f2a8900a60ee81c3040200a40e181d9002e007c0eb83db07b220844688a3e8053007c01483db07b20724410878702da3c9c18a8eae83bb194c0ec81d707b60f64410856909d607742be8e0283bb26240ee8a368387194c0ec8017003e075c1a883db07b21c140e18569289213ac1e48e03147226240eeca570aee27e20e1c64f0c92194c39d84c706a208040ec81dd07b60f4c1ec870506960a140e681c103860fc21e4c7e5079248fa1a8c2010ee60d42329c2bf040117162ef95c4897717142e3923e861f1aa41a842018c9e192432081d90ca61a044f383db07a60f64490887d131a260c4c8839f032e0edc25d8821012648fc4db8eeb061e0a444cc82012ca912ee4c6801703ae00940cd8ec31e4e03544be8e4b0eaa12ec4ca487d87b20f4c1ed8017004a24b443e923f033603544e48e4a90fb0764775887d1e52089451b492d8d02194c320864f0c92279c1e983d912420f6c0ec80eb125a024c91f8eeb10fa08944fc492d93fe005c012819b01aa26f405c8e4a9243397472f923e8d0324843408923838e25f2340c19d03b2005c01283db07a60f640e38093247e0354775887d1c9a089434049218fbe0674349c017004a068c06a802907b60f4c1ec8755247e052c72686931d051f7e0d1819d002e00a41ed83d307b21d5491f814b132a04ec7414689a42e486c30087df037900d60cd803501270f4c1ec8688806b066c0ec83d3006a0f64775923e806b066c01a83d9247d00d60498a51006a21f2049c1dd2e720d4201ac7e514b6010c51989890bf21f1452b86c9008610b400b801f1f06024c01a8e288f8b14348da47bd829a1ef21e6c3cd0f8923fe51986810dd2419a3fcc1d9141a27e43fc8a0491a3024c70147dfa8c655622a8c52d0b3e16321c7c33f124d0e3629685a326825b5c2c542b1857a0ac2159c6c900850ac6395802f0c1224b42a8852d0b460ac4159939512425142159c2b10b461ee41e293410566492c4688379071a0e3c3ef402f8a5a168c3048425005d1f7e129930901ee0cfc36287de8aa314b42d188ff0f724ca4021855091ff1cac30489350aa20e141c782ae8aa3168c2a885e90625154649680ff020a154449181cc8aa314b42d18609033617c44938125210a13a42a8849d0b1200bc47f49358a5a168c9ca802f2b9924b639583bf2ea9249e2f881252ea5248eaa697d70a5a168c3048921057a5daa490d3952ab9243e15c971e90075174a4e88028d9f1dac367876c920b006c049445b8d62023422d4343ab2a1b6c728433d86860cf41c9490385aa5262480c67d12f514be297893291d72584bcc45598fba15643f147bb8a5a534225ec411097a12dc3dd47f799c22fcc6848d050ebf1d7ca6745cba1b605dc7fa44af86c212ba201c5cb0fed0b9e2f782e684df000413743fd8be6100a020c04107f923461bf91c090ef0d64b3a4417882e21da467c00120fd2316023944889fb167c27e48c1874a57da011c015004522fe1de847680cb17a403248bb86c222ea1f3c38107cd1b7e02b8c2c86fb0df436f44998dee126243ec0011d8912ee12d84ba861f0a44187487b87624b3214fc36b053d082e1b5820a90f30eac82544af878a12ba43bc6a3292d12fe25184be90df0e7cab9486d817a589a42fc39f2c750d161b0834490ab0eccb4d4081820602021fbc3c907ed0f9e1c783e6907b0ffca0842ad8a5a168415642b587860ad241ac24b2f85131e0e384c69043076c0ee87e507860e4a40fc08b09fe404240dc2c508c51fe63888205231d1fde2e884e30b111f562fd92be8f970e649e547c781265c2a3e2c607101111b623684f08f7714e42ed469381721a4a3c7c3f301d621523c3c1d9074a0f4c7758ee9247d15d609d85748ef71e243c386368ee70ea41b086a88ec30d8c1a5475f908e242426f4759878e5d7a393c7850e4d1d5e3ab970903551d5e05c80bb14d11d560ee81d7060a087c18147538f2e4ca23a3c5ad062518fe3d8863e8e8b17ec95c44eb833a13aa39ad017223205dc87047338bbe186a393c13324451c662fc87fe8e0302e40d246b780864972275c7e5079e48fa23ac2e12f8903761cf9412813303741b2809906ea1aa21f6c39f0dd2141c72840dd88ea02641df83bd07860ebc1f681970bf603745618a8115c62a7c1cd8245058a205c43092b881bb0fb404c83bf01ba2a1c1de83bf15160f0400f802902da05541ac83d1221d03761f684eb291e1c3404c83bf0782076400f802502120372343c59d2d6113ae1f6897710ce2c9c04c83bd2d9a26621f6c4750bbe02641df83bd07860f041d789ff141228b45068a05073e17e4162824507da13ac4af94710fe2285436d86870ffe25c478497c48d0f1c34b2544eb9e1222aa1f6ca05145a27fc32786490c821c0c39d8a2707da1c443748f8487db0b141cf83af070a0e0c12297c507da22ac4b8895f27ea13ac92e8b1a88eb0d4404c83bf077a0f0c1e083af14ea2cbc50f8ad715262adc162819706af5f14430969085cf147cad94201829a1c1204ccf0d0131) (q (ReplayFast.packedGroup 6 0x11742b645f58e0a24ca22ec1570bee0e9c0e387030be211749e681b5141604cc2fa8a170bba1f7c30d45f58be20e9c22e81b502664f3450585f50fbe187a2fac4f90a1220f4508445d8bee02b422e8a1701a6280440484f90a1a14245148a11073e599424b96050bea28ba404c65b13f51f7e48588510d0227ea22ec3df07c61774281845c8adb15b435447058a620c7a2b6c3e107ca17dc2b6882312161cca354c1bb13d21c1459881bb0d52071c51046a9837617fc35488f910d226bcacd925b15291c160dd85fd038e1c1451047578bfa0ed43d1815b0fbe0d6416292508e7309143294703838e261222ec9590965115e1028326879b04344d741bb8e06237438483e507c2072c1e68b2315f2072451789b90bfe055c2cd856d11ea23e446b886908ae06ecacd84ff0a1603845508b13166a181405343cd91ba1c240e483cd143a284441089850b36179cb328a290a16119422b8a1708ba23522b9c3e507c222da1e6d2b111ba1c241e68aeb13c626a42f3808b2cca1ce458e8a8f0a1603ac47f846512ae50bc56a8afd14de02b41a286ff2a110f360a787970bfe065c1f283e107c6055c2b988f111f222cc43485e707991c0e3ab882107761c0c3ab880911ba1c240ab81bd10c6208c35481cb12451c0e3ab88dd0e05202646e85fd0c02278c3fcc1c714391d5e2d681a303921fe4aa287568ff306543fc88092a8a285a404c8dd07ca0f8c30083bb11662184aa288088ff306541f283e30ff217f445985bd10c221742c2967d13091fe646e870915d628743fc89a891bb167c46e48ff8762055447f47f989fe18042f287f891bb072c46e8941128624e449389f10a3a05ca493c1c907ca0f8c0ca85e508ca24d44c289b90c020eec46d87c70a3a214c49391ec9287250446e81ed1282237441086e7032e0f7c1f283e30bc612c447088db0c020ad44fa494189f205ca3fcc3df07ca0f8c0ca80bb0ff124e63848939128259944d9494189fe5994579493989421d5cb328935936627c4232c3df07c6119246ec6030e1207240e5954511b924b684885e72679237657389df142e268404588dd056a14b458987570c020eecab187c710a6249e0bd909082030e6c0804727a43a211c84887272459154630185509247278c2cd89d892431ee432748dd87be0f8446e48ff81d64dc408c48dda02e474499b91e28e8f17a43a348d18116402a45bc64122d9115e1ef83e10116115a0f6c3df07c607b243ec6db0ec504061ef83e30a0a1b9c45b9486813b0ffc08087852b1e540c36d809d257921d63c287f110931b6cac7482f908e59f2410c1c9039626fa404d53f15f91fe646e84b28d6b278c35a8afc8fbf0f941f087a30ae51f1e0cb83e507c616f443481bc80d301a407081bf285a219c3cb89772c26146420e878fa70624621e6c97f2b9e272c39c83cc8f0f1ec4994477dabf6277a3b9c41d13c51d5e2f385e313bd1d56373951a83db1b9c0f64069883a01a2382c6a911f221a42c247038396278a354c3e507c2055c2b646938c1a5142340c08906ba064a33cc3a325d5196e30f8849298919568dd901b0456462a329c3b128f90a2ea0d828b0549192601785f103361074324464f805e18242f8819b0b4614b42c493290c93109c0219085093a127c00b464187c60f94459462d87423942080c5ef020248b409989692dd25052247c6c90a3e123a2e2c07912b915f692e9420812317740484569817a0914b18886e8ac319546c944eb830e3eca26ec0532c39131e302851527690e3e28694be802f005c1c744bf802e249a00cc017003112ee00b856084f3005c13c44b9802e19e2257c0172c2d12a600b84be894f005c3be433f802e0cfa251c01710e9057e00b815e885f005c25c441b802e12ba1fbc01709510fae00b84a687d3005c25143c9802e10ba1c8c01708350d1600b83f6866f005c1f5431f802e0fa207dc01701f50c1e00b8390853b005c1a24219802e0cda0fec017063d07be00b830683b3005c14e41d7802e0862092c01703f902a600b81ee8133005c092405d802e02a2016c01700b9009600b802c803f0784a3d4017813200940ec8017003e075c3e3438382f6061c881435182f606147df41db877248a204cc1d7004a02641d281db04fe1b6c1c18351015a54040e389c2870727e401281db03ae02641a883a5015a09fc36d83832a02270a1c1c02501320e940ed8f0b1042296c1a880ad0396034c52889891492171428180910f1e241c51b83bf24e90d4601281db03ae4e3c04c431783c241ea18acfdb062a46241139018862b08d41148fe4861f0554142c2052201096e1c185cf1011070e056931e828720bc8c09149044e3fea06ac2252315025e8dd918104524522049c39f28e21bbca1c40779f46096c80e402989ba050c898822f22dd009601482bd004900d630185a72aa1009603b802903b2076c0e18285061e00944db898307a60ae4b7b898d12be0022012c077061e14342ef80290c9e19040ec8017003e075c01283db07a60f6415c809309761c0c01a80d511fe45c4417862d0106025c1d095970ead00d6049802905720f6c0ec8017003e075c32d8034861f076400b801f03ae0f6c049865b14ad0a16014819d061e0a1415c81c70d2627ba187c7df12450a1601483cb033a193c32083d90572071c91f87030d2618b47c642018bf2) (ReplayFast.packedGroup 6 0xf8ca6589090c3a13e40ca88c70b2a23644b4962f0e8222e4b478aac8e8304041b785e10d7a21741b381ab076a17e41f283e32996242430e819511b225a4b478ace8e072bac50887bb15911b4e1b781010bc20f941f181950bf2231c2ce94cb1212187446c896912e21ffc36987030e822bca381c6d30e060f941f1836f0202532c4b885f90ffe17840ca86bd10ba506c48484df0c3a23644b487570e831d04a8d4757963a2af458687538f2a586a369c3e507c60dbc08094cb12e217e43fe87970bc2065446c89690da51c0e1f283e306de0404a6589710bf21ff43cb85e1032a23644b487030da71b4c382c78524591c0e1b785f9020217841f283e32996242430e9561032a231c2ce84df09f216544b88b1d0ada2bca369c36f020217841f283e3032a17e4463859d0d7a2174a0d85950fba1f641b286c915511b061b785f70bf22c8a35ec10106de17840ca83e507c617e42de46b7867e1f6c362948300591ad63da87ab00590f36080819507ca0f8c496436f837604044d785e707c60f940808195079a236c42981010376021c1b7454d876a0a2a1e6c1bb079a2cc43008a210bfa2c5c08080871572506c42983990a5a06542d194d115b20ed416288ab03760f345988601144217f458b80870a5a168ca688ad9047a0ac454a824514ee0afcb578a5287e35a7c0af4391892e566213cc409081609e42fa839107e256aa1e6c1bb2cca0f321b7d41b1571042e20e84970a26213a080c36f0376040451081c713d104062a6836f037627a42f8819b074e26bc043810102161adc58b410b86de06ec4f4854d135e021c35a8b3107760e9c080849715720e6c085859b2a7e2bbc43095810a26581490e96288a9b0dbc0dd89e9035e153235ad665047915360dd836f135e1534086456b82aa1b4a2a6c1bb06de27a40a383a70be226bc0e38a2102022ae41cd810b092e1ad4b32908f0a2e2a545988a7728224af4122854d15de0be42cd82c5162e2b641b197bc8203065c0dd83e507c62c142b586c1152a0404b328b310c021af459341018376040455c46c18ad606ec5828ab90d6a04060808b288d6b06ecb3282b1057a2cc458b83110eae2b62324c60d024a071231fc5132c0900662968631092e5d9400c92bc86df0dbc08585950b3a16644ec89e30a5a18fc3c389f48c7f18fc1b7897e8c7f0dbc2fc810b0b32278c296859d13b2165431f89bf0c1a53444ea83b50ee64ca4a288797029a1ff44b98977114a239c152809113a21e543be463f86de042c2cc89e30b3a52bc4ec458ba96a55b22b6c41d0ffe1ff438687970f1d12ce06480cf00491186296864f0c9252b4ade445d8b3228721b7c36f0216165422e859d0b32071c5178a110c7e287222cc50d08b226a222ec5fb0bbe065c320886107c60f9446d89070c3a11841f9850d0b3211745508b3505622c8a230c9b90b320ad44d4445dacca496c54d436f838e042c2cc810b06de17e42ef859507be0f941f083e3143a065c1dd88db1166234c483897110c218743ff950b09f21c3407080f513521fec0488aeb15fa125c35a436f821616542ce85f90bbe0f941f1845d0c3a241c46d81970a5a11842fc85df0c3a241c90b83e307ca236c1b787530ff911860e38a1088035f4c242840107d111760cd84590a5a13e4304845d0966140c4ce89b30c92193c36494af05623f842c584850f7211844c244b38c1214b45868ae705621b2420e9329295e3f842c584850f72285c230c04b123a5364092445d8a5a066c360445987be0f84280850d1342267492e83ff083a3cb2085c45d0ada118408584590bbe17e41f283e30d52231c1b792a90f2e177c30d890d11ae0f7c1f08703038e1fec508852d0f6111662ef8704821711842b6845d03762c5c0dd810b2a962ae41ac892115b1042e25981bb038e28841dd8601033617c40858ad902aa1f7c3e3410b837612cc4d781c714420eec300819707ca0f8c08587f911b619043e388d310c205340bb8b27152a182452984592b622bba22cc1bb07be0f8422c86b105622ca23fcc5f103361f7e2b586b7ac1a1ada085c1bb135e071c510819b0fbe15ac08544b38376071c5108601033604cc0a38ab920e62b643fc89af0217065c300864110c2542c1f183e511b621340c988e103760f7c3ef810b021e12cc58247f9837604cc0e38a210c02051c55c907315b2066c2b587df8b460d8c78b925c8847497424b85170fce010c17380a90b420ffc21147b18b424ca22b9d25d134111862b6845d037611842b982b5162d15ce2ef85730e0b1aa43fc45738f62193a230c56d0ae606ec2308b308d530f941f181970bf6231a2b9c1c7145d15b60dd89e90bbe25fc0dd89e90ada17e422e83df07ca0f841f188c70c360dbc0cb8907121a4a8495489bf242e235c38687970ff627642b989cb28ce27c43b9851b278a3d0c28189de8ae7278c0cb89bf0c1a0f7c1f08773020e41342c48f2b08e213c2230c5fb08c115b64fa845d056a278a2b5c1bb0bbe178c5824461832e0f8c1f285df118d117635485f70ada05340ab815b08ba26fc4ea83c70bbe5acc1b189f50ad61e5c89f8461073627422b5c5f707ca0f842b5857310460dbca50446186c6177c30d85df07be0f941f083e3120e242448688db243a235c3f7878508c227643fd897e88c30f7c1f085af1e8e1184798445d8d52))) (q (ReplayFast.packedGroup 6 0x18744848847299e047a030c123178601845c680ed01262302030cb4705ea25c490b921d092e546c36d8060824703b401d8b5d074a0f0415f83dd0127024c08fc365173503b65be8b47068e2ee40768bc30dd246d4a8084f90a0e02b4a188bb081db00ec5ae80ed2a622f12076cb47068e2ee424b80ed17861ba48da950109f2141c05685bc81db00ec5ae8611168e0d1c5dc839d032a1b0428b9651242e223c5c683b9048a1ffc455870d26f2038407640ef8b8a1d8a076c3b90ffa00ec5ae83c105861e5c12283b90526080c18d8761174d030e364895c81272d1c2ef94cf108e242430e861b09f2165404e955e807700ec2fd8bc10126496c5c6814f078606dc2b3830b174e5b241878b6a807700ec5e081cb01de2f0c5a383a101862184423921d290e151c5dc40c38126159c95c8ba6807703bc5e1845d0bbe00ec06189070c3a186cab084f92abe198c5dc40c38126183c90d92b9112e2e9a030c5df10a6241ca97861d015a13e4947403b80762e3492d8092807703bc5e18b7d023e068c4d281cb178217ec0808245076e0e7c0cb94130012257c4b3921b1156222c0df81bd10be244403080ed024600ec82180c283571e14424411f968e2df42f381ab023e2e6c07784c3178506ae5be83471772024c2fd8bc10bd64ac4b3285150e5a2f0c3749501015a1fb4a84411f968e0e7404980ef178648cc4af896712d2222c90990910266047c92d8b8c823f486c1d18197076e091442f81bd1156077c161830306be15ca077d665012710845c68bc5063a2f0ca48897710ce542c07680ef12e2487442387112caa024c12b83bb134a047c5a381ab17360e6ca4385f11772034c0e58bc10bbe4a8c58387f0835726940498257063a2f0c5e28421171a1c44b2a949112e2211c90e897710ce542c07780ed023e2d1c0a68975112a0eecac68bb9290e0da414a820310e615ca08fc1010742179c84881ab290e047c01c880c863b024c1d282bf06221aa2049cb7d08422e345e2809317861ba4a488971243a546c00483e5168d024e5be8421171a2f141dd8197063a2e6c0498ba7058a0d5a049c31d08422e345be8353168e09145cd8b7d06c62dac0f0835d012645245dc9317290253a218ecbc508422e345be8353168e072c5e085df073e0914300836509e22e9c18e890712be186cb1c85950f0a15643f187038d922ec218ec3bb032e486c90b831d115513c65e2836516fa0d4c5a381cb1782177c1d3839f0c020b3c1de83e3149e487448394712c721fc430e8bb90f0a1b6c27c85f3060a40ec8634353873e10845c68245178a18041dd8197068e2ee428b86c12436485c45595a30ffa0c74a8587ff058605343cb8ba701c21c341de84f122560d4a360c85312be54bc841951a8d7b0e8c167944f07c515ce0aa8ba68a570d8c2d944218a560f942b98b9b073614ac5e286010776177c35e8bc328262ee424b86c116fa1ba400491b500d6257c27c85070b2a486c90b8bb12a161ffc1fe80e10e1a2b6c27880f508420094369c13f2ec91b061df824b0572565493a86db1d991af615e83a72c7e0d8c354c1b7174e19060b896fc8a5711745e08b470ae62e6c5e286010aba2df41a38bb90a56179c1df860107760af409d941b2d12214c0aa9275174e0de418845bda57a2ec22b9c57307ca2f141398bc308b22df4004895f243a486c1f19691174d15ce5e28b4708ba2f0422c8b7d0c020d1c5dc82730a572f0c919852b12bd11960db81cc88bb06dc98344598572100e1b2969687cb072c5e043e390c225c4aac95a30f2e05340e743cd83922f021b7c2bf0621087e15f83a50bc62f04b328bc50bf2546c4af8969242e239c30e84f909f62ec418886c9174e1dac1da946c83db100c84241bb83ea560a080c6bd06de04040dd859503da16642ce8b2315f214b41e68b132c36087cbb243cd83da1af423289b883db06ec354836f03da0ad422e41ed8376165408083a106de17840ca83e507c607b422c85bd11b219041e6885d12d22424099952f245a1fc430e80ad0f0a1b6c27c94610da511660dd859506de04042fb859d056a2bf41ef8aea83770dbc08085e107ca0f8c0ca88c70d521af40dd8a2f0d8206744dc84651626497402183e18b420f7e289809c83770f7c08081a3037607321efc36f020217841f283e3032a231c2fb83a107be0f840f685732a620ad457e8b1d0bde116430f8909121a211c90e88d72a5e1fc43fd80ad0db6565c575457386de04042f083e507c6065446381ed0fca17dc0ce8573135111661b7819d0bee141c22c41ed86de04042329531136614040f6446582020dbc2f0850308c91b4e1b795311342143458646a982020dbc2f086a906de17ec08085e1032a0f941f188d912d21c0c38286d28e070dbc2fd813307991b4e08083a1020206541f183e506de17842fd88d912d25154080836f0bc217ec1f183e5032a16f442e81ab015a1654a8986411212187427c88d912d24a3ca8d810106de17842fd83e307ca06542de885d03561904484861d095a1b4c1d98acf117a533c55646d382020dbc2f085fb07c60f940ca85bd10ba06a40bd87c68b1716542c546bd86de04042f083e507c606542fc88c70b3a1af442e941b2996242426f85950da60eec1da87410e051d5e3dc81ce8e8304041b785e10d7a21741b381ab015a06a409985f907ca) (q (ReplayFast.packedGroup 6 0xc5c19883db07a60d0c19882bf00760c3401d83f310ca22540758318861b0fcc4328845076e03ac15f85fb032e0c34b328d471a0a0e7c3ea82450a8202246f186d90a12044c2f981fd2b5a5492198c3430bf6177c01d83f32436241c30e83310a060d3a1e6c6fd256d0d3eb32908f1bc50cc61d38331068759946bf433180760fcc432889501d60c4418cd6651a8e370c39c8d04862f599465a421381d60edc2a041ab839a545401d81ab042604340438da1073632c41d382bf062e35ec12583bf106a377c2f1927512be1fbc3f887850db60c442f8863506fa09fc0d7839320fa4fdc2ab4317857e021c6d08cb107760e9c5938863114a0c446df8d4906b20b1419082051a01084e0d581cd0076084c18b82b904960efc18c9275120e0f3218cc24b057217e465983cd0a1a242490e83190736100c6454319a90e0d0c6544317874e177c18b83bb079a0c64483890d07b6486c90b8845164e568ca85834f291e55646be8ccf029a0384344870d0f2e143404481cf2256046c6aa96d1015a0d740da937d06610c661e6890724360d3c1e683bd06c60c621e6c5df0bf2024430e84f90a1a14246f086631ba90c662fc89071212486c527921d164e0e1c1678d7d1aaa14341cd8343290e35ca18bcc7d04ea32ca109c5f9035607341d3803b057e0c5c12583bf106a177c18c9275120e024430e84f90a121cac1098dca8633177c1df824b057e32a40488503121248741b78c970d321c3413995d519161afc1cd94530ec90c5e0d581cd00760c642ef82bf0bf20c5c1a7921b10ce241c4bb80910c3a523c27c85090e1a1da43b586fd0d92372a1a7cb272d22358218cc1cd03560afc01d8c7d062e0f3464b4317857e07c61d38310835700ec0d581f1021909666d08d431a020224b1641f1839a0e9c0f882bd04b205c47674259857a0c420f8cd43073e00ec0438da1196207346bd8b2701d6091417c886110ca0b1444388951b7e21bc1de83631bbe0a7c2f98517092e340448d802118920d7418b41ab839a00ec2fc81f107fa0efc0d583db063217e401d834f0f8a340c12c835d06b6368caad8dc084b300ec2fc87c51a0602241cf8ffb013611b490d82592d223702236c5df0bf2241c4af80910c3a1fc46f084f909e109661dd81970d12293c10a82c3270224dc455905904b245221a7c3bb0bbe17e46a28cc10a1a02248b4861d25461e5c483890d2436220cad19691029a34ac864834f1a3e080c1cd835d047e1cfc8d841ab807617e40f881cd0632177c1fe846d0f8a06ac2958dc12a9e0d64b5889071b4616740488dd52b123782295cd0306ba556c6d141ab807617e43e281ab0c8237020d5c39f007617e43e285df06c6340c2d98089120e257c7f480910c3a186c2c087f1013606ac6f0446d8bf23514286861d120e486cb48852b1a550ff62fc85df06320eec1fe87c5073e35f4a4d8b2701d63784430921b2966125c90e89070b3a1fc430e8dd50db613e4b0243fd9a261e846a2431998da1f1465941f1839a00ec0f883db07a60af418c83fd0bbe11b41cf85470ab2333c1ad8d608ab30eec0cb8b2701d60914a16887b29661e5c2ca859d086a36ba2a3c421199e0d74aad8d5488db0eec2fc8d13198203ac044942d2a8652cc3cb85090b2a10d469a43fd98b60d741ad8c8b2ab6325a18cc03b057a0f4c1ed83190776177c1fe839f08da03ac210942d296605c43cb85950b3a443c21a942688db177c01d8ccf01123fec04d86c908da16543f087e30f2e1e14aac92410b0111b61dd94b3254246dc070870d208211b21fec3bb0076344c66080eb011250b485394b31ff61e5cb70859508690c6615e83db007631b463e8c5b293602246548ffb0a2e125c04d83fd0d92512494391bb230208a41029149192e21cc0fc41f1839a07c418c8355074e58fa278c3ff0db6232a18cc3a7063110861dd8197164e03ac122942d0f2e1b6218cc35500760c441ee8171075e177c18c910903020554a7594b2863331f464b910903020c64b2f41f1839a0e9c21081f0835713e42ca81aa88430c44139817100764424278842102aa36242618ce689e331b46458c5b098707840448467a27a11768168ff0884300ec6958cc102aa177c044965508ce3f3c38684f90426026a0f8c1f103990f9636d82e683e30e9c1888171233644241b2950f02e2442401d81f102aa0f36b578c5a83e300ec64b8d2b19ce3624075808903c242747f881f122790d5e0e795d9117d0d4e1b2879528960f72197d2df0fe50c763078060863732dc95c4061900e1ea41e4403b80762d740e4803b16ba01840e38b4680c301845e085f9178a00ec5ae831b2bc2527c5be834717710c6e5e08b8d00c217e45e2803b16ba5acc5d3853b16d60d6c102917906070f6c8c0421f87964982030c03b16ba0f34030803b038e2d72091d54d020e024e460865d00f60cba030c03b16ba01845e28b470742024c5dc94132a622f0a049c5df168e048c5e1809309f2141c5d880ed892e03b4484811f8c36165404e40ed908e4874a97974f2a35024e0918bc300762d740308bc501be1c345a385df0c3a24244868847243a2094848922d02661e143a58b6b0d6256045d840618c2a03b45a383a100c22ee4a098bc3043e1b6c15f809309f213ec381876c812718540768b47074201845dc941317860e9415f960f0bbe) (ReplayFast.packedGroup 6 0x17e41ef8d3b0c5a242436d8847243a533ca979091245a347c05681330f0a0d94184903b27a90476076811d004d047eac3967d1a75047615e976b24ce5944b50954d0e560de403d83112c7e08849ab9141254d03b601380ed038e00ec06f870d0c2643bc3d796b30a764ad42ef83c1033a599408e850d023e0544b8083c90e5a258412483a5050235546b08d73058a0d6437f82468503258432b803b2e020e8428687af0bbe488436d8281051e0c341ad820506050c3667c8cdb058a0d64123c2472f650a3eb0791a322f2469c3e7888d040a46948cf859d08290a066db8d89092e19ec2ce84091b5e144caeb4249aafa0e8468f8d2b1a760b141ac92212f661b6c123c33f0812077c33f41518a1a1c3487787af256a1f942ef8c29183a0e6c1ac94412442027c1e4872d18761b6c374849717fe0cfc49985ef08120e949fb867f22ce133208fd665023a00ec28680df0e1a184c95a90ef078206741b28a6b023e0f244b087930fc6165430f8909108e424409996370581047e1b2850d256a43bc3f283c912c21e4c3f185950d4e1ba43738bff18765ec4b1b411d8c2643bc3cb96b31afa370408e811f1b46214c162835911424144681411dad6614ec30992b521de0f041b283c912c20474b1b81f51a065e3c7e8411d87820b0453540ed804e00ec076811d038e05420f2c39b282505460a8815989f214342818509188a37846ea85af013905462ef8151188e369449d83de82a317e430e8909108e047c1088158823f368ca678c44823b047c1d2803b01da0f0415f81c707ba0c441aa81510bf2047427c85030a1207941238d73079a35aa123c3b9048e1b243b6876b0db61c34840951a848f00ec67881e781365aa20f2cc3b079a30ca08ec5f90bbe18744848847023a056660794cf1aa904762ef85f90c3a242442383b925461c3408e967d17da5abc614411da43a211c0ac82812a5e4244a67922d2a3641f40568133023a36620acd67f1875054608085df164235fc6238da51a0a370c0ca83a1299e04ec04483b1040a0b14429885910ae1b5cbd988ab1142220c44f815902a2079c1238249064608fc178881d0d0a1dea08fc03b0bbe047c0f281c703850796147850d1a89070e18685f9188e55f46f7411f838e00ec07681e50bf20f9427c85030a12070c0ca83a1023e561cb0c94f10172530442988590f0a198436d86e10b2a222c1718d732b1e35aa171c101242e0ee412288ab0ffe1ff412e81d50eea1c5417195a8823f344c1dc811e838717e42ef8c0f17fe30ec61983b9073e091424b86c9069e186c2ca9605257a0cc436d81c287cb17e401d85df0c3a242442383e52b0e533c68f43e58bbe17e430e8909243a00ec6078bff29360ee41cf8c3b25461fc428b84970e1a184436d931483cb35fc6238d471b4a0e84ac380b9048a2164445825d03c23412076c5df0782079427c850d0a0614241f283431bde37846ea85f9038e03b462243e583ca14341f28def1a8a17e40e3830c87cb0794284850309f20d940e383e51afe303c6898d6b0bf2586436494c10f0a16543f143e587fa100c6a38de31bae53c424b83e4880717e41dc811f2b0e5864a6088530f0a165490b93cf0fb9047e2fc83a10bbe34ec69a86c9069e047a1fec5df188e30cc5ff85f907721b241cf834f2d7a186a1a7c9071212485c90e87ff0fe21c3443e41e5838e0d941d185df07820d3c0f2834307be241c484890d242e211c90e944f110654bc848951b059e02b409986db2af2077c20183fd1afe333c6b080890d320d6c39f824087fb0bd468283fd1b85100e6be8dc11a060ff61ad82052e190f7e2ef861d0c3e17e42ca859d1bde375cb8083df1bc507961b283a303c90a3e6a38d13042235120f2c3a1032a177c0f285f9297e18746898cc11212243447383b90112513c42292a302320b0c147837283cb351c6829587017207921a7c5df0782303c62383b90bf246fc30e92a3188a24343868611108a29ac5f682bf01122ffc08c949b01c252ac61d4343857e29aa198c8750fdd0c5e080839f0776177c30e92a3120e242490b921d2ab258e43f887710d1619843708916861b1f1462294bf2c3253c41a394c109f214243c286db1bc21654ac78dd485af25b448442af859e513a137c35f0d7906ae0698634804f009c01d810d004e06acb328dec804f06aca8a81cd00760abc186831724b617ec2ef83bf074e37bc28687c50c3a351c483890d04960ae490d88452572370c68280890232046c07080ad255e48f413e802705ae09ba18bd25b19690c3615781ab039a00ec186831707860cc42fd85df068614342bb861d120e486c95c95f51ac10d0e2fd8d7d1a06084c27c85031bc20c7406985f3280d0cc601d83310bf615dc3e28d12866300ec6be8d4507e603ac1db824510ca2254a908298863335f46e08d0302aa081487d43179afe15dc6f7430d996a0f0c18683db2bea316c63e8c972d925bb2186c3a718b6022462d8c7d06225ab464b42af839a0e9c0d5830d062e00ecb3285fb032e0efc15e8d05011207c46e183b302aa4ae41ad886310ce214445281910b2a16746eb82730d9236941cd82c510aa0dcc19087970486080c3ec82af0f221e340ec41f1857a07c218bc2bd196a5ccc18894a30b7e17249b58729077e0af43d787a90f9e1f34aea83e729a61d92186c1ab039a)))) (q (q (ReplayFast.packedGroup 6 0x4ca421286ca8ff7334c1f28c5e8d7309f43fc897a8aa71ae42a947f9850619dc13e45538b461fe4304819b074a154c1ee83850a5a17c432785db11d6127435a45538ff218240cd852d0be2193c36887c90a9e154c48095ca8ff318240cd83db0a5a168c2f8864f0da223ac35a824f0daa577a3c0c21502d64e422e9c5d30f020e4a2ebc5d71232010a37fcc8318ea320437f8c7a8fdb14cc3c096490059095635a82552c911f7e3c085890b1a109c93547d58a5a168c83b47c78a0208423ddc76b0ed21afc0f747b18cfe0cda3c9c7930d8a1f8a03ec52d0b1201f49a047a9805e12a23c7c5f917e51e1e6568c7b04ea32ba3becbdf07e630523bdc52d0b465342354c5a310e2168c3da86a88eeb125c28b84ec8ee7013c97d410b8b52042a203c291230d100620384848217145c304841d0d9210040854761863e1a9233fc19f2161103620681f783ee19fa352c6a5019600923a0c07524d1191616d864504411c3e2e090c48dff17e40f246f78dfe1bdc01646a58d4a009220ad45708291a4e2d186928e0b126c04c4703ac3a16de83e848a8807100c32a4167ab6a468a073c0e70c3d049600085b68157059c092807f01551ae6069819b0d711b6628485031ba11b5e36186c700591b4e21287b50b1d1b368db910f02fe3fea360c5330b191af6296842f0da11ae692e839100851aa6296833f0d6a10247f346a580fe4fe2345c5d32db6010a342c5570059198e16a83488aaf14cc3c140c7818e155a230c5a308c1195e3cb864e8c97092c15d827c8c8316a42de4637840a0c822e4c07f072516f628d856c8b670b5419b45b182ee43722b9c179223115661c8809a8aaf033401240f981f21c3c41f86b88a8f14c43694541817a1bac131452f811214ae1ae8190843323ac10c45238cc20caa0ddd67d24a60242030c60f00c2201c4b086ff0f2606ea290c63d0c9513c63ee91530fc5131e36d965286570cac9bb42798fca184c49985310a5e0f3c13c448fa63a2442191c8ad06450c0e181832288db177c30e88f728e111a6423921488bf1424a5f4415a0fa1332201c2372c010ff6b8e967c87cb17ec41483f287bf1b9c3748d3a87af0ae4395851d0ed2002c3b543cd8cc21e2c4a6830e87931f9c948436f8fce14ba195c92f06550406080877a86d3040440a400f8202003a197c10110390cae08088de8647040447d4319820218da187c10111d90c36080880e8607040440c424982022042123c24d02bd08fe05695088063092401841d58eda1b6c0fe832e83a714e44994031804e1abc01840d981160caa005c2bd1e1619ac1d288c104964abc06c86f50d3a573401687e7001500c60188747004d047e3b586bf2ba9029e1d2836e80f31b9cb7c4031807601e401380310392029c08f925b047d047e08083a1032a15741dd811f10a62174909921b242e25acb489559291e48b4a8d868b0d9a19843b887a712a2230c0e981d506e500c601d8079004e0c3401882470392029a123cb270f4221844178de0806301e40188026847f37bcb808de2806300ec0e480a7047e00ec0e4814f0616029c30288970062036c1b48de12afa34ea11fc23f0176378a018c60500760c340e480a701d60f0c958814f112e0c74185896110060c8c12385b1006236dc1878cf8806300ecb8083691a060c640188271120a1a92123c03b061a029c075809b06065b041b48de11b6e091c6e54369ae0202ec6e0815520610c8e28c84e101360c0a186cd7d2e0235ca181d0751f5a022ca1340a799665c046544079804e0c0c186852103921814b329545188e01e415e872b014e1dac263846b0b8901e65ec86010776125c30285210bd600ec6078b2710ce25dc3ff870d2956131c9d4912714e601e4939802508be14e40d0804309d10c3601d8027060630ec28e830d181e0af4395803b0a4630cc04d881e861b07245ec9665188e18041dd85e3164e03aca4d886110ca219c5ff921d112a25dc15f87ff0e1a1da436d87f106d20e6c60e86271852194c5f64303804e1abc622803b18761b9c0e48bd906460c341818c46864730ec01d8bff0e0e036c05e9066861b1e8460783bf0572092c93a895f290e0e6c22c8c1c860707245ec92b124b61c3460782f181d61b9c28292ad0e920da41b39226851f0914437428181165f2a12cc08b2e8909260e58026847f37bc6f185051bde35fc6f185e30dce08fa123c08b0a1623fa11fc0eb022e2104421921b11c64ffcae741c387fe16bc2474159857620d20a8c6ef017a259c4b488e511ce11a425a411d87620a92076c0d30721009e0768027007604740a88deb02b20f040ce85e7074255f40438d431b420e9412582b9283621744b587f10db62aec13f839303be0b0cbd9835d1a010546076811d004e05440acc1c7188505462f396a10076021c6d082bd1a86054401d808707ae09620a8c2bd062234044948dbe823b03b40138d7b038e00ec086803b1886021c6d085e72836215c44f885110b2222c4418853114204ec1d0811d1a860e9415f83112c1e34046df835501121a0410282c520a208fc2ca82f10f2e1ab4be8411d874202e4122825d03c23402076c0ed24b603b4013803b023a071c0ac815108b20ae412583a5078206740e18c47183a17e41cd81072a9a394404986db15760e4a0e1c96d12120f7a0a8c1c31a8a2ffc6a3850d2e02) (q (ReplayFast.packedGroup 6 0x1e5c386814d01c2162a146c5a905190e1609d968885fb0e8417e8908851b14b4304841d0a361b2499497d3090a101435a83e9241d07de5b98b8b03ee2e4a138c46d28e21bbc2dc93a684ab022c07341f78bf211b2055c3a9015506ce3738d4c829300246f440cd977a2efc3888b8a80534c3425d40178c2a00a400b82b9074a0efc1ee824b0972208c0e64017802e0ac401440178052005c050c3a505720c4200bc0290c2a028408381cd020a03fc15c83a5077e0f741258365019a005c40c95d4802f00a430a81cd0e6e1cc400b40cd877e0ae412583a50c6a2aec13f80cd03661294ae381fe814300a430486152a2a0ae41d283bf07ba092c957865d0e6e0efc1b285d324964e5405040d792da2d02040d2590b6256f2022d54b039900a601482bf0c2a0e140e68029057e0e941e083dd06ca00a415f84d30052029c0148615057e0e941e083dd038e168c022809b0102035c35e842f0f9a5e2a06bc2bf074a0f041ee802f0b4618340e3852d038a035c36287d30f52191c2e181490f9a4be41c3828282931d3c3ad956481af00bc2d182bf051a09540fb876481ab16745db40aba43a11a2037cb632d622eb2024d6c7093100a601480458c1200bc1c6403d8e224a82014c6152a2a00f40228609074a0c4415a852d0b4600bc02482ad26522474201802900de231406b87c907f500a620e85a3074a0c44014960f0286552c0a287028093010c92e8048805316a420e83a506ca0f4406a85b70051012630a896f0a4a468a022c609056a012432a8497005e0524941403d87b60f4c30a9515074a18242e4852d0b46200c47586b50fd21274be681cd007a026c0378045126e025a01ed5150b4614b440188eb0d6a1fa424e97cd039a497412787ab0f72050c095827101560f2401e45c9856a01241d286550b921d4c39d4469a8aa11a232acb6f16ca2da45b8860b8bba1f1a2e4c5df0b9117563888716871b58241c645c996ce2dbc5b28b710a0e08422d8d259243d163e3f497468a9f2d845a9821116c5100e20e91350805152693f937304fd100e20e86092cae100c99d86d489cf2f2c2808bbe89730cb406986b8895342640878fec843b0874a2e869d0ec90f2648e82ac83e70ef41e44161ace659ec0b04167a53a4f1a0b0c167213902ae0008609033a508c0e280ab072605840f982da894b182427387b0842b0ae432e82150971069e15c824b074a069a24fc2150cb90fee240893707f502ae47481610c92127c0554499a71624dc18444738c16202a207ccaf2d6236f2206cbf12cfa33f204ac52d29ca0254037c06f00e65142201c41d12b5058e0b1890280930e9430a854f0092092c15c84a4834f18d43b9827e825b1a7436540498b46012201ec525007901261d28049034e04b402484d301360d9409683a500920c442a7860908061b1435f87cd0fa612a429985570b1a0e1c3ef81c10c8e10343ad8283ace20a0a206d02527ca58ac3a7827e8807026c1d2804906225a1c1b2812d0a9e1854017828d04aa5e2c3b281cd010207da12ac6f504a907de0ce802f0c121c743a884d9067e0df4be987a90b92103c0fb428d8eda1b3c12ac42f067e1f62096c3a5009204b40d3c6150a9e583a096c54f0c2a0734304812d074a0124188968706ca0ad40ce83c1034e10742969451265205840e08255051a4c34b6842d1a2f2469c114913c834f0f0430a8525013602040d3860909c2136c0e084992fa61b4c409858f0dee00b43b087c90f9a10320d3c609038a05843b080d12ce504b6096860900921854296802f0292545449941498fce1bdc1be412d8a9e18540e68365074a012418883c1025a10740a480d58f9a03520a4c485091a012cb4a412d809225bc04d82b50a9e2024407403d825a1ed401e412d8fba200c33685d10d96109434b884e81ab1b1c36193290baa1fb204bc09701aa08b41199130825719542018ffb045e4602024c81f0a9e04b42ef83c1074a0f6c306819d057e0ad430a841d2fa616c435686d70fd21274b248829008a14b439d8693210a4974a68879505a2204427b895b0e1a13e423981490aaa02ac099812b015a050c406874b127e251442388e7034e1e3c30e4045893a093cb4a8481008a01242a489189053105c9ba8ec888df20dc7fd846f236d16c609683db078206741d287e30f2a1cea06ac0d522dd0bbe2d8910e825b026c1ed83c10c1a067415f854f056a0e94296802f1006534410e915311d61f8c35a87950fd2093cb24825524ba0bbc0968015102625bc0ff8fd1101d208ebeb890e90430e6c610481f8a9e4c1a40ed22d0fd631043738c4c89d74114453818909d5206631c90c28b930e941e088e902c20b6c2e448158baa174a408c1c10399203e407859d11a1203e5f48cef037633da406cbf119fa06ec68546bd839a070443845538c1a088ca3c85888a9f154c15f8385870a134e30485a90d92146c20e876b0eda5f4c39181ee870b154c84782bf074a134c1ee8381070a066c29685a30be200bc842849d00b60cfc0d7854f24fe09f2269c553057e010c84786090336168c2f8864f0d7a42143e6876509a61db2146c52d0b520e941e887c9051a0952404c0891fd51cee20e85a90c1214b4a289329025a202236ac6d50e752026475880890071f743f0866d1005109e9818075084e163a404d6490d69200e30487e10b12) (ReplayFast.packedGroup 6 0x2e0c2fc862c896b2ceca0d8b74892700bc19f448ba6661c3a08bd279062103e615a835309f603e4280850316c103e627d8353002e03e4639829b16c503e606680170b7a17742fc861d121a2094422890911c6221c1448633091602f4ab586eb04c2046c14084b5022e1d243a6865f010a124c07c448b802e17742fc861d121a21142de86330bba17e430e890d104a211448488e3002e1854627808909de046c07080ad0d8e0e9c37387490e9a1c3435686b12eee31a424885d10b8616a420e84b1036a56f41f788c5091518ce638956b18bd16f62ee85f90c3a242490e930a89f70d4c27d850309ce52bc4b744fb86a613ec00b86330bba17ec30e890d104a211448488e30c2a190405e956b0b7a342a320c0170bba17ec30e8633120e486c95c8d31198a1ee42ee861d121a211400b80890236193c2c546338bf6177430e85cd9212487436944fba60e177427d45bd8dd612d408b8749092203843869776836711b40d945b188da313a2c0c46d1a61154e2368c6689f7195c8b444078e565da206ec6df01ba2fe2201c15507660e121a9c2b101990c661af846884cb0ec4102889883ef08d4b5541bfa99e42446cf813306a503961cf86ef2ad2030442988592dce22ac445826481ab0d6c22b40cd81aa033407282b51af1039606a80cd171603946bb801704023442072c0d5019a039408cd6651af1039606a80cd0bf2039423081c718f5039606a8017019a34445c58c0d297e0a346b440cd8bbe035407281bf019a0ad46f48bbf0a1a0f9408c41db8a1a18cc00440cd837e039406a87f5019a16740ed846103ed03361dc87f525420334afc81f7838e1e1a0dfc0e5002e035415a81bf1bd22efc6a0957d188106fe15a8017037e16740ed82751a7e07dc61f41db8bf20f245de80cd175e091410881db005e13e40708402837f0ee42fc87f50c364a8448480cd0e22211c69f94a9187d039606a966501ca101c5df81bf0631101e07280d5080e167423081c7051a327a203c6572cbd0c66afc8119838e32ba072d66501aa039408c42e3a836347208cc01701b62efc6a08c41037e52a405c884720c624242d486d90c3d039606a83b905c6101c0fb80e50b3a0a3461840e583ee27741cf8245077217e42ad965f0c364a8403589071212243438987150dda485c90e88450c82160461894030ee2022c08c8319061e046c07480e511fa02dc19792d10f4d07de1cf85f9032a52a4b0c94f1017207da203c3b901aa1854296828d0b462ebc2ce965f25421e5c0e686bd10e242ac2a9840685c717e400b83c917fa0a342d18d330a121674b51915514fa1e143cb85cd1a3907de42988590cc21b8444582e2837f16741468dd082a3354ca0d8c0c81ab177406a84f90a02140c0fb825709f625bc5c88151068e257c4b48b4b2436239c0df850b838e2d8227dc1f701aa140c27c85dd09f60d1ca389665167a48745c9838d038e2d4a27dc1f704ae035428184f90bba13ecb3286d30a160d1c4af8969169a486c47381bf038e2d8a27dc1f701aa140c27d83b90bf20d1c1cf94710dde257c03592170b2a1ff42de87970c9e2d0a0dfc5fb076e06fc0de861b01c2053435141f781aa140c28084fb002e2de41468b8081ab03540fb829b817a09c62ee827083ef0a6c00b82b503ed035614d80d5002e2dcc68b970117ea0ad468c85f903ca552c686429b81aa17742d8829b07ca526c33dc2b5002e35346399701038e301214dc5b1002e0ad45e58b83053646d40e395ee8b93071c98545b1802e17742fc82110c3a242490e815107ca1ae4a4d81bb038e300a0a8d4711701035600b85dd01aa19ec15a85b10d66054468c45b1802e035433d809112124874a388091120e17e42c685b124364ae41dd85c91a1d19eeb3281f68b63071c631458d83762fd206ac017056a163406a85b1051a526cabb45b18bba0ad42c680d507ca005c2fc83b90122241c4849217108e19042d881c7293647622d8d67d293616745fd40d58b620a3406a45b1802e17742fc83b90c3a241c90b864108da4da22c6c2b5002e187c48488470e3a19ec2c681c7293657222c6c5dd07724a8c0e385dd2cbe1e5c30686150a5a168c2c694d10d7a16c420390aa8cf7187c484921d056a005c2ee86d32cbe1e5c0e38017056a187c484921d0da617e4959867b06ca1e54af2471d8c3e242490e8847056a005c2ee871d07ca1b0cb2f8797293659f43278bcc8e3b005c15a861f12124874483921b2bde1b4c1dc930b2572172436ad2b316ed17261b185c88cf72cec33d8b748da751c45c146c7817a47a2361d47118e51ae6a388c708d6751c468c46a38b2a5dc2349c75503ca301a345c59d18f11a262ce8ca68cf3079436f4675a89e2f7a32acc912f1232ea326c3a110411726344912b0b91174e35196088b9b0d943ee45c9a42e486c30494b12b4655642e887bc8b6f2d2cab48b808b1719d45a680c117050a6e5a68b8305362f2a25cc3ad0971142e36c936689770ae49f840198b42006203cc5e300f1116e285845a80b7174402d4029a69600a217fc19b2f99049617f812484f3067413c44a58b9a1a2a24ec3bd0cf10f461da83d08933005c018406d80da4e02234c2b92d2d01063328040880b0e8432643fb8c12434a02dc5c300b50f460ad86b28793005c5bd438d8bf625c443089092ab2523cad1950b0c36))) (q (ReplayFast.packedGroup 6 0x6440ad8c2f0f96363a049c5dd01222d3401d84df1212211c90e95691706024c3aa8bca852316645b1806f06a60c645c94093969a137c484884728362e8498383c10685008e0118092834f1e8c9f340d7840a5a0a011c1c70046035c2818091006217742fc85990c36241c90b93f512162144484921d071a0e9c0cd8553077a069c35c821106c60a4415782cf26ba106ca32969f060a04cc092825109824c440a6818d011216c2157c50308da0794632429188da318a0d3c5dd012200c41c685f90b32186c483921727ea035c28180230aa6243442283a706c658fc2d8956b18c60ee4b2f87ff0f2e069c63282cf043f073c45f802100f64c3cb9a41a78c36242490e81a68047071c01141a787360a443f7402381ae024401885dd0bf2166430d8907242e4fd41c681a70046116410f805703ca321210fc4590a0617742fc80910062166430d890d108a242490e8907242e0e3410f948703ca0d9c3ff870d255e03842778c52843f092c1df83a70336323c1cd81450fe21b6c55d82150b660e4a011c1a701ae140c04880310bba17e42cc861b120e485c9fa838d0046015c1088c768047024401880d7034e140c2ee85f90b32186c484921d071a0e9c0cd83bd06c6087c64086ff0dce0b3c3f596492c8e1e140eb8023039e22fc03d816e843f17e404880310b32186c4839217071a0ee413a87ff2ab6186c484921d191e0e6c3f782910ff5069e06b8503012200c42ee85f90b32186c483921727ea0e3415f80a72346146c0f38c5481af024401885dd0bf2166430d8909243a0e3406b85c90a0200c42ee8599071a069c28540d78bba17e404880310b32186c484921d071a172404880310bba17e42cc861b120e485c9fa838d01ae024401885990bba0e340d385f9038e17745b0854f03ca0c645aa41a7806217742fc861b120e485c9fa80a701af071c5ab4093812615ec2cc85f90bba186c484921d01ae140c18094711675035e2bd85dd0bf2166430d8907242e4fd4484921d0126036c98380d7034e0f2410f84b5055e11b460184fb06c6521c0f287eb072a2fdc3c2954d0a6e0b3c1f844b58bba09d4a4d8c02843f4c1c2bd8093043e0af417ed6cb0621087e2fc85990bba186c483921727ea035c157821f29362fe210fc2af0bba597c3cb8363043e0bf407988bf083f58243ca971285fb526c5fb42af8bf24acc2c6421f8bba17e430d8907242e0ee43ff85dd0c36242490e949b07361fbc1488be0834f17742fc85990c3620bc48440d78bba186c48488470daa4acc25a841f1675024e2c3857b0126140428182fd1695024e2bd85f90b32177430b8907242e4fd44848587074a4c1c0d3821f0572035c15c85f90bba185c483921727ea24240dd86df0dce024a10fc5dd043e06ec36f82111811087e5d58211170d069e2fc857b0b32177430b8907242e24249838091055e0ae41b1804f0db6024e90e85f90bba087c3f8404f86320ae412583a50782067455d8635034e09fc1c9801b2f4a4abc02789370126052c4b28670843f0d9c3ff870d043d0abe2bd8587055e17e42cc85dd0c2e4c1c0dd85bd06c6242c4288909108e0e941e0819d059e591cb2481d701e6053445c8133031a02245f18275081916f62fc85990bba185c484921d0b7a17463498c128b7b17e42cc8617121248744238907242e0ee413a87ff184219343f7840d0523185c4858851121a220c044868106ba19a4175829104710abe2fc85990bba185c48483a5055e0ae418c896d1696079459f42af8bf216642ee8617121216f453e8363243a1d541578b9e8b7b2d2c1088b3c8b0f161c2bd85990a0617e42ee861b120e242490b93f5014e0c045a045878af64c1c1e080a72d4217e42cc85dd0c2e241c90b93f5057e161c0dd8c0917ce0ee404487ff2d560a440734587a7ea16642fc8b4114fa0d0c5ca457b812200c2200c5dd08021b0a273d4711a2d0926124883a88c3358495c8c7c88030d4c35943c988da2fe21c6c3bb12a50bf617e84de86a70edc4a940cda43a0022048c2b5071a005c1a98091019a2efc6f48d41038e14342ef8c41295202e442c8845298a33fa066c0cd071a0d4c0488461038e17e400b83bf01b610041e481072fae1f14273456d81120d6c0c844e78bf2177c30e8909002e18545fe8d290d321c34bbb85c308090f268da83c88803183427c896f020e14dc20e85a92cae1924be984010e621b5a230c0cd071a0d4c04881c7002e34fc5de85f90bbe30fc25894c1297e214c2ca84f912de485cbeb856d076a36ea1c6c38d056a005c1a98091177e32bc6f481dd1a810e3600b8353012217e41c6846118d61f145ad446188c24c1a1c6ccad08c2005c69f8bbd0bf2177c61f84b1071a52fa258cbbd295234fa248c8f700110e3627c88470719119e0f08466890f2d14a0d8b98880f2f5ca0d8c8885c7121c30f429b85c62ff2138c107080d03e62c3857b0fb10246066925b012103763aa967d1701024600b80f9019a0d4c04884f90a02140c273896f0bf2041cbeb81c72cae2eac2db870d076a55ea048c091038e03e2048c353002e09c414d801706a609c407c81b7019a19ec3bd85bd0122242490e88e30bf2005c2ee861503761fc406e839b0d322fdc38681072eee12442e184b107de1f522dec01709f706ec3738c0284e30bdc27d846d0bf2162c13844fb9676) (q (ReplayFast.packedGroup 6 0x506c1d283f51b3909462ef802300ee09442bd838d195a0e3401181e5120e485c17a8c7b121248740048c6b27ea325448688450bf20c645ad8c890a1a0e6c72886db1576085407084ef18b109462ef807700460944206838d03ca32b44838909242e211c90e93f5080e48cc64a8c6b07520fd2128c5df0046024461d8ca91bc20e8412883df283642446cc813302f6061c45c836502e2443a1efc5f910a6211c42e9217121225aca4788810c3909461d085ed00d61c441ef855d1ae5069e9fa815b034d01de2ef8076837f5adc2b64077837e01dc0e38077074e02440118de30b3232bc207835306c658fc6bc41bf80ee06fc0118091006216640f2838d120e242490b921d27ea071c0488c9504e6029c63d8c6b2cbe58e43cb8785039e22fcaec88bc837f008c0488031071a06fc0f28907242e4fd41c68251038e3252128c38d014e071c635836318b20d740f08b5b22920224b9041bf838e32220b0c795012501de2ef857b260e008c0b0807683670ee4b2f88b50f321e7c0d9416183ca242490e8907242e16640ce83c107460d94139834302c231046068bfd27ea597cb1c8c270f2e1e1416781cf117e1f6cb4f88cf060905861d181e51212211c483921707ea54bc0b093f5037d05865d280b91a5101de2bd81e5121248744238907242e1664983802304a2310460d93f50736309c03587ef014e0d8c36d8785090e036c14d80770f2e597c60682bd020e058203bc0db0fba1f6c2d793871862026c04580771fb90946a0d8d9f27ea361c053841a824b0494128802488370a6cac38486837f06fc15f8d412b0e2efa206cc41071a2f5a200d2950d76174c45d43f182764192194c2c507290c3e19f85af0fb1091e3d9929506c2091a049c3a9033a0f1c1b082cf28ca5a7c18296492c8e04940eb809285ef214415742cd90ce25dc6f2428586b215d20fac7952afd07962fb867281bb1ca494a964e804707d401181e501ba024406f870d038e140c2ee80310bee166430c8909121a211c90e88252a62496c55584e7293659f4601411d82b604720fac02303ca57840f281c7004659942ee80dd0932166428185f70c3224344128909243a211c0f28613079e5acc87780df063a5b243cb870d12c259f40fa82850ba107d61b281f5012e2aac20642858bba166428185f70c32242c428890711420a140ad82af07620a945f242858cf2305a0f2c0dd03ca140c01185dd0122185401885f70b321864484921d059a1c1c14286b90dce47dc8fe8525111a11f423f847123ce481c80e832923ad0a162ee85990a0617dc30c8909243a241c90d959b12a60d9c92d941309cd0796011925b0046126498396650bba166428195f5290a079438686e70d4d07962cc85f70c32242c4288057055e1fea079c2af18ed03760f28285038e008c07985990bee59942ee861b1212487442385b70a024acc06e8b3a850b079407985dd0b3217dc30d8909243a4c2c01196650bba16642fb861b121248744a9836705ee1fc20f2c1e5061e0a121cac3b108d90c3e0118091061e071c2ee803b0b3217dc30d8907243605c41ca84bb22590e561a98b5702b60d945a7833586b6443a187c0910046599498385dd007616642fb861b12162144484921d120e2284187815b2a6a0cd43cb835b064e06441178365013e46ea19acb6f0eaa2ce2187cb410eaa2eaa166d66500450a16011925b03ca008c04882cd007617740e385990bee186c483921b078605c4896835316ae2d3cb64815b05090b36048802303ca00ec2ee85990bee186c484921d108e241c45093070c26599416694cf21de2cf45a08b390f2e056c1ac8456859b2e7c3aa8b3e84b71f943949733100a096c19a42478e421c6c35b41e5abea008a0d9c2cd061d03ce048803a8127091c079406f86e20bb2011c0910046024c018806f03ca0e540e385dd0b3217dc28186191212487436181b312a60d9c3f843958126071c049809100620e9c03781e50a0617742cc85f70c32242490e85990bee177436184012d620af418885808523055c0c841e580de024401885990bee17742e6861a80df024404980310b321774037829103ca1164aad8395038e17741f843958bba17dc2cc861b121621441578d6706a6071c64e41e5872a17dc67081e51a150e560e380890bba17dc2cc861b12162144484921d0caa254c0ab836703220d74a098daa852300c42fb85990c36242c42880a7038e0a441a18273075e0e544a982af19390a4605385f70b32186c485885107e202241578c9d1b1e055c295406f8bba024404980310b3201bc5e5841b052111b61ad8636883717dc0f2406f814e01ba1f8cc612d6233b21caccd506a63182157c15b0ad901be0e3806e85232e840e38290812702440498503055e162c1ca8c470b32196c5f943958062137c48488472a5d0abe04985030bba12642fb85990c322424485884710a20abcb3e8301985e056c2b68bf2855f0abc2ee80930932166428185f70c3224344228909108e0e541808bf307923f32180c459077a177424c85990a0617dc30c890b10a22434422890724360224180877d09de0384474814d031a0f2609988b8872b024430a87f70a0602241808c4d03ca308a180c0bb02350abe2ee80930932166428185f70c32242c4288909108e0e940488615057e4c1c1e080a70686583c3fb83550112) (ReplayFast.packedGroup 6 0x50e095902d01361b2404b412b82864e1c09540a58d621d2a01cc301007254c400780618c260f3c05290ef00c21ebc18e91530dee09e4a9b4487aa5e4244916951b015a04cc3c284778db6132a18fd52f2a3602b42634301807254c4051c3a3079e0d94bab40598772178495492a10f321e7c3898058807300e40514295863e5cfa051c1c70602028a01ec3b9007a2d2a051c0a3001e0d941e0829501de29aa14ac0310b320ee42fc800f078218543998907242e1ff438c82950f2e1c3423b81cf1022125c30884f3254a144ca3c40a381460c06285800e8147071c0188b4d001e177c0f2890b10a2242490e85990bee1e540518c0501260c02051c5df073e1f143f88c4d0db6028a06bc35501ad10262818026879b2d2c0048b3a85cf1bf413bc61105cd04beb028277257903be28b84970c2206742f782990f2a028c9e286f90de61d7425187da818b022c284811a8147145c24b8611033a0a64243973f01de4f1201cc039001901662fc85e10c36242442394c12cfa17e42f0861b121248749508195074201ac3f785790a4500e627d850b079a17842858529006255244848847243a242c428852b0a6e243446b88450bee17bc30884a1032a06741d0952f21221fbc3f880ad007204cc09a87850db61b741c893d527ae010c1f7840b081212f449985f5025e149c46380a3115e125441880c50a961a9402c832f15ee116c52c454b94fe34e419780e901b114de5e583a121221fbc0998785117a37241578d0a8a57530c0048bca879b0ee42fc85e1032a00c429492a12cbe186c38987150f32242490e83a100d61fbc2bc83cc8a531664018450b833a140e92e80430a03144c00cc019055913ee2f084e700620e842cc95491212211c90e952f21061fc2173c517092e0a6417394ab0eea17143b341b38b3204861dc8245073a17840ca95492542597c03589071212244c38987a30dda22ac4238579036604840d444e78c22067428b925d0532175a198c08b0a12026c80841419b0a4fd46b2412fa2fa050409793ae85331c8c24b836f07d202a420495d6852b0bd436f93f51889093612693f883a316bc19840f1852a0a640e880f0899709e49ea44c1a11e003a25dcc0527ea2fe225ac7ad290512c62ca87dc89371e54a5b44878d9216bc3ca85ef07fe58143ec84850de61be4251447d8c1a1d4c29686e288e71d4c6ae40e38b3a038a214d54b004d08ee16283b12f8a152a11bd481270e1d92117d13d270e40b49c291a708523fc2116c08f1fa9082610482950d0608ea115c22f045608b411b8fe4845746241159018845f46e47fc822f22fd11c68069107087a400a236c05508210fc61f88c6e88af31bc1f88c8c86a3407c1a890b702fe3eca20dc69f00590926008814a81e3018c12480f086d322c41b4440f99ba0b14674440d8816057a203d43312e90fc60f08c5c87bf133c265840b093600921d4c1e119d10c9e04d9046864b4d7cae742cd859a564217bc6c50df61db214ec3a10b210a6e1f487ba850b2c9cb3c828e84cf13442bf4265a322464c255904e84a302eca8286210f9507b63f284730f7e07b2107d5a3034f05342a840b59126229406a404f81aa50fc132404186ba0102024c35900830fc4a0d400f84a2071c011800d009e01dc30a8091004e094400785df03ca242c42885990082069c5a240418c2a02440138023001a013c03b8251001e056c2fb85990bbe079448388ef0c2643bc3cb856f0a5215c41e18a6b01be0d9448588511212487442388a107460b74848951b245a513c09986610f0a1e2c1618309128e253c48a927d008202d40c18049202e40042d7927e816b1e5c0c8910f013e0c9c192808300be4efc09586950762083a007c5df03ca242490e88470b3217dc16e8acd184e2e940ca94c12a5e4244a8d922d1a5202b405780b5026a1b6c33086351abe339404482670cd203a4007832f2cca25346dd878b0dba14a424a88c684cf1434a988dba84a3003430a8091004e013c01182510bbe099a128c59904a101de10a81c7012200c42cc804f001a008c0b8814900ee44641288359221e1f3c31142678b325ac40f28b5b18b20bdc4854251992a2e942ef95f924b6357a10ac023009e024430a80270bbe07944848847090e177c0f2890b10a2166410a8d8702b615b466c42158bbe079448588510b321d7c61381a782b615b45f5414982b6055c64a40779b0e29e4644404fabea00360488023009e378c0d38dbd0b3201dc2ef840f038e177c0f28909243a05246a0890b10a2211c48388a102b616646f48b1118822074848952f2a360a1409c80ad0db61b9436e863519fe35e415780d50f3a1e9400641a78122008c0278de300ee177c0f28909108e48740a48d41034e32bc0e38c41103a4244a0d8785026622f46cf41a7874a177c0f28909243a241c90d859902ae54fc1a9826706ce35e407087f105721b6c4b6837d042a31020a8c5990bf20ed43d181a70b6a4aa2027c5df009e071c128404f8122008c03b803103ca241c90b93f512124874423804f184e36eca9792332a360bd40568d290db618d46af404f80ee0244128803100460794484921d120e485c0ce85f907520bd40048363009e0e8c1fa8bfd053a3032027d21d00460ea4004884701220a6c24383a50a1a054415c804f12da1b6c60d839b1ca10ea64238c3f0962))))) (q (q (q (ReplayFast.packedGroup 6 0x177c1a941218026006403b81212bea0b3c1b285990746156c45c955b06ae177c3cb81e52cbe19d44844121801e004c00c807706ca16641d1855b0c2a05c40fb814303f608541178bd318ce048464e422f8bbe07944738909076205440ad8c7317be3ab4122839f289e0b0c1b942158f2a0d941d193cd028e415c184837f05a60f7481c95d10c721f0c3ed41fb857e0d0c1c097c30399050e2ef81e51212487448388a10b320e8c0a185d5193a056c0048c732b1a2f7ca2782c3072a31820fbd665078629ac0078615039a563416041a99936002463341439936054465d40238942008a03bc0770061042e1f4810a828302a49ef410b8ed21dac35f80a880ef004c03b930681e70914247800881df140c048407780b20242022c0ad072100e628683e4804f177c00485072879006600c801318ea009c6ac85df008a35541c68038808b006415a8d5b00ee009c6ac801318ea17ec5428017170a343418b850902163542013c019002631d40138d550b32177c1c696b11ab657d46a740278032004c63a85fb002e2e143e28d0c8033004c30a801901e6011407781410b32009a0a0c5df0bf6186cb5889070286486c6b085851acd03be0228019001e03bc1b285f30062177c2cc838d12a60794b5883af06ce24246b38343243a0b3c28b84970fe221e4b5240458c2a011209cc18703025a22079c0132cca03ba00cc00f01de0e8c2ef80f3190617e400c954b18fa0544aad8c7681e70d9415a824718fa31dc0b88c5102b60cd2077c0f302720504077859d0b32003c0a085fb0746185424c802700c206a423983e307ea04d459e41a98b3a1d1443087950bde1014b0d8c0a81df177c2fd861b2d62050c6b380ef071a12620a1c909120e0d941d183bd059e0fd45278c148283003c30a81410b3210a20a0c5df2d6256342fd85df0c36241c90d806107764aa4ad18797029a073c5c38d650f8a343a09cc0f3190617e400785df074604e400ccbcf0bde05040f2861b0c3a31f434584f9003105062fc89071212486c1fa840508c2054463b41398bf232045a987c52b1a318a079c61501e60732077c5df0bf65ac430d80ef1a1e3594944890881e7177c00780f3056a00c42cc81e52d62242490e95f51aca0024ac68d0e81e70ad463e85df0b320794485885116a6314420080f2825f0ffcb01979126a903be5e78a79181101865c98d190f8a361202cc19b0a0500e6b328d5a8027004c03080390046354a01cc01300c22e1401c8d590a1a01646ad85f90bbe46d430e8d0d121224340e38499108e235c60385990c5a5a8c848952f0db61e1409980ad2b024f546a883ef08b6331a02cc01300c22e1401c8d59038e301c02c957d1a19018601c801300c200341d1861501de2e4c5c885df025e2dcc00b81c7004e2cf40f2815112120fd45c3412f8bbe00241cf89692426239c0e38b3d0352079409980f1893600ea077c1c7074603bc00b84990b3203c44838909121a242c90b8847243a235c428813907ea4244a97951b245a050409980ad0db61e14097958127aa05446ae83ef08b6332209ccc1502a2058460440ef833a1854077859908fa009a09acc15182608045fa40ef8c2a03bc2f081351212211ca618d1907ea140c6878151004d04d630f861b0a1a17e46c24061801e00e403040a38ade149c499406180c2028a097cd67055e3352078c61f0a1a304c26f8d7c81df304c0ed8bf4817f0abc5f14039aa62004c01c8b851ab600342fc81c7180e139c6aa859902a253046a780a71a1900e6006850b078229ac1b280ee802b008c6ce40138072004c00a81c7017e177c59f800f093207944848847243a121a05fc0150072004c0e38059001d02ce24b863e80b3126402c890b10a2242490e88470c26225c95a90ef0f5e1bdc2cc80b3212254bc9168133015a1e1426540b397ca0abc60b40598bbe079200ac0130c2600e40db81c7002a2dd42ef8b3f048a0e7415a8897032a00ec5ca80df09be0ec438689071212205c44788470596588c05980bf01e1005601c8013002a071c30a821500b217dc2ef81e51212211c90e81430f0a02bc848952f2a3604cc0568476815f2fdc3e28c2080b30ad40134015aa62004e01c8013002a071c24c819d001a184424b80af0a2612642cc80591742177c2ea8b9e80b3166402c850d025e16bc8d040af801a17dc021822f0ede165c30f89071212485c423823100b20bd45608c230bbe424431686dd032a1dbc30f8907242e08c44868845094224cc29381f703f604e409a80af01d20da446340599b56016461041fb8ede12220fbc59d0ede187c483921704aa08c20a1d639245a2fda00ac1430072004c0e3819d058200540fd836303ed050e01c8013001a071c0ce861502861f343eb82c1234a16742cc822f004e1c940e08630845f177c117423197420bd45cf422f9b2e2e5c13a8d9484530bbc0c1817d217d050e1608015270e050a0fbc22f234e08a40fb41fba34e08bc119919a828744f48cd8225046245e47f880712525004e00982bf002e0674173800c802700e40a18363078206740e383db001a00540d9801305a25c2c364809a828700e40e3800d033a06cc0a180148367184489584170ee90056006861517ca32f467081b30811004e0ef81f903f608bc00980150c7a0f5416d827886033f3c7fd81791f7509e6000863b03f5) (q (ReplayFast.packedGroup 6 0x18403e8bdd00ee323c3af8499196631c42808367040101f62ef85ef0942005c65d8c81077228940cd850300ee32cc64781e50b320e6c484890d12161c5c954806b243a211442887150e261e6436d83a70fde02cc3c48101194a0c34284808b1256046c37880ad016e02c40da805702660cbc0a9818c80c300e41ea8059809200e4030849900b217e403e85df04e901f63e28c6280b3018424c800f009200e400b8cb518e60164286801717be178417185010d11018600780490a1a00e42fb807d00c200643af8599179e187c48588510f8a318c19681330d02314203ec039002e01f40038c9080fb00e400b800f009214343af859917be187c484890b243a21440048c73065a04cc3408c6080c3143417a897711ce54f2024c0390092001c5aa4049802e57bc01c8b6116a62d8ca338971243a182c5ad85df0736084427c850703a22d6201cc007001e012401c806100fa2a6404284991afa345c18b85090a0235ba03ec615039a01f4073c2cb001d01f6024850d0a22018601c8049001e17ec00b8d8500c212646bf8d19071e016460a40618072005c00780491b0a143400c85fb00c2177c1cd91b10c3a1b6c48588510ebe16640ab8c1501660cb46b881332d0900e62ef804907e6219c4bb8039291e1c34075942d0f2e003cafc83e50b2a13e42cc80310c12140c814807d0342042201cc04907e6486c4838861110e003c00b80391b56039c2f08c4d01c6377407680b30722353436d80ad072e51d2073c0172bf20f942848ddd0a0216646f7403980920fcc90d8907001e00e428685e12a7a0b2c00b8c4701c602fe2808c388093003c0248b91014a00ec00b8b930032140ca57819b17122cf4283813c814b177c00b838d17250126007861500925454051c5030075012602480858bbe0e32024c00f0bf6005c5e5814309322e0c07983ed05b5005e92d800f002e067413c8017002601241cd85df001e184c0e396650b321d7c0f289071212243448588a1243a209442887f10db65acc8778797010a143405180bf1811028e30981c72d6643bc3cb808501be1c3408e8be7014a02cc61240859826047436f4049802e004c309819d001e1f9415a81c72d6643bc01880490f2e17dc2cc875f16820ec40ad82a5014622a200bc077002e006415a80310bee166423480850bbe186c485885118a60abcafa8c84810b177cafc4057810a03a4073401780ee003c30a8057002e00c42ef839b03ca242490e87f10db6073406985f3028a0f0c307831d092e43bc4b084152f45015e007966507860ad401885f70b32177c1a981e5120e228402b812708c2318c30795f5100e11dc63344618bbe16642fb81270aee5ac4afa8d0e80af079448388a10ebe59941e1846119022f7430795f5100e11dc02b446183ca57d423043538bbe16642fb847d06a62d445a9802708e50d4e2ef835303ca12445b9447d96c20d4c5c844778f2e0472239cb59008a03ca17fc2ff006111a60a18b5488c3241c484921b108e564436f94c31a5d0a462cc8290885318c400143e383c20cca0b3c59902ce0f8a20bd65103991026364851f03860ffc2d78547090a01cc25992bd0e0a58ba202c2452e611006018859907eb078404483f50666026cadf851f00050fd60f0835d0112450c7ea904107d756fc00143e9a64a4e6c0da43e38bee14242cb8618867f06742f7858f005e14b42d186a9067e191a0fec6f303fa41bc35b43df90ae214434040a391e6028a10cc72f07d608643ee439596a207845a74049970e012459e41bf837e0e5215dc2bb24890bce1cb81e106ba0bca024c5e10b32056c02443d5804632b21e5cc1510ee30221d7c0b318710d1644883448533145c14c438b8bde0f7a12dc2bd04b50da63088368836759440d9400b8e9e002a1b9c0191aad01de16e8076849b032c126436f85ba006218bc601062d0da60ce85f4863f13e430e8909108e487418f829c86cf2f745b08cbb0a1217e4a5f43358a061492182c95f2a350c063e28d948403329c1008ca485df2e7c1f68b96804f009c5b040af815e2cfa173c1332d1101be037825c8013002465d42db808a2eda014c0f500524cea169cc19172e530c68d42a9980a1f1462641278a1a0aa2083c107024d08c690e88470462530c9198baa8463002436f4125a21246942b291ac800f049416e8077001e001c30a8469057208c40e642d18b320b2e02c8030824b049416e827300ed09e62818030824b09e409282cb0062166416885df2d62556c02b42d1824a0b2c018859904f20b7403b85df071a0794b588909243a0024aad925b1a610b2eaa5812484f30494003827916c2177caa58cb30b32079448588512ab6326c1578c5e84f3049400385df2a9600c42cc81e51212242c90e885100122d44aad81a9055e313a12ac02f005908be1ce891f2c45087e16783a3043d07ee04d822883ef317c0048c4e824b001c983410780020c12003c2dd00ee116400781fb001e067416e80770a0618440ce836f092e5534083949f0f2a0e8c1b293f3024a1e6c0fb822f09ee0e2c27883f72cd6001cbb995da83ef57ac10a81f72bb504961d183cb033a0b3cbb188bd060a5a7c092424788764782119c4a9234108c612584b8845f184477c422984520c0210ad2f12bd507ee16e965100ed07de31e86390f85048654b8fc880ef01dc00c81210287) (ReplayFast.packedGroup 6 0x18542fb81e5121248743f886db00920aa415e92b71872022c92340499576073401ec19d078a092c1d286350726034406582d501f6127c01240278bc2008e49d861a80334c1c004c1c70012001c00c8023004e005c006859d0812321a013c009000e008c00b8c910bf200642ef861b121a2114009800d02b231941cf806b0db601242f9851701664f5c64380ad18a61424a6240238026005c0068019004600640048007002e0034013859d0812365a013c009000e005c00c8013057a0e9c2ef96b10622363a011c5df007900660048007002e00340098049004617e400c85df002e00340cd8026804701240048007002e00340098c911b5607740118d248093177c0048007002e00340cd8ba116aa009e1c682788033323c3e2802318c900260098017001a009c00c8057009200240098027002e00340ac83a70be6001c43b81c716ae319c20483e900a2315202bc01303e2009a024c0090bbe004c0138017001a00f61c680198062066c3958018804f009c2cc80e6804f005c006819b04f2009c0098017001a0e6c004806b0db606ac2fc85df0c36242490e8907243621dc2c281c70351009e1cd85df001217e430d8909243a1fbc3c28013002e003403586db0be6066c30a8363004e00c43c0961b2ea612fc19a813f01920e2a013c009004e004c00b800d073601ac36d81ab0bbe17e430d8909243a1fbc3c2890724360e9c2f980070b0a071c024803d0f8a317c1f4805181362332024c1ab0be60ffc2d795812a062554266403d8026005c00680090bf2177c30d8909243a0e6c03586db0356009c483921b0b0a071c1b187ef121621441d385f3000e31a404583e903ee026c1ae868105d63f52013c017001a0b440048017001a004c1cd806b0db606ac0e385df0db617e400b800d0336140c0598031071a2d440138b5880130024028803d0062005c006819b084500f61cd85df03ca2424485921d10a21fbc3f886db007a01240e38599002e32741578c608093079448588510b32005c00680492d62022c0598db480a3002400982bd074e177c00b800d038e2d8c2048311176e1a1c5d640498b32055c02882908013005c006819b009209e41cd85df000e005c00680130bee16640f280231212242c90e88510fde1fc436d81c700b21f1400481570166015c6ee405983ca242c4288599002e00346398157016634e402bc08b02ce0146174818c8093005c006819b179609e42ef8007002e003400981e5004624240668b82807b07c4009403983c23f52011c3ad04960cb406982b904fa1fe402981fe80331824b2281050109004e00c819d002e003413c8039002e003428b8049003218440118013033a166402c85ef05320e6c03594ab0db6018201cc0190046067400b80510bf2003402480390a0600f424c8d7d181e0e3c689403d8032184402885f9002e003402480390782008c009819d0ebe16641e58c130a1a187c4868845026a0e6c72886db0166010c605893304b2036405680e12ca623a4126840c807300640248017001a008c009819d00722cf2011c017001a014400c8013033a184401185170bde140c14c80312956166403086db073601aa011c017001a00640ce85030a52008c02885f90e65008e00b800d0032067428181c70c22014401e8023077217e400989071212243490b8847243a211417a87ff0ffa533c4f68c450e2a1c4c2cc87990bbe0e6c3f887ef00fa1b6c33081010166010c61b89330a1203142938057016e02c4191832f0332231a030d0c70166102c03040858eea145c2f984970bae19fc21285db096614cc0a0403d802e003400c819d0146006400b800d0bbe00f428b861100a20ee42fc80130ab616640f292a112120e6c386921d069e4f14a5581d10b8900f600b800d00a20064009819d038e028c2ef875f0b3200f203ec39b0772241c4849217243a1ffc3fe87ef0fe21c5438987990f120caa030c04306d1014600c8017001a067413c8017001a125c00c86110782012403080130736177c0ce875f0b320794484890d243a21143f886db01660ebc02189330a6201f4626851705320834aeb8051052901f60458017001a02cc02185ef092e18440ce825901b202b407084cd11d2102c0e992c9202d018600c80130092005c006819d0a0600c43af8b4c8093071c00c40398ebe028a00cc0170092018400c8c8316a617e40068039179e1d7c24c8c7d18c60f8422f8c78807301840248017190600640068b5306de00e42048c790d16022c03e80310b46463203ecb530ab621dc63b80a718c631440f183f480c301849834077802e2d8c648800d299e1d7c4238cb512120f840718ca680c3066c0078279007201240308077001e102428b807d0662321a03ec04900c200e403e84c1001e177c03b85f30812079448688450b32156c1cd806b0db64f7c0f180ad018a31a42008c5680fb01840cd80490072005c03b8c91001a09e400b839b0bbe00340f28909121a487442284090fe2329c36d958b018901860cd8017001a09e4024801716c601dc5aa800d007205442cc8b570bbe0e6c0f2806b12121b6c053888716a2083412283952915016600c80170ebe3052024d307033601640308049010a00642fd80170b32055c2ef861b121621442978cd480c3066c00b80a504f2003202cc19b0286012607780308073005c01c804900b2))) (q (ReplayFast.packedGroup 6 0xfa410d42db8e7a0aee0868294854f53c406942518c420a020fdc1cb1819076631c8642834306641ae80e6824306840908189030e3eba0d0cfc1221a061485c404d9e160f6c082804d033e0dec1c481a1004a1e54b4f404d8546067c1c4819d077e01341ed8349069601d4bf1404daa2a0f6c15382bd05460ae40ec819d033e5d74384809b009a3a9470f817d1e3d013604d819d033e5d7416d819b01c20cdc0fd8055009a49cc12896b505c6136c15d81730b8a3d5a171c5d90b9e13b4315856284a32fa466b8b6704a233ba0fdc19d033e5d740fd42db833a01146758c5f06b21aaa15dc7431ec507662ec819b0b9e171c0ce81d90136073428c951d0b2507661ed8e03270e381200bc23d2cca08f41d381c703560a640cc85f106b205541cd82c5076602bcad1846310c2218c01888a506420b6c09981b52ea602b43c2878d0f22080c0cc835901ce0ca414a8017077e076415d42db858a05541d983592b46218c452832110c22274bf382ed044e039a16bc24d0dce08c216ac3a5057e5982135c2c502765e4a0b3c00d050e03ea035c42f0d8207ba02cc37704d501160b380450392323a022cb9f00b230840b3806b1b561f94303814f25621a7c32685e724b61cb46ac80eb19be022402284c91b3a02b42f58515092e5424a0386db0b4a129a169c0eb076e52a4b039318800f001c20742d1800e0fc2165c0070ac100ce00380328553001c6a4423d800e08f2086c00702190a9600397c6853b001cb9d4299800e2ea214ac007171d0a460038d1484f3001c63f4275800e143a126c007178d08d60038b008463001c5dd4217800e358a108c007185508060038d8a83ff001c6dc41f7800e36c20f9c0071b8d07c60038d4283cb001c6e941e3800e310a0eec0071945076e0038bda83a7001c65541d1800e32620ddc007191906ae0038b5e8353001c69041a7800e366a0ccc0071739063e0038da082cf001c6d34153800e36a20a8c00716fd052e0038d2c828b001c6374143800e34f20a0c00719b904fe0038cd0827b001c6614135800e3172093c00719d1048e0038c00823b001c625411b800e30d2084c007187904060038c1e81f7001c5a440f3800e3422077c00717dd03b60038cfa81d3001c68340e7800e2db2071c00719e503660038d7481a7001c60840d1800e3602066c0071b89032e0038cb8818b001c6f840bf800e379a057c007179102960038d828147001c6a5409d800e3762048c0071bb5021e0038dcc810b001c5d9407f800e364a03ec0071ad901de0038d3680d7001c6d38059184216b4aa28d9d2cfa214c90d85852b465a446d1814d1b1a1ee42a84069873a1c02030c0232ea5016600381cb1b4d015e1dd86010e4e25c44309559037a1e5c0d340518c0201a2024ceff046a3822022c5e50176132201ec7e70fd200b2013c37520e1008e2c78492803f043c8494019800e115a00bc007113a221c5ce8b7f003e2db200ac3ad00fe031c13e40138c0a176a006c007010d002600383a91a59001e0038013002e002400696510031003e55d803c8013003c02885f9004e01140248009002a348ca60845f060216540114009809201440138045037617e42ef800f00121434abe861d0c5a3474484890d0db6211c90e88d7212254bc9168133015a1e149ea83ef07fe0b4c2ce845b197901260248026808b009c02885f9001e005c5cf800d00922dd437482ef008a5402013c0510bf2177c00780090026005c30a8b3f184202bc2868499001a54ec30e815117a2243460b819d108a009a028c00f0012005c5d08c231b5655f4692804989321664028402780ae197407084ef17c9008e2f785e107fe0c7c04e400f8092008c013800f0bf2166424c80310bc2533c423885d121225ac30e951b09f21b6ca9680ee8093003c01385f90046004c0248599093200c415880090a0216745fd87c5186d0126011800f001216642ce80310a022d0a013c0230026003c01380490b32126401882b1002e0f84abb957d0b3a3772024c023001e009c00b85990b3a00c41f08bb6804f003c00480170b32167405f8030804701242fc8027009217e400485df0736186c484921d0fde1e140118031001e14b42f785a32ea63f9c02a814b033e140a011c0230092177c1cd85f90c362424483921700d6004c004801727ea00341c68bd300b212ecb28823080b306742ad86db00260efc12583a51576048c1c940498046002402485e10ebe00c4048852d0b4617bc14e89090c3617ec19f8076809300240098017185e2d341ac839b009212640188c050b46076c62682bd234901262ef8017001a00240f2815b1212242c0b3921d10a230e43f7959f031d008e02485e1004601242f0875f0062024429685a30bde534414e92d300ed0146009849905720e9416b9548804717e4011404980fa005c02885f9073601ac02485df0c36242490e8059001a0d8c3f787851216214400982bd00c2078c1ae80890d0204cc175958101363f5203ec39b00a201ac02485df0bf2186c484921d00b2005c00683630fde242c4288009002618540f1841700c20d7434082eb226501860048be103b62fc202cc0090026005c30a83cd082e0032024c6db0012004c30a8049001d015e12583a503e6085c37b804880a3002430a839b00a200c429685a329a20732028c009002e177c0068b4d0026) (q (ReplayFast.packedGroup 6 0x424442b88510f2a561410a87e3010a1654047818c804b073401780e702a203ec0cc81a10276078401282310182179403740258c225cfc0d985170eea040c07e887f0186009486080471fa1037e19c88b8816b0ee412283c104a206741ad820504ae1c34017803b02b65a0c05a823b114603840cc8795110e205cb9f83a306ca0b0c11886ef020d013e0e6954701be184c1e7894b2d660a54386880700760a643cb815b009e039a12bc3b9080e2002085c51702150126017803080130024100401b84960efc1d282bf03be09fc32582d500165e9400d8f0b28fe09b402483930c8a44ea128c5fd0431087e13180c102850866017803a828b05140e3805083b306ec0e3810082cf030405e81c703a50116022815f85ba08f209bc3b3032e22ac1218136808b059c022407580ea4c3a012c15f0cc600920b3c00d025505260b3821903b2087c8024139827205246db40f7807a03da126c1bb06ba04d2074c25727364332029c1f900a603a41ae90cc848f155c16c816e802717ac24b801281d304f407781411d8e03a20d6c1a902020d1c0d3406f872e01bc0d640c1848e08c406080fa848f02f405c81088177095c05d9507017230c20b4c68f278503361c190b703024332062c06500aa488a05dc2632a0d02762f490848103020404e90eb02fe3f5204ec18103123ef2040d0f1228605f47eb406b80d602040c08187217d02062b990e080d746dc86e817b221d00be0e3877b005e01ac04082b101a50206035802f0a5a142c08480cd049a18340db8289293601442d1828d057e020408d8327006501ae086824c805f05a41cd8195019a0b14285824d2f3e214c04e82b5017e0ed445582430b4600bc1ac86670276157c0ef860d021a02ec158808701b2022c1228889028605341d282bf00d609fa05dc24d051a043204ec24d078205a428580cd06b202ec09d8667050e5c041a386db048e02742d482b50a5a0ab499480c5029a1e5c2a6424782d2142c066979f058a0d641cd86670276157c0ef8853032a59941468115812201dc1da8246817702ecbcf8859108a13fc04581152b762222066c50b02d20e6c126821103fe5c04066828d03ee4f2c05d825082d305a4080824d07420cfc0d393cb01765c0442c8045108a0a3414082ca84c702ec05e805084c30d641ae8126849b071c07d8169033204ec3bd8299058a0d6419f82b5015e0ed411885e7032a0e6c84882870abe0d1c42986db05ae077c0a8824791560e9415f962482d300340b440b5816a1ce20b4c19d0a06091c0b4829910465a4c073829506b608141b2918082d30f041af8319284605a489f8759020620ca123c23102a2071c1a380fa84570bdc14d422182e2509c090421f843210e4809421982ce07642278437200d07662298451048d059e238910708aa10fc8ed413982920554654412b825604e45b0412b82ce00ec2ff812b049a07645e5814f0f2e0c6c2b38baa83b3059c01d812b0776076438f8b4a83b3072c1264167849a087c0b38bab02aa0ecc095824d0bce04ec14596890f2e18040a78bca82cf093409585a70f720d8c0e587dd05f62d2a095c04502ce04ac5e583bb0c020d9412681d90432087e0e58b4a84330934b4481330f2a16b418485550fba1f8c090867d08f6453a0ecc15502ae2eac3ab803a82cf05340db812b17960eec300824d02ce05c40e588b905ce2d2a0b3c12b17960eec300824d03962d2cb4481330f2a488a095c13916c209340e58b4b0746496c5c883b702562eac95d82cf06be00ec2ff81572d1204cc1a2412b82722d84126814f0f2e05540958863114a03545b7413983920932095d59102470ad401d40d1827216b488c409582760f7c848405180a22f340e4812280a3048c59d80d1180604ac602816700a22fec04585a70c0617a429680951c4e140c3688bfd0dce4072028c1230b4e0eec091851900a1059e0b38b3a838318041dd909b0379059e5ff81570256301430083bb01a2300c0db81bd10c2218c433921d10a225dc25d955906c61e5c5f08167043e2fda0b3c1230a5e5e242ca954517f904ae06882b517fe048c303889717f217fc87792b107861e5c18d8bf70b5a0d945358219058103463a38122812f04ac81680968003034415e810d000100ce07781c7026900060688001057a08f2000c03300020f6cb364033826600cc0a3816680670ae40a882bd006506961ce947704c500061ed82bd021a0ae415e800102a200ce374824c800300040cc82b9277a4e6ca4091bd21ca0ba49044001857a0ae4000800d049a039c0a886e9006603ec8de835b2ab60a62019c00d057a093415c815101ce000481d81df0dd2546c4b3888b104a098442580ad0462133c27c874d0d62144c04240019d6e0af415c800d03b206ac36d80330b4a522400891450cee00042dd81a5038208a20ecc00d24b602bc36d80330b4a0af415c9489002219dc00083bf0e0e14840ec85bb034a4b141f382a301f65bdc18241a5877e14840ec83e7056e127411040d1834a0344148421ba70a52049c3902d0455069615f82ba81a303441ed83d9052a00341b9813f03c2095c0d2835d0dde03642f983e92291069609f8295039a00341b9839703c2071c06980b902760d740d2806f90b2215c445889f00dd034616d80d1057e0a541ed83d9052204fc006837303c2385415380d90be6) (ReplayFast.packedGroup 6 0x169c15a804f008e5a441d992b902aa2edc6cb81b90b7203ac6b8954504e611646e88ddd0b1601e2027c0770b4e0d8c3dc87e10fba19b40278627117e073c34e9609057a1b2a027c7b9056a01dc01188532436083c6cb402390a6486c03b8023009e00c403dd5910b0a01f2027c0770392008c03d885d12d6214c4509217007201046528ca100fe013c1e896a72466011c63c80a118d101fe03b88570046328401c8041027621442b38047284a2d641ac818b0112315a03ec0470ace013a011c023008e01dc03d803900820e6442e896b056a01f403f81c9010b3294a438c9e80ff215c44f803900820e64135835902760b1442888531142486c0aa83b32d220c840c5822719ed01f60b68076804701dc03d85a706c61ee43f087dd0cda0ef409685a70f721f741a583890bd2008a03dc74700ef00e4012807b0072010403f839902765e7c143885310b2215c36d888b113e01dc03e8047010e0004042972501c5021e1b1807f23360d74071407d80f601fc01c80412f3e214c09d82870db6215c44f80770bce24a40714077807201041cc819500ee0afc05383a5008e0b1413581df022a09fc06e824327de01f201cc1c7010e0e9c2f981cb03ba0214165800d0122038c04d808906ba024c03e8097057e0f6c03b83e90071024e04381cb010a038c044809b0122003416583a70be658fc0ac807707d20f8a048c1cb00f5021e0e5809f00fa0efc00081c703ba0e9c0498045010e0214165800d015201dc125925b0a920244188963f008e038c1aa82c502aa118c04481e52fce070440a81330b2a226a054c2cb073602141df80bd0dde0c44b1f804701c60d54162802b026e221204fc1c703ba024c0228087010a027c15f8077050a5994048409f838e07741d38097810a03ac16583b70622011c0aa81b910c6229419480e28127072c39e807b821a0212037d5451b21013e027804103960242027cdd70122013c6cb83a306ca0724653815719ee2edc04d808900a60b3c2d6879500de1f8c053821480df16b43ca84f080a7011c0b8835b1f81013e04885e707425e7c42988592436222c0e485ad194e17fc0ab9591037a24c4023836d1ae20d8c4608bb71a721d1caa28ddd0a823742020c11b008207245ea4041823606dc0208c3300a6011c5998c392562181c0ae81711686013c83a84e105c9014e0208c330bfe010c08d83bd0ace0d8c61c83bb0b0a21844328867243a22544bb87fd0f2e2d0c029831100de0b3c60c839b0b5a1f743c287ef0bc65514618406f836e0d2c1a6820300f605bc0cf83930542090c60580eb0525014e08d80411866159c61c858510c248741d2805128e21abc618404f81d6496c60540418236167c0298c3700820144374804f01b61c1c05d9066809f551408d4041823601040278c3900a630dcaa28bd516861e8460583bf0572092c93a895f18625e2422c8c1880a7046c30195511862013c61c804117aa014c028947112be0c4c2e0956280a7046c5a18bd5057e014c60580eb283a50b438687970a3a550421396e12f59014e1eb811a809f046caa280410786046c958870d2c6a30dc5a18bd51862496c1788c0a808f07dc02381cb1849011e5d181f70bce011c6ae804f1a4e561c429921b0392324c59382d30ca236d2027c0471aba07dc5d18053009e324c59383fd0f4221846d68db3108e1bf411f952e80a7011c6ae8ba303ee36d40a7952519c6026c04481c903ee053c15a8c930616509c1db85ff1f7e5a241ed81330b5a0882023cba3008e349c15c81e719c5011e0238db32afa2e8a027c1c903ed011e3a381f68083072408d4017802e006a012c00d0037006c0208025039a03ec0238199009e02bc02282990432116414a87110f46056c6f28973114a0354073404f88b20a541b282990c260ad429d90ef0076039c3cb815b06b6081406a90fd11464f4442396df21220614047917b0b5e0212023c15f0037010414c8025039a03ec2f383c10686066407381a1058a5e7cbd988530036228414a905106521e5c0a6815b2e7a00ea020c025039a03ecb598363014e02bc02282510082011c4b89467052a0c640cc813b050e1b6c00782d6808f211c055979f0331010605380452d6602bc1d085e704a20004a338971108e48743f787850126506c0cc4025808200940228151039a03ec02382952d6602bc128932128cd011e0a88025008a1ba407d8041008e06641e48286808f0a24020802502a203ec16e83630002039c7b3813b00a50106012823d053200940e68041015e0f3c535914b00010106012804502a203ec3749233068e0a1c4af82310266485c9fa80f0804b073407d83c1004a1e5c023804f03320d8c0a880e70342179c0f0813b2f3e5ecc42b82c3113e0d34179814d0f0a12c4020404f86c60f04139928b083e44fa023c025039a054402780af05321e8c10c402582a203ec0128295000209cc0cc80470532179c49480e6808f09cc0cc813b02a206541b180e70342078407485e72f6643048a3837106d625543db87ad01ca5d040548230804b054402780af077209140e683c104a203ec1ce819501ce02d414c8363004a200412b897112ea080c4238817112a082c06f81a1013e025a012c0fb032a07340a8839d009e02bc07380b505320d8c14483c10e1a184401283a3059e0f24023814d10e64d0c0e2404781ce)))) (q (q (ReplayFast.packedGroup 6 0x76058801d016e03bc15f813d017202c4ac38859108a014c2f38001048a069436d80b30049007605e80b105ba009415f81e1009e02241ae8079003a4e2c1ed8e0d1c16024492e81f08123070c06a4079857e0144058808906ba22240a682dd009e165404883db00f1024605882bf00a25e7c42e896b004a179c1cd93fb0122026a05ec0b107360b740008025057e02f443f915f022a03849fd8558822b044404480ef027a1014ac340e181620afc1998fd506ba0b74077813d016e02e47d893dd1f3502f628b8024816f04ec07740b18072000415f8141035209141cf810301d659940a98b2710ca225432983db07a610841004025857e02c405b80db017a06dc070800107b6009408a411b8276051208ac10304c6178c08a80ef027a04ec12286ef03490456081835d20b1040e03481d881c3072405ec0bd0a3a02f415f80b1016e098c06d90610e12038205ec1cd016f02c415f81c70396000401c80b7003203ac081811510ca211408d808906ba044c05e81a88237000415f9665023104561db8039164e54fc01882b502320d740a94103839600e415f81c7016e00640ef82bd016200041ed8103022a5844adf96651f3e022408cc1190279045607583b7032e00e4813895502ea41b47d58177011206e409e814108ea2182081c00101d60afc15e80bd027a0224b3280a30c02249407084ab2dde427c7d5847b00964a1c49e40b7857a0afc05881a3038e072c00083db007202dc0758103027a06a4044966506ba028c3008b27124a219442288830226090411c84ad0d5a080c10d893d2b7e43a2081c1cb00020afc0d181c700720f6c05b80eb01620af405e8103264a07e4816939b224e3e648108183204d040e05880bd0396000415f81a3038e00e41ed80b701d60af40818115204656fcb328f9b0112046614280f2822b58444aa817520d2060c7d34103a0f6584481b40b7828a059c019824d01125f9481b81751fa902c63a38115057e050c0768235048a0224b3280bf077204640e381d3032e03ac593803910c221940d388872f8a2114441889506ba07841cb825f058e0b240898209048208e498c8659016e02c410381028233050c10f8109073a209c0344115857a00040fd82bd02320afc15e8d110172000466681c918f604544298859243621142c294c5128235ca08ac2bf057a561c68840fd8fc61f8407e876a820f074413c8135008e5b7a081c713060503f63bb841a81f70e04b4e8026800b17a400240f5885a09d2078c42d07f103a6216841881cf10b431740238896008a072c44d0045038e2248022811b023401140e189fe008a06fc44700450376222802281af114401140d58b36008a061c441004502ee21f8022816b10f401140af8876008a055c439004502a621b8022814310cc011409f8862008a04bc4550045025622980228127113c011406380c605a2048c51f025d023e01e84a6811719bc236401d803a0922043c0210e15021622180228103043400b407f8f561b0203ec1f52f2d01ee045802280f301e403d401fa326007c7f4407980f2048203dc1210b9605ec0bf8fb4805300a41fb80f480f305e40c0817d1f7101ce03984d1013a10aa03bc19d005e09da037c37d2f6a09fa034c00d00d201bc1d28077021a01e41b9824b04b6054c1dd807a80f300340868069077259940a9407780de01a4006820107660ed41d881bb02a657841b9406f801a01a40d1810d2cca054c1dd83b9037601dc1b94069821a003403481a9057e0e9403e815300f20dcc03781bb034600bc0c7807f10a62284053960f0282035c100407f87420034a9793cb015a5e140d34069801a01f40a9807906e6179c03781bb0172561c122957d10a608bc02292170db61bbc0d3802f0a2e063c2fe806900461b24a36876280fb59940864079821a01e4006806f00f75a840dd4079801a06a4abe804500de06ec0d18077aca206b2037c1a308c901a60d181cd00d2166c024406980920f0405c958710b2211412c804510ae2144045842d001a156c034820102825cb443694b901c2069c27c861111d25cfc9918165275501a600682af0281014e011808b022603840d1813b00d2215c0e68851078200bc4748031029a166c0c6404f80a204f404a81a8808f023c0114041891a05240114039801a005e00d80172ab600e4020803a80730ad401c40418532006c0ad855b0072005c1d581470f2a071c1e1836502e208a418483dd008254cc88e8045002e006c37482d72b1a0542020d665007302bc00d80170532071c0d5954b166600ea00bc01b074e005c18880010512006c00b8363038e0e9c0cc85f1047a029c0a883e901ce06840f08035051a146c2d786c9086a0fac04082231fa100d6011809b0459008e03b81c9006a008c03b80390082011c2d6804f2cfa01ba027c035172d011e01180392f3e010201ac0390082008c19c80770bd21e541b288b90b5a5d4c04d8220804701dc0118853243600d42ad807b009e01dc429921b006a156c03d85ad0f2a0d943ee87e322a60d940e483a30f262d6404d8c570112011c16780a72bd5011e2ad942500a500d60238031006a01dc011804f8392321a01ac0770b4e216444581c92bda013c01a8273193e31e45ac828f18d20afc28e822a809f00e402083a110ba25acaa28084808f01dc011885911ca214c90d80390062) (q (ReplayFast.packedGroup 6 0x541d381c700ae01d40da403d8b5e01ea00ac0150b4201ea00ac07b0112016c03783bd0396020c1d381c7021a003409a8079083a02645399127007a1c0c02e816b002902660cd824b0b0603cc90c87b9271a129419e407980f6016c0378079074e041407f80b70132058c0568336816f17043dc9328815b06d406797d5299101e60e5810d00f6022402d806f01060e9c0e3841d00f20174275833b0192109c0da4079827e04d40cd81b10a0207b408c80ec807b071c1de83a7033606bc29682ad26525b3c1a087c10ff200f41c9405b839601ec040801d0a36016a02bc08300ad01be0e5810d00f601bc03c805a80af5b140c4805680df072c304807b0106071c037805d2eba2ad429a9329018a072c03d80798a36020202ec10d00b901be03d81c70e820ab2033c11120a605fc817405d81060d4202dc083015a08cc0d7818520d6043c868405781065c3a028c07901d1011604b802323a900ee05b901680730d8c2d681c90f2a22e40668357023a1edc47587090d9500d601d8bbf006a2d6c01c85ff024500e601c8b99002e00ec5df814f00ba2d1401a8b5b06ca159c15a830b174a04e488783b301a100ee0228ba5002e00d45ad805d168a2ccc02b803a808b00e45cc805d168a00d41378b5a807300d45ad8017008a2efc2b382b5174a00ec2ff84030071011601a8b5b002e011401d81cb00ae2d12022c03516b618041dd801702ae0e1401cc1cb168900a636780fc804b147400b8517004a147400b85170a3601ec01480450072599427c804f01d6046c30080bf0ad2028a027c13f06e6119c14840458a36026c014851d002e00e403d9665008a029409f83730c02001c1d2835d0622085c0aa840310365f9c0e0801b006204cc2ca969300b6019c17f40458a3a005c07581b72cca146c04d84f9008a03cc10985ff057e005c03d8e091f52073426a82fe808b147400b851b09f2180408d40298a3a06dc0e682bd074e0c441d3963f0a3a59941528017036e146c1aa82b100620aa4a9f886310a20142007c279042e0006b598017021a071c0008017036e058408180b306c6003c02780f2801f000405380450ef600c400b81c700525c040db816102065e7c42992170bce02cc14386db001e0d8c2fe9467002e02cc09f804f81120d74bd08fe8801f0e940e38029078e067412582b9001e01bc1ae80ec8003013c040828900020bf2027c1c70052013c09380db0089049eabe801681b7071c01481b70072005cac3810310b22174422896b002e02e400e83a10bce0d8c06080530d92146c0ea404f838e00a41d085e706c61dec0f88291024e007401c81a9002e5e7c42e896b009e036c10f9054809f145c0ea804f0d920352093c0a30ef607c42fe81c70052179c0229467007225c4bdc81a881233f7c89e913b044a3fa43eb80911fd9049625b853e8243028c07981e102a502ce059801a823b16b43f1411b80f62492010c0212591045626c91fe8217042c8e7809723a5042e072802323f104268f591dd2c7a4452080d1fb012a47b2077c0ef23a247b406f901681df03bc8e680d7200103be04280232021034e84b9095010a4262066c3610f2a5ef2064c5bf0b824bf42c440b3827601a2028c0d500f6064200dc017039a02cc1448001001a006c02296a100a2040426180ee80371cf400d40b38166119400d81da816759940148211001a04041ac801d08ca076c06982c5023a03bc024807782b64bfc0df870d2ade0352014c1cd0216005c00681012d66047407781b7005e078c2fe808906ba00a408480c907360d8c03b8fe901660114bc19797019a141481e92ad1022189406940c9802e087c06d80c881673fa48ca9459013611fc23c8264805303bc0858017001a04041ae80890c225acc0ce836300ee3fa4777809b2f065e5c28980b32b0212d449983910f2201b4014410b803a006a03bc01d014e01440e680c100ee1be425a810a8183007406080db20a9044e0348100821b007408640f5816203d405d80c323f5006e0e3810d003503d680491df23ca18ac04b91e281c30c94a5440c9802e040c0448f9d2f065e5c816902b0556046a062c7ab083a5e3436b8731241d01963f197530116019205bd01b01c64002058d017203602d48044091816e024405840bd81aa00c2058c69b2b721f340928030812302dc05884db09b23fc43e9809101020194aa980c5283d0246aa08090816f467c05d8ff081633fc406b91a2815b409400b40738c064a0a025c04b082218e4039409180f6005a03cd2e101e9007600e8747002d01760e58016806b072400b401d8e8e001e0588001004a0afc00e81c70be60e9c03c81b5015a00d416880eb000e02240f081131082486ca8596650145001e000801d038e0afc058803505a20e6c01285f300f20f4c1d381b50192033c1ed82bd027a0914003966501e5001e07582dd164e0be4432800705be0b8444a829f00ba41b201ac2bf000202c41cd801d038e00942f9807907a60e9c0da80ad07b60b741f481a3057a00d409e8033048a03ac12e888524365b64a8580f2806b02241ae8fd5006a56fc28f842880f30074012840900f21d7403d809b02660afc00e83a701620b7401285f307d2071c00083db012202dc1d883591faa0b44075856a816f0b74093800906ba00d2048c6f90de6075cb7581fc80f3007401281af0419) (ReplayFast.packedGroup 6 0x3c346801b22ae044446491092062495c1348fa121f101be034800f0906013a007c4f900a6003a036d11900a60212034c4f900a601a47e7809501be02bc88d91112226015c003406980a6026a031c00d2231004604d8eaf1d6244647e78023012e444488d8011002901863eb804e80bb00bc0b8405b810600d4015812b000753fc3738002808f146c01e8058807f00fc8f1806f238d00fe036806923a1003e88b80dd2235000e0078003003f003c80e800d23ce02ec8fe4011824a022a007d01d001e0044011800d23f9004680e800f01be47da007cf8b008e0044007804f005201c4894400f808e003c008cf791e6e19bc257400f808e003c8eb80111f1601d493f84db09b2258c003831500e6007a008cf8b09a2016a007d1d7007a00440238f8b001e016c7c58007006647bc2ed80d70a7247e2007d27f0022011c27284e3001e258c00391ef062a035c8fc85430a8a007e8b590ad2406462490290e300c648ac01f400f8b860044023800f1f16017400f91ee80bb022c0304011808e3e2c7ff90190cde0174208808b00660044030895c80bb38747c58497002614e402e80bd2029011e023901c80eb00f4268853c80e700f4268853e808f0254039804700ee003c4b1807524fe151401985430a72003486f8177012a025c2098f8b1eb6460c8af91f5021213a401f86a1215221ac8f98915107101d67c5807480ef025c8fe4075801a3d6c0384073812a1ab4085800d239501c629c8012808b0114038900901524042038c0d70176477a022d1ed202e02bc8f1403b807601148fd80e523a1009e013826680df038c8f2406d8142027c8fd4069816a475201cc66d12c21f72000c0390001012e0258000800b0014000406781ea0002032c06500010176039800080b7027400040138026000202cc2e50001015e0b9800080a71c24000405189fa0002027d545000101363018000809316ac000403d8c0a0002019c5e9000100be0e480008057147400040298a2a0002013c629000100962f58000803f035c8fc401b8d1a014200cc5190001005eb6e86cd031220aa00ac735002a5bcc7e74015830a05fc85f400f8b3e0002006c62b0001002e2d680008013072c000c001002d001e4ae8011283d000e80e91f7015e479a000c003000200bc0074003800218240178081000600340038027227a00640128009077e1cacbb48105023e1dac3b4804d2f3a0e1c1bc82530cd61afc91d80f70d6a1f5c3e9824700fd0026040800d000600040178007004e44f400c802500125a4c005876b0d923c2c00d80150136013c0aa8fbf01d624747d4401b81020acc364800d000600040178007004e44f400c966502421804012801b2cc6179c00f808d009e024407596e10afa034a00fc003027a038409f400b800200bc38681cd010259940068003000200bc0038027227a0064152812100120054027969101d6219444a9319052e081409e40018102599400180070062007c00081c7003601a4bcf813b04c2214c42c8857242e2114445885100ae146c364876b00161c340a58de50145007e04080312cca000c0068007001e007c3868027227a006400482cd0241009e0408003001a001c22e9481264a4e1c00a90550eda145c10f401f8102000c0068007046e007c01280192279007e0408007001e1dac364807b055205c404d8fbe801f020400381168017006c05c808100d204ec001800d000e1cf402980c120aa4adc36484a104f6255426286db227a433c86a802b03d207ac078924901cd000e00180a70101000e040800d000e000c00d81cd022602ccbcf826110ae2144005802900ae0122005c081001a000c089801b2f3e215c4288853242e09840e683c1036e0e842f380b32a2a0e9400386f50df60c1c005803100ae146c36482710ed608ac391870d061e1f9c0ca87970efe0e4c121800f058a4bfc42d80a4801f07cc00785fd053a2002005c003005e0732001c081000e000c26980030102009c217800d000e002c8e180810006009c37d86f50f1a0952005c09b085e00540e383a50d7e04c4005874f03de00cc1ee837f0702155c3e8801f04fa1374275401f835e109c1198fb3030e007a019c5330fae1f4c01e878305b201640638427225d009e00181c701020e9400680070052026c01380330d7e1b143e687d305060e1c1278684807b4584b15961d091606d2019c081000e1db43b280250e56068c01981c703a200540408007043a5bd413c402781360e940068081000e58fc1ee9405043a009cb158107004a1db2001c015038e020400382a902e2000c014809b1f9d00a628d882c8007071c0b882a9006202040068007007a146c364876b0e1a000c0e88103049a0b1497f96650195000e04081c7055205c401e851b001a001c00a8fbf1fc60e9402d80030d921dac38686fd0df61b6c018805d270206bc03890b70cba16bc01483552cca0a94a9f8861243a019c0a982cd0401019e040800707360b8417587f30bc603b405f80d900ee07fa02ec0310bfe02040038015038e0aa40b88fbf074a003407d83dd06aa599415295c12cb5016e972806d04f900f604d8081000e00f202bc07b01aa064a01ecfbf002b072c0868015007a016c0e381710106015c0d7836309d5015e00a81c700b605c42f8836300ad016e01e81cb00f6017404081af0a36019c8824057807a))) (q (ReplayFast.packedGroup 4 0xbc0b8800c800f026c00580070006002c04d803b0086003407c8075001e3dd2001c0150006026c3e6800b00f6010c00690171c4e0354018803309ae014200ac09b0016001a009c00b013600ac00340038136002c003802b0256018400180348023014c006c09b00160034003c04501de001c008801323e2035c80d4013812e024c8084011808a03bc0038101202d001e02b804f000d003e71380971f010036007803b0086003400a8055002203540bf80310162389c02680272681004601d802b202e47ec061807b23c604ac75e801f0e7e0452007c00f202e01ec014805a801f02f402680170f9a4d02006c00f222e00a400791170032003c88b8063001a446c00791171d5e3ac407180b5012e4444889804b1f9d003600791170026120401e8011001e003488b4013801e445c006800f222e00647e78eaf1d62446401180bb2222444c003803307f5003e034800f22223abc758801b0026444c05480712231004e012801b001e44447578eb109ea3f3c06b8012804b006c0079111223602540558fcf266e444a00dc049009d003e00780850027002c88c400f80d20094250800f07de13e47578eb100de3f3c01b806d08d6444c00d911f0d2e00f48948497002619ac9e9802d011e1de489191210d2219948ab934f01e1006e02f80690942) (q (ReplayFast.packedGroup 2 0x1f8401c800700a61b2c34d8050800300bc000800f001600240068016801f002c03540018002002c029802108dd000600480870c4e0074000400d807a016404d9783090201f2003c0470025000e00180070016003404d8040801b002c0018007001e00fc094800c801f002c001800709f2019a003c363000e) (ReplayFast.packedGroup 1 0x2014c0014001802200f402c80190016013c01780330002002402e93330a5a019400287952f5d000600580010f72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41584 : (runProg 6 (evenMask 217) (s41584,get4 s41584 0) p41584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h62 h64 h72 h76 h80 h84 h96 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s41584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3237 u61 61),(R (R Z6847 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z934,Z4195,(R (R Z7831 u64 64) u128 128),Z934⟩,⟨Z1750,Z5097,Z1750,Z1750⟩,⟨(R u45 Z2398 45),Z5968,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z139,Z3510,Z7088,Z139⟩,⟨Z1144,Z4366,Z1144,Z1144⟩,⟨Z1863,Z5231,Z1863,Z1863⟩,⟨Z2575,Z6220,Z2575,Z2575⟩⟩,⟨⟨Z343,Z3739,(R (R Z7331 u64 64) u128 128),Z343⟩,⟨Z1353,Z4601,Z1353,Z1353⟩,⟨Z2044,(R Z5403 u84 84),Z2044,Z2044⟩,⟨(R Z2781 u126 126),(R Z6476 u24 24),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u12 Z575 12),(R Z3980 u72 72),(R (R Z7587 u64 64) u128 128),(R u12 Z575 12)⟩,⟨(R u93 Z1490 93),(R Z4809 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2230,Z5577,Z2230,Z2230⟩,⟨(R u113 Z2939 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3331,Z6884,(R u65 Z27 65)⟩,⟨(R Z986 u84 84),Z4235,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1798 103),Z5123,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6016,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,Z7122,(R u1 Z195 1)⟩,⟨Z1179,Z4419,Z1179,Z1179⟩,⟨Z1924,Z5271,Z1924,Z1924⟩,⟨(R u113 Z2613 113),Z6272,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R (R Z7396 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1381,Z4689,Z1381,Z1381⟩,⟨Z2070,Z5438,Z2070,Z2070⟩,⟨Z2818,Z6520,Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4015 u72 72),(R Z7660 u24 24),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z4837 u72 72),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u106 Z2270 106),Z5638,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3017,Z6726,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,Z6955,(R u1 Z44 1)⟩,⟨(R Z1015 u24 24),(R Z4268 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,Z5164,Z1828,Z1828⟩,⟨(R u113 Z2510 113),Z6076,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,Z3637,Z7204,Z267⟩,⟨(R (R Z1250 u72 72) u84 84),Z4465,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1963,(R Z5321 u84 84),Z1963,Z1963⟩,⟨Z2660,Z6386,Z2660,Z2660⟩⟩,⟨⟨(R u106 Z495 106),Z3829,Z7513,(R u106 Z495 106)⟩,⟨Z1402,(R Z4756 u72 72),Z1402,Z1402⟩,⟨(R u106 Z2175 106),Z5480,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2843,(R (R Z6568 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z755 80),Z4124,(R (R Z7731 u64 64) u128 128),(R u80 Z755 80)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z4889 u72 72),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 Z2314 109),Z5694,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,Z6768,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,(R (R Z7015 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R Z1118 u24 24),Z4316,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,(R Z5207 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6170,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3671,(R (R Z7277 u64 64) u128 128),Z300⟩,⟨Z1315,Z4499,Z1315,Z1315⟩,⟨(R u103 Z2013 103),(R Z5351 u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2743 62),Z6432,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z551,Z3874,Z7546,Z551⟩,⟨(R u124 Z1443 124),(R Z4780 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2197,Z5526,Z2197,Z2197⟩,⟨Z2885,Z6624,Z2885,Z2885⟩⟩,⟨⟨Z894,Z4156,Z7776,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5073 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2333 45),Z5803,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6807,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3261 u128 128),(R (R Z6855 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z943,Z4202,(R (R Z7847 u64 64) u128 128),Z943⟩,⟨(R u106 Z1755 106),Z5103,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5984 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3530,Z7093,(R u12 Z158 12)⟩,⟨Z1148,Z4372,Z1148,Z1148⟩,⟨Z1867,Z5238,Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6244,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3759,(R (R (R Z7342 u24 24) u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1357,Z4605,Z1357,Z1357⟩,⟨Z2048,(R Z5411 u84 84),Z2048,Z2048⟩,⟨(R Z2785 u126 126),(R (R (R Z6489 u24 24) u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z3986 u72 72) u84 84),Z7618,(R u12 Z585 12)⟩,⟨(R u93 Z1494 93),(R Z4816 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2236,Z5592,Z2236,Z2236⟩,⟨(R u62 Z2964 62),Z6680,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z6903,(R u65 Z31 65)⟩,⟨Z993,Z4239,Z993,Z993⟩,⟨(R u103 Z1810 103),Z5132,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u80 Z2476 80),(R (R Z6028 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,Z7147,(R u65 Z232 65)⟩,⟨Z1193,Z4431,Z1193,Z1193⟩,⟨Z1936,Z5279,Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z6286,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,Z7491,(R u65 Z434 65)⟩,⟨Z1385,Z4695,Z1385,Z1385⟩,⟨(R u45 Z2095 45),Z5445,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2822,(R (R Z6532 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z694 u16 16),(R Z4027 u72 72),(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R Z4844 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2276 124),Z5646,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3026 124),(R Z6736 u24 24),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,(R Z6959 u24 24),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),(R Z4278 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1832,Z5183,Z1832,Z1832⟩,⟨(R u113 Z2514 113),Z6096,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,Z3644,(R (R Z7214 u64 64) u128 128),Z282⟩,⟨(R u29 Z1261 29),Z4475,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,(R Z5328 u84 84),Z1972,Z1972⟩,⟨(R u124 Z2671 124),(R Z6402 u24 24),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u106 Z505 106),Z3843,(R (R Z7521 u64 64) u128 128),(R u106 Z505 106)⟩,⟨Z1407,(R Z4763 u72 72),Z1407,Z1407⟩,⟨(R u106 Z2179 106),Z5499,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6576,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4134,Z7742,(R u96 (R u80 Z813 80) 96)⟩,⟨(R u93 Z1592 93),(R Z4897 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2318 109),Z5704,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3082 124),Z6772,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,Z7039,(R u1 Z103 1)⟩,⟨Z1122,Z4334,Z1122,Z1122⟩,⟨Z1851,Z5212,Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6184,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z306,Z3689,(R Z7308 u24 24),Z306⟩,⟨Z1323,Z4556,Z1323,Z1323⟩,⟨(R u103 Z2021 103),(R Z5358 u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2749 62),(R (R Z6446 u64 64) u128 128),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z557,Z3878,(R (R Z7551 u64 64) u128 128),Z557⟩,⟨(R u29 Z1470 29),(R (R Z4790 u72 72) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2209,Z5542,Z2209,Z2209⟩,⟨(R Z2890 u128 128),Z6632,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z900,Z4171,Z7797,Z900⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5078 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5813,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6818 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,(R (R Z6862 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z960,Z4215,Z960,Z960⟩,⟨Z1761,Z5110,Z1761,Z1761⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5996,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z164,Z3538,(R (R Z7106 u64 64) u128 128),Z164⟩,⟨Z1167,Z4400,Z1167,Z1167⟩,⟨Z1871,Z5246,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z6252,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z3763,(R (R Z7361 u64 64) u128 128),Z366⟩,⟨Z1364,Z4617,Z1364,Z1364⟩,⟨(R Z2053 u39 39),Z5422,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2796,Z6500,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z3994 u72 72),(R Z7633 u24 24),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1498 93),(R Z4822 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2240,Z5608,Z2240,Z2240⟩,⟨(R u124 (R u106 Z2986 106) 124),(R (R Z6700 u64 64) u128 128),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R (R Z6931 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1003,Z4252,Z1003,Z1003⟩,⟨Z1820,Z5148,Z1820,Z1820⟩,⟨(R u49 Z2491 49),(R Z6056 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z250,Z3594,(R (R Z7166 u64 64) u128 128),Z250⟩,⟨Z1197,Z4446,Z1197,Z1197⟩,⟨Z1945,Z5298,Z1945,Z1945⟩,⟨Z2647,(R (R Z6292 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z455,Z3814,(R (R Z7500 u64 64) u128 128),Z455⟩,⟨Z1390,Z4707,Z1390,Z1390⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5453,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u103 Z2829 103),Z6541,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4032 u72 72),(R (R Z7696 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u29 Z1564 29),(R Z4862 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2285 124),Z5667,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3031 124),Z6750,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R Z6974 u24 24),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R Z4294 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R Z5194 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2518 113),(R Z6122 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3651,(R Z7230 u24 24),Z292⟩,⟨(R u93 Z1286 93),Z4480,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),(R Z5335 u84 84),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2713 113),Z6408,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z515 12),Z3852,Z7527,(R u12 Z515 12)⟩,⟨Z1411,(R Z4769 u72 72),Z1411,Z1411⟩,⟨(R u106 Z2184 106),Z5511,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2869,(R (R Z6598 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4139,(R (R Z7753 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5060,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u109 Z2322 109),Z5760,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3092 124),Z6793,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7054,(R u65 Z117 65)⟩,⟨Z1133,Z4348,Z1133,Z1133⟩,⟨Z1855,Z5218,Z1855,Z1855⟩,⟨(R u113 Z2552 113),Z6196,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3718,Z7313,(R Z322 u39 39)⟩,⟨Z1330,Z4572,Z1330,Z1330⟩,⟨(R u103 Z2026 103),(R Z5376 u84 84),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2757,(R Z6456 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R Z561 u76 76),Z3882,(R (R Z7560 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4798 u72 72) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2214,Z5550,Z2214,Z2214⟩,⟨(R u49 Z2895 49),Z6644,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z908,Z4175,(R (R Z7807 u64 64) u128 128),Z908⟩,⟨Z1724,(R Z5084 u84 84),Z1724,Z1724⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5865,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z6828 u24 24) u64 64) u128 128),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z6869,(R u65 Z23 65)⟩,⟨Z982,Z4220,Z982,Z982⟩,⟨(R Z1788 u39 39),Z5117,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2457 u16 16),Z6006,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3559,(R Z7111 u24 24),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1172 u24 24),Z4405,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z5253,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),Z6264,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3769,(R (R Z7382 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1370,Z4676,Z1370,Z1370⟩,⟨(R u103 Z2061 103),Z5430,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2810 u39 39),Z6510,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4002 u72 72),(R Z7638 u24 24),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),(R Z4829 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u12 Z2249 12),Z5619,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3011,Z6713,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,Z6949,(R u1 Z40 1)⟩,⟨(R Z1010 u24 24),(R Z4260 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1824,Z5156,Z1824,Z1824⟩,⟨(R u113 Z2506 113),Z6066,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3620,Z7177,Z261⟩,⟨(R u96 Z1229 96),Z4451,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1957,Z5306,Z1957,Z1957⟩,⟨(R Z2652 u60 60),Z6362,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z470 12),Z3823,(R Z7505 u24 24),(R u12 Z470 12)⟩,⟨Z1395,(R (R Z4752 u72 72) u84 84),Z1395,Z1395⟩,⟨(R u106 Z2164 106),Z5472,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u103 Z2833 103),Z6556,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4047 u72 72),Z7718,(R Z745 u16 16)⟩,⟨(R u29 Z1568 29),(R Z4870 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2303 45),Z5675,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3035 124),Z6757,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z88,Z3455,(R (R Z6991 u64 64) u128 128),Z88⟩,⟨Z1101,(R Z4309 u84 84),Z1101,Z1101⟩,⟨Z1842,(R Z5199 u84 84),Z1842,Z1842⟩,⟨(R u49 Z2523 49),Z6152,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3661,Z7240,(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),Z4495,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2009 103),(R Z5343 u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2731,Z6422,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z520 12),Z3861,Z7533,(R u12 Z520 12)⟩,⟨(R u12 Z1416 12),(R Z4774 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2188 106),Z5517,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2876,Z6608,Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4151,Z7769,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5067,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u109 Z2326 109),Z5779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6800,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R Z7083 u24 24),(R u65 Z127 65)⟩,⟨Z1139,Z4352,Z1139,Z1139⟩,⟨Z1859,Z5225,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6208,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3724,(R (R Z7319 u64 64) u128 128),(R Z326 u39 39)⟩,⟨Z1344,Z4587,Z1344,Z1344⟩,⟨Z2030,(R Z5384 u84 84),Z2030,Z2030⟩,⟨Z2772,(R Z6466 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z568 12),Z3886,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R u93 Z1486 93),(R Z4803 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,Z5558,Z2223,Z2223⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4190 u84 84),Z7818,(R Z930 u84 84)⟩,⟨Z1735,Z5090,Z1735,Z1735⟩,⟨(R u45 Z2385 45),Z5960,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6834,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3258 u128 128),Z6848,(R u1 Z4 1)⟩,⟨Z936,Z4196,Z7833,Z936⟩,⟨Z1751,Z5098,Z1751,Z1751⟩,⟨(R u109 Z2409 109),Z5974,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z141,Z3512,Z7089,Z141⟩,⟨Z1145,Z4368,Z1145,Z1145⟩,⟨Z1864,Z5234,Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3741,(R Z7332 u24 24),(R u103 Z344 103)⟩,⟨Z1354,Z4602,Z1354,Z1354⟩,⟨Z2045,(R Z5404 u84 84),Z2045,Z2045⟩,⟨(R Z2782 u126 126),(R Z6480 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u12 Z579 12),(R Z3982 u72 72),Z7607,(R u12 Z579 12)⟩,⟨(R u93 Z1491 93),(R Z4812 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2232,Z5580,Z2232,Z2232⟩,⟨Z2942,(R (R Z6672 u64 64) u128 128),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,Z6887,(R u65 Z28 65)⟩,⟨Z988,Z4236,Z988,Z988⟩,⟨Z1799,Z5126,Z1799,Z1799⟩,⟨(R u80 Z2468 80),Z6020,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u1 Z201 1),Z3574,Z7123,(R u1 Z201 1)⟩,⟨Z1180,Z4420,Z1180,Z1180⟩,⟨Z1925,Z5272,Z1925,Z1925⟩,⟨(R u113 Z2614 113),Z6276,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R (R Z7397 u64 64) u128 128),(R u1 Z420 1)⟩,⟨Z1382,Z4691,Z1382,Z1382⟩,⟨Z2073,Z5439,Z2073,Z2073⟩,⟨(R u103 Z2819 103),Z6524,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z671,(R Z4016 u72 72),(R (R (R Z7666 u24 24) u64 64) u128 128),Z671⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z4839 u72 72),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5639,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3018,(R (R Z6730 u64 64) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,Z6956,(R u1 Z45 1)⟩,⟨Z1042,(R Z4273 u84 84),Z1042,Z1042⟩,⟨Z1829,Z5178,Z1829,Z1829⟩,⟨(R u113 Z2511 113),Z6078,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3639,Z7205,Z269⟩,⟨Z1254,Z4466,Z1254,Z1254⟩,⟨Z1966,(R Z5322 u84 84),Z1966,Z1966⟩,⟨(R u124 Z2662 124),(R (R Z6398 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z502,Z3830,Z7515,Z502⟩,⟨Z1403,(R Z4758 u72 72),Z1403,Z1403⟩,⟨(R u106 Z2176 106),Z5494,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2846,Z6569,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z757 80),(R Z4126 u84 84),(R (R Z7732 u64 64) u128 128),(R u80 Z757 80)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z4890 u72 72),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2315 109),Z5697,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,Z6769,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R (R Z7021 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),Z4318,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,Z5208,Z1848,Z1848⟩,⟨(R u49 Z2528 49),Z6172,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z302,Z3672,Z7278,Z302⟩,⟨Z1316,Z4510,Z1316,Z1316⟩,⟨(R u103 Z2015 103),(R Z5353 u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2744,Z6436,Z2744,Z2744⟩⟩,⟨⟨Z554,Z3875,Z7547,Z554⟩,⟨(R u124 (R u96 Z1446 96) 124),(R Z4783 u72 72),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2198,Z5527,Z2198,Z2198⟩,⟨(R Z2887 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z895,Z4167,(R (R Z7781 u64 64) u128 128),Z895⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5074 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5806,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6812,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3263,Z6856,(R u1 Z11 1)⟩,⟨Z953,Z4203,(R (R Z7848 u64 64) u128 128),Z953⟩,⟨(R u106 Z1756 106),Z5105,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 Z2420 109),Z5986,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3531,(R (R Z7094 u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1160,Z4374,Z1160,Z1160⟩,⟨Z1868,Z5241,Z1868,Z1868⟩,⟨(R u49 Z2586 49),(R Z6246 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z3760,Z7345,Z354⟩,⟨Z1359,Z4606,Z1359,Z1359⟩,⟨Z2049,(R Z5414 u84 84),Z2049,Z2049⟩,⟨(R Z2786 u126 126),(R (R (R Z6490 u24 24) u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z3988 u72 72) u84 84),(R (R Z7622 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1495 93),(R Z4817 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2237,Z5593,Z2237,Z2237⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R Z6686 u64 64) u128 128),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z6905 u24 24),(R u65 Z32 65)⟩,⟨Z997,Z4240,Z997,Z997⟩,⟨Z1815,Z5133,Z1815,Z1815⟩,⟨(R u80 Z2479 80),Z6032,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z244,Z3589,(R (R Z7157 u64 64) u128 128),Z244⟩,⟨Z1194,Z4432,Z1194,Z1194⟩,⟨Z1937,Z5280,Z1937,Z1937⟩,⟨Z2626,Z6288,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z3810,Z7492,(R u65 Z440 65)⟩,⟨Z1386,Z4696,Z1386,Z1386⟩,⟨(R Z2107 u42 42),Z5448,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u103 Z2823 103),Z6533,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4028 u72 72),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R Z4845 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u106 Z2279 106),Z5649,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u124 Z3028 124),Z6737,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,Z6966,(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R Z4280 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5186,Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3645,(R (R Z7226 u64 64) u128 128),Z283⟩,⟨(R u29 Z1266 29),Z4476,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,(R Z5330 u84 84),Z1974,Z1974⟩,⟨(R Z2677 u84 84),(R Z6404 u24 24),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3845,Z7522,(R Z506 u76 76)⟩,⟨Z1408,(R Z4764 u72 72),Z1408,Z1408⟩,⟨(R u106 Z2180 106),Z5502,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6580,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4135,Z7743,(R u96 (R u80 Z819 80) 96)⟩,⟨(R u93 Z1593 93),(R Z4900 u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),Z5755,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3086 124),Z6773,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R Z7041 u24 24),(R u1 Z104 1)⟩,⟨Z1124,Z4336,Z1124,Z1124⟩,⟨Z1852,Z5213,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z6188 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3691,Z7309,Z308⟩,⟨Z1327,Z4567,Z1327,Z1327⟩,⟨(R u103 Z2022 103),(R Z5359 u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2750,(R (R Z6448 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z558,Z3879,Z7552,Z558⟩,⟨(R u29 Z1473 29),(R (R Z4793 u72 72) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2210,Z5545,Z2210,Z2210⟩,⟨(R Z2891 u128 128),Z6636,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z901,Z4172,Z7798,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5079 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2357 109),Z5853,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6821 u24 24),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z6863,(R u65 Z20 65)⟩,⟨Z962,Z4216,Z962,Z962⟩,⟨Z1765,Z5111,Z1765,Z1765⟩,⟨(R u109 Z2424 109),Z6000,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3539,(R Z7107 u24 24),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1169 u24 24),Z4402,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z1880 45),Z5248,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2590 49),Z6258,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3764,(R (R Z7369 u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨Z1365,Z4619,Z1365,Z1365⟩,⟨(R u103 Z2057 103),Z5425,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2802,Z6504,Z2802,Z2802⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z3996 u72 72),(R Z7635 u24 24),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1499 93),(R Z4825 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2241,Z5612,Z2241,Z2241⟩,⟨(R u124 Z2987 124),(R (R Z6706 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,Z6946,(R u1 Z37 1)⟩,⟨Z1004,(R Z4254 u84 84),Z1004,Z1004⟩,⟨Z1821,Z5151,Z1821,Z1821⟩,⟨(R u49 Z2500 49),Z6060,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z255,Z3595,(R (R Z7169 u64 64) u128 128),Z255⟩,⟨Z1198,Z4448,Z1198,Z1198⟩,⟨Z1946,Z5299,Z1946,Z1946⟩,⟨(R Z2649 u60 60),Z6350,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z459,Z3818,(R Z7501 u24 24),Z459⟩,⟨Z1391,Z4708,Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z5464,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6544,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4035 u72 72),(R (R Z7704 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u29 Z1565 29),(R Z4863 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2297 45),Z5668,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3032 124),(R Z6752 u24 24),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R Z6975 u24 24),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z4295 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R Z5195 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z6132,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z3652,(R Z7231 u24 24),Z293⟩,⟨(R u93 Z1287 93),Z4490,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),(R Z5336 u84 84),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2714 113),Z6412,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z516 12),Z3853,Z7529,(R u12 Z516 12)⟩,⟨Z1412,(R Z4770 u72 72),Z1412,Z1412⟩,⟨(R u106 Z2185 106),Z5512,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2870,(R (R Z6600 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4142,Z7754,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5061,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3093 124),(R Z6794 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,Z7057,(R u65 Z118 65)⟩,⟨Z1134,Z4349,Z1134,Z1134⟩,⟨Z1856,Z5221,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6200,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3719,Z7314,(R Z323 u39 39)⟩,⟨Z1333,Z4575,Z1333,Z1333⟩,⟨(R u103 Z2027 103),(R Z5377 u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2763,(R Z6458 u24 24),Z2763,Z2763⟩⟩,⟨⟨(R Z562 u76 76),Z3883,(R Z7567 u24 24),(R Z562 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4799 u72 72),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2215,Z5553,Z2215,Z2215⟩,⟨(R u49 Z2907 49),Z6648,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z926,Z4176,Z7808,Z926⟩,⟨Z1725,(R Z5087 u84 84),Z1725,Z1725⟩,⟨(R u109 Z2364 109),(R (R Z5950 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6831,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R (R Z6873 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z983 u84 84),Z4230,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z5118,Z1789,Z1789⟩,⟨(R (R Z2458 u16 16) u64 64),Z6008,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3563,(R Z7112 u24 24),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1173 u24 24),Z4407,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),Z5254,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6266,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3771,(R (R Z7387 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1375,Z4678,Z1375,Z1375⟩,⟨(R u103 Z2062 103),Z5433,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2815,Z6512,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4004 u72 72),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z4832 u72 72),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u12 Z2251 12),Z5620,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3012,Z6717,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,Z6950,(R u1 Z41 1)⟩,⟨(R Z1011 u24 24),(R Z4262 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1825,Z5159,Z1825,Z1825⟩,⟨(R u113 Z2507 113),Z6068,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3632,Z7180,Z262⟩,⟨Z1231,Z4452,Z1231,Z1231⟩,⟨Z1960,Z5309,Z1960,Z1960⟩,⟨(R Z2653 u60 60),Z6364,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z3825,(R Z7506 u24 24),(R u12 Z471 12)⟩,⟨Z1396,(R Z4753 u72 72),Z1396,Z1396⟩,⟨(R u106 Z2166 106),Z5475,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2835,Z6560,Z2835,Z2835⟩⟩,⟨⟨(R Z746 u16 16),(R Z4048 u72 72),(R (R Z7722 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),(R Z4871 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2305 45),Z5676,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3038,(R (R Z6763 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R (R Z7000 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1114,(R Z4310 u84 84),Z1114,Z1114⟩,⟨Z1844,(R Z5202 u84 84),Z1844,Z1844⟩,⟨(R u49 Z2524 49),Z6160,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3665,Z7241,(R Z297 u72 72)⟩,⟨Z1304,Z4496,Z1304,Z1304⟩,⟨(R u103 Z2010 103),(R Z5346 u84 84),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2734,Z6424,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z522 12),Z3866,Z7535,(R u12 Z522 12)⟩,⟨(R u12 Z1421 12),(R Z4775 u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2189,Z5520,Z2189,Z2189⟩,⟨Z2878,Z6612,Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4152,Z7770,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5068,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u109 Z2328 109),Z5782,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6801,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,Z7084,(R u65 Z128 65)⟩,⟨Z1140,Z4354,Z1140,Z1140⟩,⟨Z1860,Z5226,Z1860,Z1860⟩,⟨(R u113 Z2557 113),Z6210,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3733,(R Z7320 u24 24),Z340⟩,⟨Z1347,Z4588,Z1347,Z1347⟩,⟨Z2041,(R Z5385 u84 84),Z2041,Z2041⟩,⟨Z2773,(R Z6468 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u12 Z569 12),Z3958,Z7581,(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),(R Z4804 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,Z5572,Z2224,Z2224⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4191 u84 84),(R (R Z7822 u64 64) u128 128),(R Z931 u84 84)⟩,⟨(R Z1736 u42 42),Z5092,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2386 45),Z5962,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3259 u128 128),Z6849,(R u1 Z6 1)⟩,⟨Z941,Z4198,Z7834,Z941⟩,⟨(R u106 Z1752 106),Z5101,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5978,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u12 Z146 12),Z3527,Z7091,(R u12 Z146 12)⟩,⟨Z1146,Z4369,Z1146,Z1146⟩,⟨Z1865,Z5235,Z1865,Z1865⟩,⟨(R u49 Z2577 49),Z6238,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3756,(R Z7335 u24 24),(R u103 Z345 103)⟩,⟨Z1355,Z4603,Z1355,Z1355⟩,⟨Z2046,(R Z5407 u84 84),Z2046,Z2046⟩,⟨Z2783,(R Z6484 u24 24),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z580 12),(R Z3983 u72 72),(R (R Z7611 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u93 Z1492 93),(R Z4813 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2234,Z5583,Z2234,Z2234⟩,⟨Z2946,Z6673,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,(R Z6889 u24 24),(R u65 Z29 65)⟩,⟨Z991,Z4237,Z991,Z991⟩,⟨(R u103 Z1808 103),Z5128,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u80 Z2470 80),Z6024,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,Z7126,(R u65 Z221 65)⟩,⟨Z1181,Z4422,Z1181,Z1181⟩,⟨Z1928,Z5273,Z1928,Z1928⟩,⟨(R u113 Z2615 113),Z6278,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3795,(R Z7489 u24 24),(R u1 Z421 1)⟩,⟨Z1383,Z4692,Z1383,Z1383⟩,⟨(R Z2082 u72 72),Z5442,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2820,Z6528,Z2820,Z2820⟩⟩,⟨⟨(R Z692 u16 16),(R Z4025 u72 72),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z4840 u72 72),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2273,Z5642,Z2273,Z2273⟩,⟨Z3019,Z6732,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,Z6957,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R Z4274 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5179,Z1830,Z1830⟩,⟨(R u113 Z2512 113),Z6080,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3641,Z7208,Z270⟩,⟨(R u29 Z1255 29),Z4468,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z5326 u84 84),Z1969,Z1969⟩,⟨(R u124 Z2665 124),(R (R Z6400 u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u106 Z503 106),Z3831,Z7516,(R u106 Z503 106)⟩,⟨Z1404,(R Z4759 u72 72),Z1404,Z1404⟩,⟨(R u106 Z2177 106),Z5495,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2852,Z6572,Z2852,Z2852⟩⟩,⟨⟨Z776,Z4130,Z7733,Z776⟩,⟨(R u93 Z1590 93),(R Z4893 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2316 109),Z5698,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3080 124),Z6770,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z7022,(R u1 Z101 1)⟩,⟨Z1120,Z4320,Z1120,Z1120⟩,⟨Z1849,Z5209,Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z6178,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z303,Z3675,(R (R Z7286 u64 64) u128 128),Z303⟩,⟨Z1321,Z4512,Z1321,Z1321⟩,⟨(R u103 Z2016 103),(R Z5354 u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2745 62),Z6440,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z555,Z3876,Z7548,Z555⟩,⟨(R u124 (R u96 Z1452 96) 124),(R (R Z4785 u72 72) u84 84),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2199,Z5528,Z2199,Z2199⟩,⟨(R Z2888 u128 128),(R (R Z6628 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z896,Z4168,(R (R Z7786 u64 64) u128 128),Z896⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5075 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2338 45),Z5807,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6813,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3317,Z6857,(R u1 Z14 1)⟩,⟨Z954,Z4206,(R (R Z7851 u64 64) u128 128),Z954⟩,⟨Z1757,Z5106,Z1757,Z1757⟩,⟨(R u109 Z2421 109),Z5988,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z160,Z3533,(R Z7095 u24 24),Z160⟩,⟨Z1161,Z4388,Z1161,Z1161⟩,⟨Z1869,Z5242,Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R Z6248 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z357,Z3761,Z7346,Z357⟩,⟨Z1360,Z4607,Z1360,Z1360⟩,⟨Z2050,Z5418,Z2050,Z2050⟩,⟨Z2787,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z3990 u72 72),(R (R Z7626 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1496 93),(R Z4820 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2238,Z5594,Z2238,Z2238⟩,⟨(R u124 (R u106 Z2975 106) 124),(R (R Z6688 u64 64) u128 128),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,Z6918,(R u65 Z34 65)⟩,⟨Z998,Z4250,Z998,Z998⟩,⟨Z1818,Z5134,Z1818,Z1818⟩,⟨(R Z2482 u128 128),Z6036,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z247,Z3591,Z7158,Z247⟩,⟨Z1195,Z4435,Z1195,Z1195⟩,⟨Z1940,Z5281,Z1940,Z1940⟩,⟨Z2628,(R (R Z6289 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3811,Z7495,(R u65 Z446 65)⟩,⟨Z1388,Z4705,Z1388,Z1388⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5449,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2827 103),Z6536,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z696,(R Z4030 u72 72),(R (R (R Z7687 u24 24) u64 64) u128 128),Z696⟩,⟨(R u93 Z1534 93),(R Z4848 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5663,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u124 Z3029 124),(R (R Z6747 u64 64) u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R (R Z6970 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R Z4292 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5189,Z1834,Z1834⟩,⟨(R u113 Z2516 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3647,(R Z7227 u24 24),Z290⟩,⟨Z1278,Z4477,Z1278,Z1278⟩,⟨Z1975,(R Z5331 u84 84),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6405,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3847,Z7524,Z512⟩,⟨Z1409,(R Z4767 u72 72),Z1409,Z1409⟩,⟨(R u106 Z2182 106),Z5505,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6584,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4136,(R (R Z7747 u64 64) u128 128),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),Z5058,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2320 109),Z5756,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3087 124),Z6777,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z7042,(R u65 Z115 65)⟩,⟨Z1127,Z4346,Z1127,Z1127⟩,⟨Z1853,Z5216,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6190,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3697,Z7310,Z314⟩,⟨Z1328,Z4568,Z1328,Z1328⟩,⟨(R u103 Z2024 103),(R Z5362 u84 84),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 Z2752 62),(R Z6450 u24 24),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z559 u76 76),Z3880,Z7554,(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4794 u72 72) u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2211,Z5546,Z2211,Z2211⟩,⟨(R Z2892 u128 128),Z6638,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z906,Z4173,(R (R Z7802 u64 64) u128 128),Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5082 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),Z5856,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6822 u24 24),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z6864,(R u65 Z21 65)⟩,⟨Z979,Z4218,Z979,Z979⟩,⟨(R Z1786 u39 39),Z5114,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2435,Z6002,Z2435,Z2435⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3540,(R Z7108 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1170 u24 24),Z4403,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1894 u39 39),Z5249,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2591 49),Z6260,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3765,Z7372,(R Z375 u16 16)⟩,⟨Z1368,Z4620,Z1368,Z1368⟩,⟨(R u103 Z2058 103),Z5426,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2805,Z6506,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3998 u72 72),(R Z7636 u24 24),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z4826 u72 72),Z1500,Z1500⟩,⟨Z2242,Z5613,Z2242,Z2242⟩,⟨(R u124 (R u106 Z2988 106) 124),(R (R Z6708 u64 64) u128 128),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,(R Z6947 u24 24),(R u1 Z38 1)⟩,⟨Z1005,(R Z4256 u84 84),Z1005,Z1005⟩,⟨Z1822,Z5152,Z1822,Z1822⟩,⟨(R u49 Z2502 49),Z6062,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z258,Z3596,Z7174,Z258⟩,⟨Z1199,Z4449,Z1199,Z1199⟩,⟨Z1948,Z5302,Z1948,Z1948⟩,⟨(R Z2650 u60 60),(R Z6356 u24 24),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u12 Z460 12),Z3820,(R Z7502 u24 24),(R u12 Z460 12)⟩,⟨Z1393,Z4719,Z1393,Z1393⟩,⟨(R u109 Z2122 109),Z5467,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6548,Z2831,Z2831⟩⟩,⟨⟨Z722,(R Z4036 u72 72),(R (R Z7711 u64 64) u128 128),Z722⟩,⟨(R u29 Z1566 29),(R Z4864 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2298 45),Z5671,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3033 124),Z6753,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R (R (R Z6981 u24 24) u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1091,(R Z4296 u84 84),Z1091,Z1091⟩,⟨Z1838,(R Z5196 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2521 113),Z6144,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3653,(R Z7232 u24 24),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z4491,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),(R Z5339 u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2719 113),Z6416,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z518 12),Z3854,(R (R Z7530 u64 64) u128 128),(R u12 Z518 12)⟩,⟨Z1413,(R Z4771 u72 72),Z1413,Z1413⟩,⟨(R u106 Z2186 106),Z5515,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2872,Z6604,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4143,(R (R Z7758 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1643 96),Z5063,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u109 Z2324 109),Z5775,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3094 124),Z6795,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R (R Z7067 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1135,Z4350,Z1135,Z1135⟩,⟨Z1857,Z5222,Z1857,Z1857⟩,⟨(R u113 Z2554 113),Z6204,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3721,Z7315,(R Z324 u39 39)⟩,⟨Z1335,Z4576,Z1335,Z1335⟩,⟨(R u103 Z2028 103),(R Z5378 u84 84),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2764,(R Z6460 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R Z563 u76 76),Z3884,(R Z7570 u24 24),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R Z4800 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2217,Z5554,Z2217,Z2217⟩,⟨(R u49 Z2908 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z927,Z4187,Z7809,Z927⟩,⟨(R Z1733 u42 42),Z5088,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2382,Z5954,Z2382,Z2382⟩,⟨Z3211,Z6832,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R (R Z6877 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z984 u84 84),Z4231,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1796 103),Z5121,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6012,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3564,(R (R (R Z7117 u24 24) u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1175,Z4408,Z1175,Z1175⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5257,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2605 113),Z6268,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3773,(R (R Z7391 u64 64) u128 128),Z406⟩,⟨Z1376,Z4679,Z1376,Z1376⟩,⟨(R u103 Z2064 103),Z5434,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2816 103),Z6516,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4011 u72 72),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R Z4833 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u12 Z2260 12),Z5621,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3015,(R Z6719 u24 24),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,Z6952,(R u1 Z42 1)⟩,⟨(R Z1012 u24 24),(R Z4264 u84 84),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1826,Z5160,Z1826,Z1826⟩,⟨(R u113 Z2508 113),Z6072,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3633,Z7181,Z263⟩,⟨(R u96 Z1236 96),Z4455,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1961,(R Z5314 u84 84),Z1961,Z1961⟩,⟨(R Z2654 u60 60),Z6374,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z491,Z3826,(R (R (R Z7511 u24 24) u64 64) u128 128),Z491⟩,⟨Z1400,(R Z4754 u72 72),Z1400,Z1400⟩,⟨(R u106 Z2170 106),Z5476,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2840,Z6564,Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),Z4122,(R (R Z7726 u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z4872 u72 72),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5679,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3043,Z6765,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R (R Z7008 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1116 u24 24),(R Z4312 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,(R Z5203 u84 84),Z1845,Z1845⟩,⟨(R u49 Z2525 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z298,Z3668,(R (R Z7247 u64 64) u128 128),Z298⟩,⟨Z1307,Z4497,Z1307,Z1307⟩,⟨(R u103 Z2011 103),(R Z5347 u84 84),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 Z2736 62),Z6426,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z531,Z3868,(R (R Z7538 u64 64) u128 128),Z531⟩,⟨(R u12 Z1427 12),(R Z4778 u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2193,Z5522,Z2193,Z2193⟩,⟨Z2879,Z6616,Z2879,Z2879⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4153,Z7771,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5069,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u45 Z2331 45),Z5785,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6805 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,Z7085,(R u65 Z129 65)⟩,⟨Z1142,Z4356,Z1142,Z1142⟩,⟨Z1861,Z5229,Z1861,Z1861⟩,⟨(R u113 Z2558 113),Z6212,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3735,Z7321,(R u103 Z341 103)⟩,⟨Z1348,Z4599,Z1348,Z1348⟩,⟨Z2042,(R Z5386 u84 84),Z2042,Z2042⟩,⟨Z2776,(R Z6470 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z573 12),(R Z3978 u72 72),Z7582,(R u12 Z573 12)⟩,⟨(R u93 Z1488 93),(R Z4807 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2225,Z5573,Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z6664,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4192 u84 84),(R (R Z7826 u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R Z1737 u42 42),Z5093,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u45 Z2394 45),Z5964,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6840,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3260 u128 128),Z6850,(R u1 Z8 1)⟩,⟨Z942,Z4200,(R (R Z7836 u64 64) u128 128),Z942⟩,⟨(R u106 Z1753 106),Z5102,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u109 Z2411 109),Z5980,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3528,Z7092,(R u12 Z152 12)⟩,⟨Z1147,Z4370,Z1147,Z1147⟩,⟨Z1866,Z5237,Z1866,Z1866⟩,⟨(R u49 Z2578 49),Z6242,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3758,(R Z7336 u24 24),(R u103 Z346 103)⟩,⟨Z1356,Z4604,Z1356,Z1356⟩,⟨Z2047,(R Z5408 u84 84),Z2047,Z2047⟩,⟨(R Z2784 u126 126),(R Z6488 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u12 Z581 12),(R Z3984 u72 72),(R (R Z7617 u64 64) u128 128),(R u12 Z581 12)⟩,⟨(R u93 Z1493 93),(R Z4814 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2235,Z5589,Z2235,Z2235⟩,⟨(R u62 Z2953 62),Z6676,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z6890,(R u65 Z30 65)⟩,⟨Z992,Z4238,Z992,Z992⟩,⟨(R u103 Z1809 103),Z5129,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u80 Z2474 80),(R (R Z6026 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3577,(R (R Z7127 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1184,Z4430,Z1184,Z1184⟩,⟨Z1935,Z5276,Z1935,Z1935⟩,⟨(R u113 Z2616 113),Z6284,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z429,Z3799,Z7490,Z429⟩,⟨Z1384,Z4694,Z1384,Z1384⟩,⟨Z2083,Z5444,Z2083,Z2083⟩,⟨(R u103 Z2821 103),(R (R Z6530 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4026 u72 72),(R (R (R Z7677 u24 24) u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z4843 u72 72),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u124 Z2274 124),Z5643,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3023 u60 60),Z6734,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R (R Z6958 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),(R Z4276 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1831,Z5182,Z1831,Z1831⟩,⟨(R u113 Z2513 113),Z6084,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3642,Z7209,Z281⟩,⟨(R u29 Z1260 29),Z4474,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,(R Z5327 u84 84),Z1971,Z1971⟩,⟨(R u124 Z2668 124),(R Z6401 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u106 Z504 106),Z3842,Z7520,(R u106 Z504 106)⟩,⟨Z1406,(R Z4762 u72 72),Z1406,Z1406⟩,⟨(R u106 Z2178 106),Z5498,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6573,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4132,(R (R Z7740 u64 64) u128 128),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u93 Z1591 93),(R Z4894 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2317 109),Z5701,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3081 124),Z6771,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R (R Z7030 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),Z4332,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,Z5210,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6182,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z305,Z3677,Z7307,Z305⟩,⟨Z1322,Z4555,Z1322,Z1322⟩,⟨(R u103 Z2019 103),(R Z5357 u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2748 62),Z6444,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z556,Z3877,Z7550,Z556⟩,⟨(R u29 Z1468 29),(R (R Z4789 u72 72) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2205,Z5531,Z2205,Z2205⟩,⟨Z2889,Z6630,Z2889,Z2889⟩⟩,⟨⟨Z897,Z4170,(R (R Z7790 u64 64) u128 128),Z897⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5076 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5810,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,Z6858,(R u1 Z18 1)⟩,⟨Z959,Z4208,Z959,Z959⟩,⟨(R u106 Z1758 106),Z5109,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5992,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3536,Z7096,(R u12 Z161 12)⟩,⟨Z1164,Z4399,Z1164,Z1164⟩,⟨Z1870,Z5243,Z1870,Z1870⟩,⟨(R u49 Z2588 49),Z6250,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z3762,(R (R Z7352 u64 64) u128 128),Z360⟩,⟨Z1362,Z4608,Z1362,Z1362⟩,⟨(R Z2052 u39 39),Z5419,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2792,Z6496,Z2792,Z2792⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z3992 u72 72),(R (R Z7629 u64 64) u128 128),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1497 93),(R Z4821 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2239,Z5597,Z2239,Z2239⟩,⟨(R u124 Z2976 124),Z6696,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R Z6920 u24 24),Z35⟩,⟨Z999,Z4251,Z999,Z999⟩,⟨Z1819,Z5137,Z1819,Z1819⟩,⟨(R u49 Z2490 49),Z6052,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z249,Z3593,(R (R Z7162 u64 64) u128 128),Z249⟩,⟨Z1196,Z4436,Z1196,Z1196⟩,⟨Z1943,Z5284,Z1943,Z1943⟩,⟨Z2638,(R (R Z6290 u64 64) u128 128),Z2638,Z2638⟩⟩,⟨⟨(R u65 Z447 65),Z3813,Z7496,(R u65 Z447 65)⟩,⟨Z1389,Z4706,Z1389,Z1389⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5450,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2828,Z6540,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z708 80),(R Z4031 u72 72),Z7692,(R u80 Z708 80)⟩,⟨Z1553,(R Z4859 u72 72),Z1553,Z1553⟩,⟨(R u124 (R u106 Z2282 106) 124),Z5666,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 Z3030 124),Z6748,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R Z6971 u24 24),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R Z4293 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z5193 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3649,(R Z7228 u24 24),Z291⟩,⟨(R u93 Z1281 93),Z4479,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,(R Z5334 u84 84),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6406,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z513 12),Z3848,Z7525,(R u12 Z513 12)⟩,⟨Z1410,(R (R Z4768 u72 72) u84 84),Z1410,Z1410⟩,⟨(R u106 Z2183 106),Z5509,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2867,Z6592,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4138,Z7749,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5059,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2321 109),Z5757,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3088 124),(R (R Z6778 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R (R Z7052 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1128,Z4347,Z1128,Z1128⟩,⟨Z1854,Z5217,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6192,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z3716,Z7311,Z317⟩,⟨Z1329,Z4571,Z1329,Z1329⟩,⟨(R u103 Z2025 103),(R Z5373 u84 84),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2754 62),(R Z6452 u24 24),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z560 u76 76),Z3881,(R (R Z7556 u64 64) u128 128),(R Z560 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4795 u72 72) u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2212,Z5547,Z2212,Z2212⟩,⟨Z2893,Z6640,Z2893,Z2893⟩⟩,⟨⟨Z907,Z4174,Z7803,Z907⟩,⟨Z1712,(R Z5083 u84 84),Z1712,Z1712⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5859,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6823 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R (R Z6868 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z980,Z4219,Z980,Z980⟩,⟨(R Z1787 u39 39),Z5115,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2456 u64 64),Z6004,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3542,(R Z7110 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1171 u24 24),Z4404,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5252,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2602 113),Z6262,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3767,(R (R Z7376 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1369,Z4675,Z1369,Z1369⟩,⟨(R u103 Z2059 103),Z5427,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2809,Z6508,Z2809,Z2809⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4000 u72 72),(R Z7637 u24 24),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R Z4828 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2247,Z5616,Z2247,Z2247⟩,⟨Z2999,(R (R Z6712 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,Z6948,(R u1 Z39 1)⟩,⟨Z1009,(R Z4258 u84 84),Z1009,Z1009⟩,⟨Z1823,Z5153,Z1823,Z1823⟩,⟨(R u49 Z2505 49),Z6064,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z259,Z3613,(R Z7176 u24 24),Z259⟩,⟨Z1200,Z4450,Z1200,Z1200⟩,⟨Z1951,Z5303,Z1951,Z1951⟩,⟨Z2651,Z6358,Z2651,Z2651⟩⟩,⟨⟨Z465,Z3821,(R Z7503 u24 24),Z465⟩,⟨Z1394,Z4720,Z1394,Z1394⟩,⟨(R u109 Z2128 109),Z5468,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6552,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z724,(R Z4046 u72 72),(R (R Z7717 u64 64) u128 128),Z724⟩,⟨(R u29 Z1567 29),(R Z4867 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2302 45),Z5674,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3034 124),Z6756,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,Z6987,(R u65 Z71 65)⟩,⟨Z1095,(R Z4298 u84 84),Z1095,Z1095⟩,⟨Z1840,(R Z5198 u84 84),Z1840,Z1840⟩,⟨Z2522,Z6148,Z2522,Z2522⟩⟩,⟨⟨(R Z295 u72 72),Z3656,(R (R (R Z7237 u24 24) u64 64) u128 128),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),Z4494,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2008 103),(R Z5342 u84 84),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2720 113),Z6420,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z519 12),Z3855,Z7532,(R u12 Z519 12)⟩,⟨Z1415,(R Z4772 u72 72),Z1415,Z1415⟩,⟨(R u106 Z2187 106),Z5516,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2873,Z6606,Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4144,(R (R Z7762 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5064,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u109 Z2325 109),Z5778,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3098 124),Z6799,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7082,(R u65 Z126 65)⟩,⟨Z1137,Z4351,Z1137,Z1137⟩,⟨Z1858,Z5223,Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6206,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3722,Z7316,(R Z325 u39 39)⟩,⟨Z1341,Z4585,Z1341,Z1341⟩,⟨(R u103 Z2029 103),(R Z5381 u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2770,(R Z6464 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z567 12),Z3885,(R Z7572 u24 24),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),(R Z4801 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2220,Z5555,Z2220,Z2220⟩,⟨(R u113 Z2921 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z928,Z4188,(R (R Z7811 u64 64) u128 128),Z928⟩,⟨(R Z1734 u42 42),Z5089,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 Z2383 45),Z5956,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3228,Z6833,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R (R Z6880 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z985 u84 84),Z4234,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1797 103),Z5122,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6014,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3566,Z7118,Z194⟩,⟨Z1178,Z4418,Z1178,Z1178⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5268,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2612 113),Z6270,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,(R (R Z7394 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1380,Z4680,Z1380,Z1380⟩,⟨Z2068,Z5437,Z2068,Z2068⟩,⟨Z2817,Z6518,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4012 u72 72),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z4834 u72 72),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u106 Z2269 106),Z5624,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3016,Z6720,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,Z6953,(R u1 Z43 1)⟩,⟨(R Z1014 u24 24),(R Z4266 u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1827,Z5161,Z1827,Z1827⟩,⟨(R u113 Z2509 113),Z6074,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z264,Z3635,(R (R Z7187 u64 64) u128 128),Z264⟩,⟨(R u96 Z1242 96),Z4456,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1962,(R Z5317 u84 84),Z1962,Z1962⟩,⟨(R u124 Z2659 124),Z6378,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u106 Z492 106),Z3827,Z7512,(R u106 Z492 106)⟩,⟨Z1401,(R Z4755 u72 72),Z1401,Z1401⟩,⟨(R u106 Z2171 106),Z5477,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2841,(R (R Z6566 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),Z4123,(R (R Z7729 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z4875 u72 72),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2313 109),Z5693,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3044,(R Z6767 u24 24),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z7011,(R u1 Z92 1)⟩,⟨(R Z1117 u24 24),Z4314,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1846,(R Z5204 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2526 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3670,Z7267,(R Z299 u72 72)⟩,⟨Z1309,Z4498,Z1309,Z1309⟩,⟨(R u103 Z2012 103),(R Z5348 u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 Z2742 62),Z6428,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z550,Z3873,(R (R Z7545 u64 64) u128 128),Z550⟩,⟨(R u96 Z1440 96),(R Z4779 u72 72),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2196,Z5523,Z2196,Z2196⟩,⟨Z2882,Z6620,Z2882,Z2882⟩⟩,⟨⟨Z883,Z4155,(R (R Z7775 u64 64) u128 128),Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5072,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5802,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3102 124),(R Z6806 u24 24),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3509,Z7086,(R u65 Z130 65)⟩,⟨Z1143,Z4365,Z1143,Z1143⟩,⟨Z1862,Z5230,Z1862,Z1862⟩,⟨Z2574,Z6216,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z342 103),Z3738,Z7325,(R u103 Z342 103)⟩,⟨Z1350,Z4600,Z1350,Z1350⟩,⟨Z2043,(R Z5389 u84 84),Z2043,Z2043⟩,⟨Z2779,(R Z6472 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z574 12),(R Z3979 u72 72),Z7583,(R u12 Z574 12)⟩,⟨(R u93 Z1489 93),(R Z4808 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2229,Z5576,Z2229,Z2229⟩,⟨(R u113 Z2934 113),Z6668,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z933 u84 84),Z4194,(R (R Z7829 u64 64) u128 128),(R Z933 u84 84)⟩,⟨(R u106 Z1749 106),Z5096,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2395 45),Z5966,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6843,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41584 ok41584)
