import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s35490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986815065) (lf 127555160834096) (lf 57349)) (node (lf 48929945346069) (lf 107213926793256) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 7527046286976412385308) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 123159664394326) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 13356032135) (lf 3162391) (lf 8707745998485074772004) (lf 13356032135)) (node (lf 29140078370853) (lf 13691805772) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 8264925058224903012382) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 1098963531296833558) (lf 1810635) (lf 1810635))) (node (node (lf 7527046286980976582794) (lf 3293509) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90671650296583557193433100) (lf 6715389541134645952528) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7822338331541218279556) (lf 15033172008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 140750642249755) (lf 1990819) (lf 1990819))) (node (node (lf 46732801187861) (lf 878296495001272336) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719377) (lf 7822194189957278826520) (lf 3288719377) (lf 3288719377)) (node (lf 7315496973) (lf 8265105211006091182126) (lf 7315496973) (lf 7315496973)) (node (lf 13429720636300764741676) (lf 118756785979406) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597575) (lf 140753864720572) (lf 118760409858116) (lf 1597575)) (node (lf 119309428007049) (lf 878300894926897196) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418967) (lf 7084369465202851627036) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 140747891343368) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110510650499205) (lf 3440927) (lf 8560172052492199690288) (lf 110510650499205)) (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8265006123018195828766) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 15570526312) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911367) (lf 3424599) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 7084369458605781860368) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 100067101294636) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136316053) (lf 963859940119330832) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995961004) (lf 7084369463003828371480) (lf 105564995961004) (lf 105564995961004)) (node (lf 794701) (lf 117659824472116) (lf 794701) (lf 794701)) (node (lf 909421) (lf 135249863294996) (lf 909421) (lf 909421)))) (node (node (node (lf 4630683653) (lf 17248821441) (lf 129757942218856) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 12080930868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105565532897432) (lf 7896125283639350624284) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287332425) (lf 10403037198) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1035927981061849222) (lf 702640709391581200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 175926223011888) (lf 864785690750451752) (lf 175926223011888) (lf 175926223011888)) (node (lf 1827031) (lf 891802896575283236) (lf 1827031) (lf 1827031))) (node (node (lf 3288473613) (lf 3309923) (lf 3288473613) (lf 3288473613)) (node (lf 91276186993368266130636814) (lf 117657408552976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 116559775957036) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327059) (lf 954870333587488792) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 7896125281440327368728) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 116560447045686) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1153012774138593302) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 8560036937906308562980) (lf 2617319431)) (node (lf 10551960982613777399822) (lf 954868679756505152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 963857187447570462) (lf 1548443) (lf 1548443)) (node (lf 123709622395033) (lf 101165472841748) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 95118293049483) (lf 3359035) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154485291) (lf 7526983229984559317008) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 1008906378532012072) (lf 1728707) (lf 1728707)) (node (lf 843811) (lf 882802294390292528) (lf 843811) (lf 843811))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010555477762724118670) (lf 86871619387416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972888033719779464) (lf 8264961095818015064110) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638249700) (lf 828752500785184780) (lf 15638249700) (lf 15638249700))) (node (node (lf 118209782161559) (lf 878296495940796446) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 86871887822876) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 8265096213702441074752) (lf 134705007239381) (lf 134705007239381)) (node (lf 1103514964915290292) (lf 134151425392676) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 548871) (lf 206716105818200) (lf 135251742343216) (lf 548871)) (node (lf 10330573011789929414664) (lf 109955995164712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512780695877238806) (lf 8264916049926136627228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 698139315229851656) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 22541666230281) (lf 3408153) (lf 8560262117887677497380) (lf 22541666230281)) (node (lf 55528894341157) (lf 1008918473160097859) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058205) (lf 7896017198347805163550) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 11141341222) (lf 1826971) (lf 1826971))) (node (node (lf 17043571204107) (lf 3227975) (lf 17043571204107) (lf 17043571204107)) (node (lf 90673421238059478307602444) (lf 7822194185559232315408) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 6715398563727063498796) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1071965573368102982) (lf 7047258181) (lf 7047258181))) (node (node (lf 83418980840616371656237060) (lf 819744752043212816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416605713) (lf 7084333434206809341976) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 8264961099116549947444) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 6125057700878335901710) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335443) (lf 17249001695) (lf 118760544075846) (lf 1335443)) (node (lf 7969822186296669536392) (lf 954857684640227372) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925158) (lf 7896026204447548293148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 10403020812) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 900799099506311300) (lf 3227941) (lf 8560262136579375169606) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 5829855753602429288464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 7822338308443889827870) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 15973179502) (lf 1810645) (lf 1810645))) (node (node (lf 783713206245908618) (lf 3391835) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8707709976289488486564) (lf 8264961079325340647440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 40136939708425) (lf 105564659515436) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 108860778528776) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 711652308504789016) (lf 117110136283269) (lf 117110136283269)) (node (lf 105564995944592) (lf 7896026202248525037592) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510157841) (lf 8265105214304626065460) (lf 6510157841) (lf 6510157841)) (node (lf 909361) (lf 8560027921910960783380) (lf 909361) (lf 909361)))) (node (node (node (lf 11074084997) (lf 3195139) (lf 135255768875116) (lf 11074084997)) (node (lf 85837127663780156267462668) (lf 864791188510081078) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 123155772080156) (lf 499755) (lf 499755)) (node (lf 5973385241) (lf 792718756098211854) (lf 5973385241) (lf 5973385241))) (node (node (lf 42333143932939) (lf 3457327) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727112241189) (lf 6715317483540607893520) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 954857684640038952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321753) (lf 140748495478820) (lf 6510321753) (lf 6510321753))) (node (node (lf 97316511015049) (lf 3285391) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524510351) (lf 6346382606463792283672) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745161) (lf 8265096202707324796972) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 1153040260990173192) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 774708756574732316) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464594523139899412) (lf 123155503644696) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679253) (lf 972878684648833046) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4764852231) (lf 3293449) (lf 7305703376888051138596) (lf 4764852231)) (node (lf 999886538786652302) (lf 1008911880586788928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 6715389548831227346974) (lf 1466539) (lf 1466539)) (node (lf 1008925627771322520) (lf 10403102742) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 774698303698042896) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 963875879145439272) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1071953478740197424) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 819738698689347608) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044953874296242312) (lf 7822284274044454305838) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638233288) (lf 8560027917512914272268) (lf 15638233288) (lf 15638233288))) (node (node (lf 100615985488007) (lf 864777994370547742) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859460757) (lf 774704900767809564) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 117661166649416) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798647) (lf 12349390886) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1106053) (lf 1007723) (lf 14497022040) (lf 1106053)) (node (lf 84122774184073) (lf 548904) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 95667980976156) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 792718755695558664) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 79791760605864921497911300) (lf 3375389) (lf 1044936279760633894) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 14362001443) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548445) (lf 7527091324072197799966) (lf 1548445) (lf 1548445)) (node (lf 999920077649821850) (lf 1507483) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9961376916589078724614) (lf 3178833) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 95119232770189) (lf 95667175669776) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023060679) (lf 7895990184446622285868) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 140751984877656) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626131) (lf 878307490117713936) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477609) (lf 7822203197156533583896) (lf 4362477609) (lf 4362477609)) (node (lf 1062970472097464516) (lf 7527172400960118521908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 8781388847497343172622) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 872488965) (lf 16577847487) (lf 135253218738246) (lf 872488965)) (node (lf 253979) (lf 900815587817930787) (lf 253979) (lf 253979)) (node (lf 9076653868811560468630) (lf 7822284264148849655836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 792718755963994124) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1138699) (lf 3162407) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 6715299469142098378768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564847) (lf 117658348077086) (lf 1564847) (lf 1564847)) (node (lf 1810589) (lf 16510050422) (lf 1810589) (lf 1810589))) (node (node (lf 9346855575561) (lf 3375457) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488437388) (lf 8265006115321614434320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333745223) (lf 7527172396562072010796) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 135249057988616) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230218758660702340) (lf 819738699561877528) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405331) (lf 7822284261949826400280) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 7822284278442500816950) (lf 1728595) (lf 1728595)) (node (lf 860209) (lf 90170020102166) (lf 860209) (lf 860209)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 135256305746036) (lf 13221601413)) (node (lf 990878240020267148) (lf 900825483422752832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 774706000279437342) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 972862741193359374) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 24740957888517) (lf 3473717) (lf 24740957888517) (lf 24740957888517)) (node (lf 26940786647049) (lf 7822122127965194256400) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620096901296) (lf 900815587817930792) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709958095064) (lf 882796796832153638) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 792713258540826760) (lf 3277173) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221927) (lf 7526974227183351070744) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906183) (lf 98967723868206) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 96766418878476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301523) (lf 864776894858919964) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 711654505716105244) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 112163071557696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 96768029491236) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 9076590807967389319204) (lf 10134560903)) (node (lf 303139) (lf 13422362659) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 7822194193255813709854) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 747682760361295894) (lf 761883) (lf 761883))) (node (node (lf 112711552868493) (lf 3473729) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772016811) (lf 864770297587630096) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 954873077803057192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 108864000450630) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465171) (lf 734172510832263184) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622125) (lf 10200875032) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758980235) (lf 112161863598126) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1153011673955860492) (lf 15906726091) (lf 15906726091))) (node (node (lf 6715326495144419672198) (lf 10940039198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 10469310492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 116561923440716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 129753513033766) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597573) (lf 17248919741) (lf 16376070260) (lf 1597573)) (node (lf 119309428007063) (lf 123156241842216) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669479) (lf 7527082315773431414812) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 972862740790706184) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 84122371432583) (lf 3490077) (lf 1153049059096592422) (lf 84122371432583)) (node (lf 810742502000967812) (lf 15033172003) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592287) (lf 7379562407478526738462) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 13288824902) (lf 6510321693) (lf 6510321693))) (node (node (lf 87420906365063) (lf 3424597) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390243469) (lf 7527082309176361648144) (lf 97318390243469) (lf 97318390243469)) (node (lf 963880284776317062) (lf 7822230229749414133804) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 76974940848136) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339658901) (lf 9664225296) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524526737) (lf 7527082313574408159256) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854107422429315212) (lf 7822338320538517733428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 12349243412) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409392645) (lf 140753462083774) (lf 130856380121176) (lf 1409392645)) (node (lf 1269907) (lf 13087653934) (lf 1269907) (lf 1269907)) (node (lf 106115288703129) (lf 109961632350236) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288983) (lf 1044920335097200652) (lf 6510288983) (lf 6510288983))) (node (node (lf 13624254603) (lf 3309863) (lf 13624254603) (lf 13624254603)) (node (lf 127005875298439) (lf 83572547584016) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702576) (lf 8265105202209998159902) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815))) (node (node (lf 1140973577) (lf 3490145) (lf 1140973577) (lf 1140973577)) (node (lf 61026184060943) (lf 8265042144118633463824) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028805) (lf 112161729380396) (lf 7047028805) (lf 7047028805)) (node (lf 7986798631) (lf 828753600028393480) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 10201096216) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308936883) (lf 7896107267041817853976) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 112162400469046) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 118757322850326) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 828753601907441700) (lf 7231862348606289805445)) (node (lf 1302559) (lf 12885426211) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 900806791724859422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509721) (lf 10403086356) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 81000834017453136398098436) (lf 3408183) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 10920940892388331929636) (lf 6641539514444890226704) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 680003) (lf 918833285130780712) (lf 680003) (lf 680003)) (node (lf 140752589652184) (lf 1071947981182058534) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1204243) (lf 3309943) (lf 1204243) (lf 1204243)) (node (lf 96218744414351) (lf 8264843990133075312664) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502109321) (lf 7527091332868290822190) (lf 119310502109321) (lf 119310502109321)) (node (lf 860233) (lf 127552744914956) (lf 860233) (lf 860233))) (node (node (lf 100615985504407) (lf 954870333855924252) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 6715326497336932417564) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 116561118134336) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443547861) (lf 118758262374436) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 3391763) (lf 1044936279626416164) (lf 11208351879)) (node (lf 1368227) (lf 963880277192015939) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 7527055295275178770462) (lf 4094074925) (lf 4094074925)) (node (lf 1007699) (lf 891797948437413910) (lf 1007699) (lf 1007699))) (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 954842291477217296) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111478853765) (lf 954875276826345512) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 891820488761327684) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 878288798419763216) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189333009) (lf 6715389545532692463640) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928551710789) (lf 117659421818926) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071986469458493610) (lf 91268994875406) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026205551489900678) (lf 963857187447791646) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 6420241642551826022428) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 8265096220299510841420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 12349472816) (lf 135805189939383) (lf 135805189939383)))))) (node (node (node (node (node (lf 90117) (lf 7852597337) (lf 129754184122416) (lf 90117)) (node (lf 48929945346057) (lf 95668450738216) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437260579116744491030) (lf 94568469331996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426915254343) (lf 8265105231896812109908) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7305658333200028598407) (lf 3277079) (lf 8781532974780047196196) (lf 7305658333200028598407)) (node (lf 55528357437477) (lf 954875276826345539) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953559197) (lf 7379508364282998194206) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 1107970730551590934) (lf 1810587) (lf 1810587))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651620) (lf 7084324422609508073488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 963886874261880872) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 140750642700356) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83417800140907063963435012) (lf 783715955024183312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 7895981166252251250712) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551661581) (lf 7527091336166825705524) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 127552879132686) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1204363) (lf 140753327849660) (lf 127556503011396) (lf 1204363)) (node (lf 828746454143238280) (lf 864785697394393132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322663) (lf 7527091322972686172188) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 698136016963354636) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 110511187370117) (lf 3522847) (lf 8560181059691454447664) (lf 110511187370117)) (node (lf 30239724216359) (lf 1008922871206674499) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575599) (lf 109961766567966) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 15570264168) (lf 1843421) (lf 1843421))) (node (node (lf 6420178585566483398790) (lf 3490135) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884133) (lf 7527091316375616405520) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528773) (lf 7896026213243641315372) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 96766150443016) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 963877532305375248) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318457409680) (lf 7527091320773662916632) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510190609) (lf 123157382692916) (lf 6510190609) (lf 6510190609)) (node (lf 7449976881) (lf 6493992585651732906004) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 4630814725) (lf 17248821441) (lf 130857453863016) (lf 4630814725)) (node (lf 10478164980977407000588) (lf 12080144436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532881048) (lf 8265060165114212745244) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 9530466318) (lf 6510288981) (lf 6510288981))) (node (node (lf 1155085) (lf 3440941) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 6346382602065745772560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691389105) (lf 900814488306286632) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 1044925283906158628) (lf 14967038111) (lf 14967038111))) (node (node (lf 3288473609) (lf 3342691) (lf 3288473609) (lf 3288473609)) (node (lf 91277957943850287122169894) (lf 123154966773776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7047159881) (lf 117659287601196) (lf 7047159881) (lf 7047159881)) (node (lf 15638257831) (lf 7969885227341442498568) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836371475) (lf 963853888912908312) (lf 47830836371475) (lf 47830836371475)) (node (lf 29140480991253) (lf 8265060162915189489688) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 7969786155846221561878) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 8707610890496253411364) (lf 4764803079)) (node (lf 105014031999119) (lf 963875879145439267) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 1008893184392364062) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 891797948303196180) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 112710479093899) (lf 3391803) (lf 112710479093899) (lf 112710479093899)) (node (lf 3020251147) (lf 86871082516496) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 918839882200645672) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 891809493645049904) (lf 942147) (lf 942147))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 7822131139562495524888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 7379562416274619760686) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541542600) (lf 7231862344203410636812) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985488019) (lf 783715955963707422) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025317) (lf 7822131141761518780444) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 112163608428616) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 135250937036836) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 206716105719896) (lf 17181311024) (lf 155659)) (node (lf 1261056275853262868) (lf 112161125400616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512784544503480342) (lf 6715398554930970476572) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151174) (lf 10402988040) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 40134926082057) (lf 3424537) (lf 1153049058962374692) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 14227767331) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548469) (lf 8264952079822667284510) (lf 1548469) (lf 1548469)) (node (lf 1728715) (lf 11141079078) (lf 1728715) (lf 1728715))) (node (node (lf 25840603766799) (lf 3260743) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390292645) (lf 8264916043329066860560) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027664485213765386246) (lf 7084333445201925619756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 140750776918086) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657363) (lf 819734301515366416) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477613) (lf 7379481339386699038744) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 7527136372163099492404) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 6493992582353198022670) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597587) (lf 17249001663) (lf 127556637229126) (lf 1597587)) (node (lf 972878684850667656) (lf 963877534184423468) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 8264961085922410414108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 9396248588) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 900803497552822404) (lf 3260709) (lf 1153040265150922822) (lf 900803497552822404)) (node (lf 88859811120685952419553314) (lf 684626310882066448) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292319) (lf 7896125284738862252062) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 16375832692) (lf 14832803997) (lf 14832803997))) (node (node (lf 783713206245908614) (lf 3440987) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8707655931444491223180) (lf 7527136352371890192400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286983) (lf 7822284272944942678060) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 118756383326216) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 89620398538776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 598033) (lf 7379562420672666271798) (lf 598033) (lf 598033)) (node (lf 893033) (lf 8560081965106489327636) (lf 893033) (lf 893033)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 17181802604) (lf 13221568645)) (node (lf 103914386137229) (lf 12215148598) (lf 103914386137229) (lf 103914386137229)) (node (lf 499739) (lf 7896161312436369653788) (lf 499739) (lf 499739)) (node (lf 6510288969) (lf 101165472792590) (lf 6510288969) (lf 6510288969))) (node (node (lf 24740957921293) (lf 3375413) (lf 24740957921293) (lf 24740957921293)) (node (lf 26940786663433) (lf 7084252365015470014480) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 1008900880973791272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 140748495216676) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403519221931) (lf 6420169582758764707864) (lf 131403519221931) (lf 131403519221931)) (node (lf 119310502125765) (lf 8265105209906579554348) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 78074720927756) (lf 16577781959) (lf 16577781959))) (node (node (lf 84022336846697872777953286) (lf 878296495806578716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363716799950764785700) (lf 7896161310237346398232) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327403610133) (lf 109964048269376) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679221) (lf 1153040261929697302) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 7969786163542802956324) (lf 4764917767)) (node (lf 999903581552459926) (lf 918844280247222307) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466523) (lf 7084324430306089467934) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 738672804676984854) (lf 778333) (lf 778333))) (node (node (lf 112709673787525) (lf 3375425) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234443) (lf 783705503087001616) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 1008911876090232872) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 1107982275759226928) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 864774695634141208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 8707601870102859120652) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 900827138461597726) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 783712100156768284) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 123158724870216) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1138821) (lf 17248985325) (lf 15570763880) (lf 1138821)) (node (lf 101715094462613) (lf 1597480) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 7822203199355556839452) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415315) (lf 101165472743432) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 79791760605869319544422404) (lf 3391773) (lf 1107986674543935526) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 14362632278) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1507451) (lf 1810525) (lf 1810525))) (node (node (lf 9961448974183116652550) (lf 3244369) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739125925) (lf 8264925050528321617936) (lf 130303739125925) (lf 130303739125925)) (node (lf 118210990497927) (lf 8264925065921484406828) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 1071984265065775208) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670547) (lf 900809545336029200) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288670225) (lf 7895990173451506008088) (lf 3288670225) (lf 3288670225)) (node (lf 990904631520952460) (lf 109963242962996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 1153018271159943182) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409359877) (lf 140753999085790) (lf 17181491270) (lf 1409359877)) (node (lf 221203) (lf 900815593925050414) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 101165472776204) (lf 5973401685) (lf 5973401685))) (node (node (lf 1006739467) (lf 3211559) (lf 1006739467) (lf 1006739467)) (node (lf 100617059360903) (lf 7084234350616960499728) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564831) (lf 123155906297886) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 16509788278) (lf 1826911) (lf 1826911))) (node (node (lf 26939175854093) (lf 3408225) (lf 26939175854093) (lf 26939175854093)) (node (lf 1433647) (lf 7527172381168909221904) (lf 1433647) (lf 1433647)) (node (lf 48933166964745) (lf 109962706092076) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 17180983304) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309060) (lf 864774695835664408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7717969971) (lf 8265006119719660945432) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 8265006136212335362102) (lf 5839167571) (lf 5839167571)) (node (lf 1657385143260479536) (lf 96767089967126) (lf 1657385143260479536) (lf 1657385143260479536)))) (node (node (node (lf 11074183301) (lf 3326211) (lf 17181868148) (lf 11074183301)) (node (lf 990895282651873428) (lf 918839882200645667) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516123) (lf 783713199668396062) (lf 516123) (lf 516123)) (node (lf 119311441764553) (lf 1044920335231418382) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 42333143932933) (lf 3506485) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727649128485) (lf 711647908646338576) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 11677319208) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 891803996086911014) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96766755192972) (lf 3162487) (lf 96766755192972) (lf 96766755192972)) (node (lf 105015240155279) (lf 85772107743256) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502125705) (lf 8264952088618760306734) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 12349177868) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834835) (lf 10940022812) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 6346391615862070296604) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 7822338327135587500096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 12349374500) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 1153018272636338212) (lf 11208302727)) (node (lf 319523) (lf 13423108168) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 792718756635082774) (lf 778323) (lf 778323))) (node (node (lf 95118293049477) (lf 3506497) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 900799095143464976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 963880277192015912) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 127555698122856) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 878287698908119056) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189365777) (lf 1008889885857480728) (lf 26941189365777) (lf 26941189365777)) (node (lf 1053954476615417994) (lf 7822338317239982850094) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 7969876222341210996748) (lf 15906726059) (lf 15906726059))) (node (node (lf 7895918115861830975622) (lf 10603749406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 954848888546983964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 117661435084876) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781975) (lf 130853024677926) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1138823) (lf 16443613373) (lf 16510287990) (lf 1138823)) (node (lf 101715094446217) (lf 783720896249823267) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1044920334828765192) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 110510650499207) (lf 3522845) (lf 972878686393663536) (lf 110510650499207)) (node (lf 1026919682631049378) (lf 15033720928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 13288562758) (lf 6241820749) (lf 6241820749))) (node (node (lf 96216999387271) (lf 3539285) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577765) (lf 98965710602256) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035937878814244998) (lf 8264952087519248678956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 78074452492296) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525703317) (lf 13087408144) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783057) (lf 98966247473176) (lf 106114751783057) (lf 106114751783057)) (node (lf 1062970472097415308) (lf 7896125296833490157620) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 108861583835156) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483134469) (lf 135255903944894) (lf 134154915053656) (lf 2483134469)) (node (lf 1269899) (lf 1008901984982138926) (lf 1269899) (lf 1269899)) (node (lf 105565532897460) (lf 7896107269240841109532) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348761) (lf 1071941932861472780) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 11476787339) (lf 3326247) (lf 11476787339) (lf 11476787339)) (node (lf 819750800901554310) (lf 7822104113566684741648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 175926223028284) (lf 783720896249823272) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321431) (lf 792723704772952100) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288473615) (lf 3514795) (lf 3288473615) (lf 3288473615)) (node (lf 25841409253391) (lf 112159850332176) (lf 25841409253391) (lf 25841409253391)) (node (lf 4899512329) (lf 7822338316140471222316) (lf 4899512329) (lf 4899512329)) (node (lf 6912794663) (lf 7969741112153366380552) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 13087473688) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 8265042148516679974936) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 7822338321638029361206) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 127553416003606) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7231871364596804927524) (lf 1105927)) (node (lf 10551816850382935736334) (lf 12886237248) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 918821190502776862) (lf 1564861) (lf 1564861)) (node (lf 119311441666201) (lf 738675560972320788) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 86321394720907) (lf 3424567) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920940892388331929608) (lf 6715326490739862650896) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1614019) (lf 864791188308672552) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1107976778201088038) (lf 843877) (lf 843877))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 6346391613663047041048) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 100067235512366) (lf 128106595131529) (lf 128106595131529)) (node (lf 860201) (lf 135249326424076) (lf 860201) (lf 860201))) (node (node (lf 118208171548823) (lf 1008913529384468508) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 7084261378811794538524) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 117660629778496) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443547829) (lf 127554355527716) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 7305793448880598712356) (lf 13355835527)) (node (lf 1400995) (lf 13690830883) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 95668115193886) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 972862741730230294) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 963849490866176016) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377247941) (lf 963882476215304232) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 972885282054144068) (lf 1925315) (lf 1925315))) (node (node (lf 46732801155093) (lf 107212047712272) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719401) (lf 7084324427007554584600) (lf 3288719401) (lf 3288719401)) (node (lf 6241755205) (lf 123156980039726) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 96766553096206) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551422750854) (lf 963877533244899358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 6641602571436743295004) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 8265105227498765598796) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1112522164304265398) (lf 107763951239216) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 155653) (lf 1693418338862825560) (lf 130853695766576) (lf 155653)) (node (lf 48929945329673) (lf 107214061027368) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 7822194192156302082076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 698134917183275016) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1122313) (lf 3293463) (lf 7969885242734605287460) (lf 1122313)) (node (lf 55528894308389) (lf 954875284275494988) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581245) (lf 7527082316872943042590) (lf 1581245) (lf 1581245)) (node (lf 1827027) (lf 11007123492) (lf 1827027) (lf 1827027))) (node (node (lf 7527046286980976582788) (lf 3162439) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90673421184014633310388236) (lf 7527046280379342618640) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 1008922871206674472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 972886381565771846) (lf 1876069) (lf 1876069))) (node (node (lf 83418980840616371656237074) (lf 878297594512916496) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 26941055115281) (lf 8264916047727113371672) (lf 26941055115281) (lf 26941055115281)) (node (lf 130305886871749) (lf 100067638165556) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 135249460641806) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1335435) (lf 134156258083004) (lf 135253084520516) (lf 1335435)) (node (lf 972861642219094152) (lf 900814488306475052) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135801968320663) (lf 100066027552796) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 698139315498287116) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 110511187435657) (lf 3178789) (lf 8560262135479863541828) (lf 110511187435657)) (node (lf 30239724199943) (lf 1008922877850550356) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 8265042151815214858270) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 15838961772) (lf 15101304989) (lf 15101304989))) (node (node (lf 711647915559436422) (lf 3539287) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739076749) (lf 100065222246416) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166964805) (lf 8264961094718503436332) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 12349145096) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 1008895936393117712) (lf 117108525670533) (lf 117108525670533)) (node (lf 864788446912544912) (lf 100065759117336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 630801) (lf 7896161325630509187124) (lf 630801) (lf 630801)) (node (lf 909417) (lf 7231862348601457147924) (lf 909417) (lf 909417)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 135255500439656) (lf 9463472261)) (node (lf 10478164998020038606868) (lf 1008905283517022260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 116558702215196) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 738675560569667598) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 24740152582155) (lf 3457325) (lf 24740152582155) (lf 24740152582155)) (node (lf 26940786663461) (lf 6420169578360718196752) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744825) (lf 918828887084204072) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 1071946881670430756) (lf 1826975) (lf 1826975))) (node (node (lf 79724190736521) (lf 3359083) (lf 79724190736521) (lf 79724190736521)) (node (lf 91277957943850287122169870) (lf 8265096187314162008080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973286921) (lf 123156845821996) (lf 5973286921) (lf 5973286921)) (node (lf 16577847527) (lf 1153030365385375752) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650327047) (lf 878288799225069596) (lf 30238650327047) (lf 30238650327047)) (node (lf 64324987412517) (lf 116558433779736) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 1108019665060905138) (lf 8707655918795945803798) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1543626759) (lf 3227913) (lf 8781397866791225835556) (lf 1543626759)) (node (lf 122606218043535) (lf 963875879145463872) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 1008925627905638552) (lf 1044920335634071572) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 112711552835723) (lf 3440955) (lf 112711552835723) (lf 112711552835723)) (node (lf 7181017131) (lf 7822131135164449013776) (lf 7181017131) (lf 7181017131)) (node (lf 55531042086981) (lf 12885426216) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 972874286937866288) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 8264852997332330070040) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262138234951729288) (lf 7527136368864564609070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 7305649320498383061004) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171532435) (lf 878297595452440606) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025301) (lf 7895918118056491204636) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 7822338331533634011208) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896951) (lf 17181212708) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 548883) (lf 206715971502168) (lf 13154844740) (lf 548883)) (node (lf 1261056275853262856) (lf 112163272884264) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107957927) (lf 7084333436405832597532) (lf 101717107957927) (lf 101717107957927)) (node (lf 103366625961301253300994070) (lf 738675560167014408) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79790579942186610048679940) (lf 3490073) (lf 828759099599880230) (lf 79790579942186610048679940)) (node (lf 88255274414891845003001860) (lf 14227767363) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12684992669) (lf 7084369466302363254814) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 11812429872) (lf 1728667) (lf 1728667))) (node (node (lf 25840603750411) (lf 3293511) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390292621) (lf 6715398548333900709904) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027736542807803314182) (lf 95669054717996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 1044953871208480856) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516071190675) (lf 864780748316999696) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288702993) (lf 7527055291976643887128) (lf 3288702993) (lf 3288702993)) (node (lf 121509793800333) (lf 105565196386356) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 8560027918612425900046) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 7158066364012550996100) (lf 17248936159) (lf 129755660517446) (lf 7158066364012550996100)) (node (lf 972878684850651272) (lf 1008900885470511148) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 7527136358968959959068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 738675560435449868) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900803498022609030) (lf 3309861) (lf 8707908156658962727000) (lf 900803498022609030)) (node (lf 88859811084653856798556166) (lf 6346364587667236257808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564855) (lf 8265060166213724373022) (lf 1564855) (lf 1564855)) (node (lf 1810637) (lf 16375570548) (lf 1810637) (lf 1810637))) (node (node (lf 783713206178758790) (lf 3539291) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488486540) (lf 105562780467216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028807) (lf 7896071249239915102252) (lf 7047028807) (lf 7047028807)) (node (lf 7449944167) (lf 127552476479496) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822122132367603810436) (lf 878296495538143256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 7527136356769936703512) (lf 3691421747) (lf 3691421747)) (node (lf 794641) (lf 7527136373262611120182) (lf 794641) (lf 794641)) (node (lf 7315726385) (lf 140749837598740) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 135255903092846) (lf 10000375941)) (node (lf 121506572181645) (lf 12214362166) (lf 121506572181645) (lf 121506572181645)) (node (lf 1007677) (lf 8265096193911231774748) (lf 1007677) (lf 1007677)) (node (lf 6510288921) (lf 882790748645785614) (lf 6510288921) (lf 6510288921))) (node (node (lf 42333143965709) (lf 3391797) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727649128487) (lf 7379400270195359711248) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151792) (lf 819750793317302312) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345490649) (lf 792724804284579878) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 792713258540826760) (lf 3482023) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155303) (lf 6715317487938654404632) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147973) (lf 7084360467899201519662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517438318590189256710) (lf 783715955829489692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716799950764785684) (lf 8265096191712208519192) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327135043605) (lf 7896107289032050409536) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 1153052356557783062) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 8560081973902582349860) (lf 4765048839)) (node (lf 999903581552459918) (lf 918844280247222339) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 7527046288075924013086) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 738675561106538518) (lf 761939) (lf 761939))) (node (node (lf 95118293082253) (lf 3408193) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772000427) (lf 810727101253877776) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 918844280247222312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 1107982273611743280) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 734170311808974864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 900803493189976088) (lf 1450033) (lf 1450033)) (node (lf 7181279307) (lf 8265006131814288850990) (lf 7181279307) (lf 7181279307)) (node (lf 109412288176133265261412394) (lf 8781388846397831544844) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782210711) (lf 918821190502998046) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 864776894657396764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 8265096218100487585864) (lf 134705007206549) (lf 134705007206549)) (node (lf 13798700558169410289718) (lf 118758396592166) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1204357) (lf 17248985309) (lf 15839199340) (lf 1204357)) (node (lf 101715094462601) (lf 116559171977256) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 7895990175650529263644) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 882790748243132424) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79791760605869320014209030) (lf 3440925) (lf 8560262118987189125158) (lf 79791760605869320014209030)) (node (lf 125905692565637) (lf 14362001475) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362592311) (lf 7896026205547059920926) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 13154607172) (lf 6510321749) (lf 6510321749))) (node (node (lf 87420906365067) (lf 3375445) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125901) (lf 7084360451406527102992) (lf 130303739125901) (lf 130303739125901)) (node (lf 127008023044231) (lf 7527082324569524437036) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 1108013062084804712) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136283283) (lf 900827137522073616) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362477585) (lf 8264925054926368129048) (lf 4362477585) (lf 4362477585)) (node (lf 1062962225558880396) (lf 8265042163909842763828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960495) (lf 90169885884436) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 2483101701) (lf 140753999085758) (lf 127557845188696) (lf 2483101701)) (node (lf 1286299) (lf 918829992434565166) (lf 1286299) (lf 1286299)) (node (lf 101717107974297) (lf 8265006121918684200988) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 882790748511567884) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9597722763) (lf 3227943) (lf 9597722763) (lf 9597722763)) (node (lf 127005875364007) (lf 7379382255796850196496) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 7896161313535881281566) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 2097307) (lf 6510338135) (lf 6510338135))) (node (node (lf 1140973581) (lf 3440993) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 109960827043856) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259986953) (lf 7822320301741961707564) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 828752500516749320) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237015) (lf 900803493190197272) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 109961363914776) (lf 12282405043) (lf 12282405043)) (node (lf 7718215763) (lf 109963377180726) (lf 7718215763) (lf 7718215763)) (node (lf 7986913395) (lf 12349259798) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 17181884534) (lf 13221666949)) (node (lf 990895282651873420) (lf 918839882200670272) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1007679) (lf 819741997224230942) (lf 1007679) (lf 1007679)) (node (lf 119311441764505) (lf 1071941932995690510) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 42334217805837) (lf 3522869) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112224777) (lf 6346391609265000529936) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 954858784151683112) (lf 581699) (lf 581699)) (node (lf 140752589668572) (lf 972868789379727398) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96766755192968) (lf 3252619) (lf 96766755192968) (lf 96766755192968)) (node (lf 131404458762415) (lf 7822122132363240767512) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147913) (lf 7084369475098456277038) (lf 128106595147913) (lf 128106595147913)) (node (lf 860263) (lf 108861046964236) (lf 860263) (lf 860263))) (node (node (lf 118207768879251) (lf 10469531676) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025331) (lf 6420178592157042720796) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974708232082422267924) (lf 7896125303430559924288) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662517) (lf 107763145932836) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 882806693040783396) (lf 13355786375)) (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 8264916051025648255006) (lf 4362575917) (lf 4362575917)) (node (lf 1007711) (lf 101165472858134) (lf 1007711) (lf 1007711))) (node (node (lf 112710479093893) (lf 3522881) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 918813493921382416) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 1008916274136809512) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 130854233006190) (lf 1892547) (lf 1892547))) (node (node (lf 15944596496389) (lf 734173610343907344) (lf 15944596496389) (lf 15944596496389)) (node (lf 3288719405) (lf 6420241640352802766872) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 8265060175009817395246) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 8707836057283482812428) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551489900690) (lf 13087522846) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 963856087935942684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 123158993305676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 135251071254566) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204359) (lf 140753864851676) (lf 2097336) (lf 1204359)) (node (lf 119307280490633) (lf 783720904101576748) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 7822230220953321111580) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1071941932593037320) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 110511187370119) (lf 3359007) (lf 1044936280431722544) (lf 110511187370119)) (node (lf 1026915284114751620) (lf 15033172035) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228309023) (lf 105563719991326) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 14496784472) (lf 6241820701) (lf 6241820701))) (node (node (lf 96217938927759) (lf 3359063) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511117) (lf 7822230214356251344912) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 7084369473998944649260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 82472499068936) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190661) (lf 954852740864573456) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 7896017195049270280216) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510190665) (lf 8265060178308352278580) (lf 6510190665) (lf 6510190665)) (node (lf 131407344877742) (lf 118757188632596) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 4630618117) (lf 2105569) (lf 135254426697816) (lf 4630618117)) (node (lf 1286173) (lf 819754092724666420) (lf 1286173) (lf 1286173)) (node (lf 864792845495992472) (lf 112160655638556) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401673) (lf 1107970729880502284) (lf 5973401673) (lf 5973401673))) (node (node (lf 13624270987) (lf 3375401) (lf 13624270987) (lf 13624270987)) (node (lf 1035927981531652258) (lf 7895891089861657165840) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1441187619047702576) (lf 810742494416699432) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 101166076878884) (lf 1843423) (lf 1843423))) (node (node (lf 26939175837705) (lf 3539297) (lf 26939175837705) (lf 26939175837705)) (node (lf 61027123585063) (lf 7822338300747308433424) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333745221) (lf 7896125292435443646508) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1044936277747367944) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830433718279) (lf 954852741401444376) (lf 47830433718279) (lf 47830433718279)) (node (lf 16308953267) (lf 112160387203096) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 7896125297933001785398) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 135249997512726) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 7305658340891777351716) (lf 1006706695)) (node (lf 10551960965571011592206) (lf 12885450816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 10603528222) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 747682760227078164) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 95117487743115) (lf 3506487) (lf 95117487743115) (lf 95117487743115)) (node (lf 10920940892388331913224) (lf 7084261372214724771856) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1630403) (lf 12214255656) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 140748629696550) (lf 876647) (lf 876647))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 131403384971407) (lf 6420178589958019465240) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 7822239238048180518958) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 17181016076) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615582834823) (lf 89620801191966) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447589) (lf 7379409283991684235292) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 123158187999296) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443416757) (lf 129753378816036) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208417415) (lf 3195157) (lf 7969876235535350530084) (lf 11208417415)) (node (lf 1466531) (lf 13691543628) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 7822203200455068467230) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 1044920335768289302) (lf 1827037) (lf 1827037))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926672416781) (lf 1008885487810969616) (lf 59926672416781) (lf 59926672416781)) (node (lf 117111747289221) (lf 1008918473160097832) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 1044942876092203076) (lf 1925283) (lf 1925283))) (node (node (lf 29139004465157) (lf 774708755769425936) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737416622097) (lf 7527046284777389129752) (lf 35737416622097) (lf 35737416622097)) (node (lf 7315497029) (lf 7896161322331974303790) (lf 7315497029) (lf 7315497029)) (node (lf 7315742797) (lf 12349194254) (lf 7315742797) (lf 7315742797))) (node (node (lf 1253401) (lf 1008895937332641822) (lf 1253401) (lf 1253401)) (node (lf 65424633258023) (lf 6715389547731715719196) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 117661971955796) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 108863462883376) (lf 7986913385) (lf 7986913385)))))) (node (node (node (node (node (lf 548869) (lf 206716105818216) (lf 134152230699056) (lf 548869)) (node (lf 1261021641035644936) (lf 109962102112296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 7895981168451274506268) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254295) (lf 698136016694919176) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 13745036271623) (lf 3375385) (lf 8560181053094384680996) (lf 13745036271623)) (node (lf 29140078338053) (lf 963882476215304259) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 98966650126366) (lf 12685058221) (lf 12685058221)) (node (lf 1827019) (lf 11006861348) (lf 1827019) (lf 1827019))) (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 94567664025616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 1008923970718318632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1044943975603830854) (lf 7852597349) (lf 7852597349))) (node (node (lf 83418980840614172431630340) (lf 810737552788455440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288703017) (lf 6715398552731947221016) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 7822239241346715402292) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 17181032462) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1597579) (lf 17249001711) (lf 17181474884) (lf 1597579)) (node (lf 972878684850667668) (lf 13087637548) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7010591510958326464662) (lf 7822239228152575868956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 698140415009931276) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 684626317392527492) (lf 3195173) (lf 8707836088069808390212) (lf 684626317392527492)) (node (lf 56628540203047) (lf 5756068777307456864272) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581247) (lf 112160789856286) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 15838699628) (lf 14832804045) (lf 14832804045))) (node (node (lf 783705509597364358) (lf 3359067) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936768500368374268044) (lf 7822239221555506102288) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259987013) (lf 7527136367765052981292) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 107761266884616) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 1008885487811190800) (lf 117110136348821) (lf 117110136348821)) (node (lf 105564995960976) (lf 7822239225953552613400) (lf 105564995960976) (lf 105564995960976)) (node (lf 794697) (lf 8265096207105371308084) (lf 794697) (lf 794697)) (node (lf 7449944113) (lf 7969732111551181389844) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 17181769832) (lf 10000343173)) (node (lf 10478164998020038606860) (lf 864791188308672547) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 117658213859356) (lf 499763) (lf 499763)) (node (lf 5973385289) (lf 747682759824424974) (lf 5973385289) (lf 5973385289))) (node (node (lf 24740957888523) (lf 3359023) (lf 24740957888523) (lf 24740957888523)) (node (lf 22542605918217) (lf 6641530507245635469328) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 11543085096) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297))) (node (node (lf 97316511015053) (lf 3244397) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524510375) (lf 5829873772398985314328) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047028745) (lf 7896161321232462676012) (lf 7047028745) (lf 7047028745)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836371463) (lf 89620666974236) (lf 47830836371463) (lf 47830836371463)) (node (lf 64324987297813) (lf 117657945423896) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 8265096208204882935862) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1153018271696814102) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617368583) (lf 3260681) (lf 828759099465662500) (lf 2617368583)) (node (lf 855771350710796430) (lf 1008911876090232867) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 1071941933398343700) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 86321394720901) (lf 3473723) (lf 86321394720901) (lf 86321394720901)) (node (lf 7181033515) (lf 8264852992934283558928) (lf 7181033515) (lf 7181033515)) (node (lf 46734412128261) (lf 954868679756480552) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 1044931880975925296) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 783709901133512728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044953874296258696) (lf 105564793733166) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638249672) (lf 7969732107153134878732) (lf 15638249672) (lf 15638249672))) (node (node (lf 118209782145171) (lf 810734798842003486) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996881045) (lf 8264852999531353325596) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 116561655005256) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 96768163708966) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007731) (lf 13289062470) (lf 77978150488493595035746308)) (node (lf 1261056275853246472) (lf 1335336) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101717107957911) (lf 7527055294175667142684) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 747682759421771784) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 79791760533807327459983364) (lf 3522841) (lf 972878685722574886) (lf 79791760533807327459983364)) (node (lf 88255274414894044026257412) (lf 14228676692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548461) (lf 7379517371482252951582) (lf 1548461) (lf 1548461)) (node (lf 1663131) (lf 11812167728) (lf 1663131) (lf 1663131))) (node (node (lf 25840603750407) (lf 3342663) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577771) (lf 7084333429808762830864) (lf 130304007577771) (lf 130304007577771)) (node (lf 98531217821732469624815622) (lf 7822203208151649861676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1071975468972752984) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235091) (lf 864770297789153296) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416572945) (lf 95667712540696) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886822541) (lf 8265006135112823734324) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 8707601871202370748430) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1089541) (lf 17248936127) (lf 130855172161606) (lf 1089541)) (node (lf 237595) (lf 1008913530458210348) (lf 237595) (lf 237595)) (node (lf 9076653869361651826838) (lf 105563585773596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 747682759690207244) (lf 1777753) (lf 1777753))) (node (node (lf 900803498022609028) (lf 3326245) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 88859811120682653817520134) (lf 6641512492847125954576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 116558836432926) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 16509747227) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 7822284257551779889168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899528713) (lf 8265006130714777223212) (lf 4899528713) (lf 4899528713)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957885309074) (lf 810731500307120152) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187603) (lf 105563317338136) (lf 3557187603) (lf 3557187603)) (node (lf 1513262256455483408) (lf 105565330604086) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 892977) (lf 1153040261795479572) (lf 892977) (lf 892977)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 17181818990) (lf 11074117765)) (node (lf 846763051944411276) (lf 1008906383028650038) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 8265105201110486532124) (lf 516147) (lf 516147)) (node (lf 5973286937) (lf 891797947900542990) (lf 5973286937) (lf 5973286937))) (node (node (lf 42334217707533) (lf 3424565) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241161) (lf 85771570872336) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231119024) (lf 864786790262095912) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345474265) (lf 101166211096614) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 79724123619464) (lf 3391859) (lf 79724123619464) (lf 79724123619464)) (node (lf 97318524477583) (lf 7084252369413516525592) (lf 97318524477583) (lf 97318524477583)) (node (lf 110514274869385) (lf 7527082325669036064814) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546404981246148614) (lf 878301993364799516) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363716799950764670996) (lf 8265105198911463276568) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762974726248130400632900) (lf 8265042170506912530496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 91270471270436) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 8781442902787499622436) (lf 9597689991)) (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295240175770) (lf 94568603549726) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007709) (lf 738672810515529750) (lf 1007709) (lf 1007709))) (node (node (lf 112710479126669) (lf 3440961) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452171) (lf 819734300642836496) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 13422362664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 107764488822852) (lf 1876131) (lf 1876131))) (node (node (lf 1220629) (lf 878285499884830736) (lf 1220629) (lf 1220629)) (node (lf 26941189365801) (lf 918817891967893528) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772262603) (lf 8265042160611307880494) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 9002749775282748817420) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145159) (lf 918841536971112478) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759972) (lf 918820090991149084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 8265105225299742343240) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 127554489745446) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1335429) (lf 17248919773) (lf 15973417070) (lf 1335429)) (node (lf 119307280507017) (lf 117658683621416) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 8264925057125391384604) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 891797947497889800) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 79791760605869320014209028) (lf 3473693) (lf 1153040263003439142) (lf 79791760605869320014209028)) (node (lf 125906229436549) (lf 14362894422) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 8264961087021922041886) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 13154345028) (lf 6510321741) (lf 6510321741))) (node (node (lf 96216999387275) (lf 3391829) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915728511141) (lf 7379508356586416799760) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575462789314) (lf 98967589650476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 1099009161364930670) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657349) (lf 918823943845543952) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 7084360455804573614104) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464460) (lf 112162266251316) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 96766955749396) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 4630585349) (lf 140753998954686) (lf 129756868477016) (lf 4630585349)) (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 7527172387765978988572) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 891797947766325260) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 11476770955) (lf 3260711) (lf 11476770955) (lf 11476770955)) (node (lf 127005338427527) (lf 7526956208386795044880) (lf 127005338427527) (lf 127005338427527)) (node (lf 1441187619047702576) (lf 8265096195010743402526) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338079) (lf 2097275) (lf 6510338079) (lf 6510338079))) (node (node (lf 26939175854089) (lf 3473761) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060967) (lf 7896107262643771342864) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973286981) (lf 8265042159511796252716) (lf 5973286981) (lf 5973286981)) (node (lf 7986798663) (lf 7969732104954111623176) (lf 7986798663) (lf 7986798663))) (node (node (lf 47830433718291) (lf 10939990040) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170899) (lf 7822320290746845429784) (lf 12148170899) (lf 12148170899)) (node (lf 7718232147) (lf 8265042165009354391606) (lf 7718232147) (lf 7718232147)) (node (lf 7852679219) (lf 108861718052886) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 8117414155484147122316) (lf 918841539252813888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 864777994169024542) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 698140415546802196) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128457) (lf 6420178585559972954128) (lf 57727649128457) (lf 57727649128457)) (node (lf 614467) (lf 1008901980485435432) (lf 614467) (lf 614467)) (node (lf 140752589668568) (lf 1044926383417786406) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 96766755176584) (lf 3277175) (lf 96766755176584) (lf 96766755176584)) (node (lf 131403519221903) (lf 7895909108658213191704) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906181) (lf 7379517380278345973806) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274537) (lf 118756651761676) (lf 7047274537) (lf 7047274537))) (node (node (lf 87421443301511) (lf 13087506460) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 6641539521041959993372) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 8265060184905422045248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706483601589) (lf 108862657576996) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 972878685588357156) (lf 10134610055)) (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 7084333437505344225310) (lf 4362575901) (lf 4362575901)) (node (lf 778267) (lf 882790749182656534) (lf 778267) (lf 778267))) (node (node (lf 112711552835717) (lf 3547567) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 9664004112) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713432342661) (lf 13690830888) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 17181376667) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 711647910458277904) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 6641602569237720039448) (lf 35737416622121) (lf 35737416622121)) (node (lf 5167996997) (lf 116559910174766) (lf 5167996997) (lf 5167996997)) (node (lf 16040943787) (lf 90169483231246) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026202252887867526) (lf 954849988058832926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 1008892084880736284) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 7896161338824648720460) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 17181229094) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335431) (lf 140753864851644) (lf 108864805060676) (lf 1335431)) (node (lf 119309428007061) (lf 810742494416699427) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418983) (lf 8264952078723155656732) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 1098963530357309448) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 84122371432581) (lf 3408159) (lf 7305793455477668479024) (lf 84122371432581)) (node (lf 1026919682161262724) (lf 15033983072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228243487) (lf 7822284265248361283614) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 14496522328) (lf 6241755165) (lf 6241755165))) (node (node (lf 96217938911371) (lf 3408215) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812916909) (lf 8264952072126085890064) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575395639430) (lf 7527091331768779194412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 954842291477438480) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 8264952076524132401176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 630857) (lf 116560312827956) (lf 630857) (lf 630857)) (node (lf 7449976937) (lf 127553281785876) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 2483200005) (lf 2105537) (lf 17181638744) (lf 2483200005)) (node (lf 33537050976269) (lf 864790088998453300) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717040857240) (lf 7822338307344378200092) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973401625) (lf 698140415144149006) (lf 5973401625) (lf 5973401625))) (node (node (lf 13624500363) (lf 3457321) (lf 13624500363) (lf 13624500363)) (node (lf 1035923583015338118) (lf 5829873768000938803216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 175926223028272) (lf 819749693805658152) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 882795697320525860) (lf 15101321375) (lf 15101321375))) (node (node (lf 1140957193) (lf 3162467) (lf 1140957193) (lf 1140957193)) (node (lf 61026049777679) (lf 116557896908816) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 8265060173910305767468) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 7969876220142187741192) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 954846689523949592) (lf 47832447000599) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 7822338305145354944536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 8265060179407863906358) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 17181098006) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 7969741127546529169444) (lf 1543577607)) (node (lf 10551960982613777399830) (lf 13087801408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 954849988058611742) (lf 1548459) (lf 1548459)) (node (lf 119311307448473) (lf 792718756500865044) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 112709673787531) (lf 3522871) (lf 112709673787531) (lf 112709673787531)) (node (lf 1400875) (lf 7379409277394614468624) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 954863182198259752) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 101166882185264) (lf 843843) (lf 843843))) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 7084261376612771282968) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258756) (lf 7896026214343152943150) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108541542600) (lf 6125057699778824273932) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118207768879239) (lf 107212987236382) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702859493557) (lf 7526983236581629083676) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 130852890460196) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 8560172045895129923620) (lf 13355901063)) (node (lf 1351717) (lf 13690830915) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 7895990176750040891422) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 1071941933532561430) (lf 1810643) (lf 1810643))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 6420241635954756255760) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172896167502018) (lf 14362001448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1071964473856475204) (lf 1990851) (lf 1990851))) (node (node (lf 46731190509573) (lf 774698305241579536) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362477615) (lf 94568200896536) (lf 4362477615) (lf 4362477615)) (node (lf 5167947789) (lf 8265096203806836424750) (lf 5167947789) (lf 5167947789)) (node (lf 7315497005) (lf 108861181181966) (lf 7315497005) (lf 7315497005))) (node (node (lf 13745439023113) (lf 94568939094056) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633258007) (lf 7084324429206577840156) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 123159530176596) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913369) (lf 118759067680816) (lf 7986913369) (lf 7986913369)))))))
set_option maxRecDepth 524288 in
private def p35490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc74186846ea43344644835217802200742f483e50361485649788b8a4270c842c780fe8c2f185c30a8690a4230c7412591dea41f0cdc156520d89a61c442e384ee8c57206423746298c521a14315512f810244ba905c655241316e431347bb8f761c9438151a38e4a17948d1493f89b624fa0e6c4d50a1e07348ff890aa40f1cdc304850e90d324bc434442f842e01c4055442d885a118c21748b5916a21de4aa8876a40b186c28e5203802a00440f85201802207ca28bc4dd0a2d47fe4a48882a3fb157405643f780f6146a1f9c3f708ba0fca88bc081222d47ee0ed86c30c4d47e60cd86ab0be947de30c8516a3eb1c6c3af51f38cfa12b441b51f1808a029c00d80fe83f33e64102901083eb07e400e81f4a3df3c9480982d51fa547b613b804f053147ae24c86b722e147a68088f9904023ed28f3c1630355435601180e321a9479622d91e3907a20e2462c94d1189478617083448bbf177c34851df816a03ea8eec415082211ba8edc4a9084d47660b181f2a3af16b42d28df4819f033c621428b84e200ec17f828aa3ab02d407f50ef846e43bc34842c38e9a0b0a8e9c12705d602d419751d189021b6625384cc8daf1b6433e86d691b7257c46d51cf86520cc417580fc84ab08d412a51cd847608d407e51cb8b761f128e4c0b50249471e13d82eb005946ae03191aaa38b128c26451c386661e728e0c73b0a1b135428651b1806a46c28dfc4d500da143a8dec713051e1f444558951929225428ddc3b508dd46e602a81aca36f09e43a48702a36b04ac43051b38ab61d7a8d8c2710a5e0b1c030828b235f0244453c8a7235b259c4314911a32a24428d5c4d50a1a0244482c90512ca21828d4c12901053cbe79787fd1e61469e2d68af6a34b0ba43ce491992be24628d1c4db0ab2012c28251a18aae1d7a8cfc73d0ec1467600788a512ca21128cdc4970971466624b84ba92bb11dc25d485790ae25728cbc75b101913b626984eca32b25944825193a32646547f782c51fb5465616982cd1f9d464e7e8900105923f9a8c8c6830d1e164a8c7c271051546361b0879c95632af455881c91551462e39e875ea3130f5423751879d623a744008ea0a30b134c384853909d9460e43888a8a3031ec480447bd8f7a1a428bfc14102763d2a8bec7dd104145ee0b181ac820b1b142598838820304040098104a19b12ac8665171a2e21b2a8bcc6a709e6164a8bbc6c10fee20da8bac231093a06e412f51738fb21f4c3815171897a45be49c893b11e509ae11b826a90831af4420916d894e20e28b5c60f22d3248445051678d5a208a268c82110461eec0d9c71f0e0506be0d780150365133e13b80490e4e0f8c14f40af89a2116c26740ad815e0044056516580aa1402425c023003a1b0c0924849801e212c42451638eea15ca28fc07f0a3d222e4af888a8a3f1374310874b0a3d4586258883aa2bf1c2c145515d84f2105c160515b895a20d28acc5e90cc9455e13c8743057d455605d83590245454e38c8760a2a30ef423750938d4e165a847d08f1002424a8a7c3b50851453602a81b0a297058c0fb514989b609dc02b802ca28f16e434851458a9a44e28a1c7210b16141a43ec96710f9450672a8690a27f1ca402b8502920324bc480513d92ce229a89dc7bb0ff544e63a09134915f0594237485590aa22ba060c23b018144de1a6834708dd146626e8518a26b137428d512f89ba44ba893c6b71a892276893889ca2671c8c3c8513185861d243a6883aa25f1d3c28d512d8e9a0b02895c16303e144a62468252a24f25ac4985125834a064c0165123831e067c01642538d56094a890c6a70be5447e26e851ea23b13743a7851ea22b08d488a511b84f21d3c16149478b7217e2438c95510e121fe4a4887e91ab25544a3485d90ba235288cc96711f5445e3a782c0923b25ac48e4923912624ca460c9691181248642b892091bb248c49d88dca21708d488551158d5e120c12a5113920224bc45651118d5a166285cc6af2171443e467895f1129442e358910aa21b08dc11d8124a217124412a506d8eb60a04836510985d20d8a883c73f0ebd1da6809880320211d9e3b386e70ed144161408fd2929706a427e85fa90b321644a55103887242f2880c43121ff11a41b550fd81ea095287dc27b04fa11ba87cc2e9065943de247878f104943d603b8124a1e7125486850f191da224e4b48892a1df05ac13550ed879a43ae47688cd92d22332874c4df09c21a42873c3ad0799439631985b30ba5438e2d9860ea1c303dc148832ea1bf0ed486ec2e9090e11ba86dc16f0415436624481990981217e42f891d0c1d435e24383a70659435612a8251091206c26abc497092a355a869c34508ae101a868c3ad080d433e0d0822ca19b08dc0ec826aa1971cf4864c7190ebd24fe392850491632294095c965116104a6094801b025523d642e88f4908f211c49f86e49193253446448c792d6231a863c163005909b611b826ca18b16e42fa50c384620e5424c84bd04c2430647590bf92d6227285ec47f099142ee2438328a17308d407c848d04a9226624b8477045e0dc425e80cb11e6091c42dc85b1131094e11a819b04a542de37c86f1046e09ac0ed81d90ff5130611a8252897f130422284bea16b08bc34c8477048942ce11886b70932097a858c495097d42be3bc846d0d21) (ReplayFast.packedGroup 6 0x1474912804b002a253c10b81f303ee12ac95f826ca0ff4b340389225002a07dc0f984ab0096011483f92d384da19f434385931bc63f542bf8f4ea59b4894025804520fe4b2604f8b3524bf3ddc09a8f4ea0ff01c483f5075a0ea15fc7b0507f8a3241fc843853920f5489603880ab042a3f4a5dcc6390c9a2ee2908c72f0a192436486922ea40f1c5c3af51bd8afe461283fc52d0a4641fa1f4c3e90be1457e2bf84ea92bf257c8e051318e42140a87ec7b11fa141a67ed852d1fad25ae06d802c92d3470439d833512bd259e0b191d903ee12ac4b2c6bf04d922d608988b50559257e48788bb0559255e1a889558e920afa4a7c94f210a148c83e494f8a6e14ac83d494da0d21ec4843451d8e8214724a5c20124bd05ae874816a839b01ac0e6494984e246f24a2c27922611da63b4901892870114966494180de4b2249dc061244924e60a392108f77136c3dd492f89aa481a496c27122bd24ae353894a848b08bc122425b8462096a130c23104c123de35790fc851f09c4147428d84e20a32123c22f048d09261178248848308bc1204243845e090a274c4d309d113ae26984ea89e3134c278425f8462097a12ec23104b90ac613982b0855309cc154450f89aa143a156c27305590aae13982aa8a17135428548df91ee237a451c8f71145226e47b889a911f23dc44748e9927624e2446c93b1119214e474885290d723a44354851925e2142442c92f110922fe4a688be919f257c46747b992d21ee2471c96911c5213e4b4884e82c325a40b0476d92d61db2472c96b11c9235e4b588d6925325244ab491392aa244a437c96710dd21164b288448f73253c3dc476d928a1db2372c9430dc9249e4a086e48cf724b433d48e7925619ea472c9270cf5238e494867a88b3239422c487991ce1162427c8e308b1058643c8160801f213c007484d909a003a422c845001d2146428800e90a7214c0075269846a49a293bc06924ed485e10f9216a3fb08848fe522f80da48ba1fbc4dd07ed0a2e387828aa38301b48e051e58d7a47928b1c4df22c5459626d9164a287136c8a1515d80fa45728aac07922a905b611c816c85e709ec17942bf84f20afa15ec279057915ce26f8572849f08d41274251846a094212bc23504ad0a7e13b829e853709dc14d429d84ee0a7215dc2790575140626d85008a0f136c283451d89ba14721dfc27d077d170e27085c2853309dc14c4269846e09a2137c23704dd099e11b82668a07136c28144ff89b613fa212c07d08494a5e3a59296a45b01f4916442384f6108a92cc07924b145de2569176a237020488d513f89b644fa87bc6ad21ed3e26034806d1f114b46234846508514b3e0e8802ca59b052c0534331822a00b2195c32b08be0cc2965c54f22694b260a480a6a58f01d488f52c582924882961c74722694b0690c850ca4a71c8492952bf8d7e199a86fc4a921bd4af61e081b0a57701cc92248bb91d222ea95cc4c7088544b6206846e885f012c2ac842e884b09e4212912ca56f212448352b584f210643a682bc858309e416082bf081a44da86ac6af21a9491613c9244a3ef1d2c8fb52b38b9e24cc48bc969122d4ac61e08186a55f43c425b52a589aa4a920b5c7bd0d2205ac2e145eb810244722efc5eb0bbd13be26984ee855f09cc15744238ee6108a956c41708814aae3a29240a55304c404842c380fa09e421282c2a22f09e488b52a78066081404952a58c0a143a907c273241d445e20b9116a54702e434852a180f6447a922c74d24894a7e47d8092a53b056c10081cea51b086c946529b8e82148489a520580fe48122eec5dd0d214a663a0875ea52f137403f86210a394a5635385f48a371d0426e80750a354a4e12c81f290e72594439525d84324972948c02302594a3e10e928d808e02aa913c71b244d4a2e290875ea51314843b352278bce489a943c7430ebd23864b588e108b1220e441894910cd468638d91a0a50b0d2c23752838de21d82940c30d029d489613982cb244949fe13983f9082a10cc1588333073d49f626383a6a4931cfc924527ba4d649da93cc55d0ecd025e38b8096a4ef1ccc28652758df21e72939c4dd0e82155428d45fb84f2445a2fbc5f70cfe17ea938c719233d141626d8504a4df0cfc936c50d24d7044c43b8908a4d31aac12852678ec21ba43ce52658d161a1c3115249a4921fea931c74324c3156c8fa525f808217240ad84ef039e23e4440c9651101494e26d805124a5497630e841b03e9105620884150619496e3e0846ea40b1d0426e8551240949661a79156a4af1bd437b802ca42b0ccc093490da42a243292ac4dd0e2e01442a692538b1e140a928c6c11071108e1a4830f01760bca20fc41f084611ba4a9c96512a5493e3a0854d23e949362ab8766a49702d40a38126a4931bac3b052478e2e1d8204bc76f0f210256258846e800302540008096a48b1064160524389a600dc27752418ede1e728a5c2132295489e26d9226a47f1cfc3b0523d8e2e48c291dc893113d46b6178846e91f746b447d5239806e483291bc741246b13742a8851aa44f015491352338e3248c63a18760a45f09cc39d82aea45b1d0c8ae522b84f20b02914c4b30d8a20da913c5570a09489619a82aca4470d448ab5221844202b290fc4b3243b1b14135521b87f2110218ec01100421c942f28504861b)) (q (ReplayFast.packedGroup 6 0x447621c83a8a1fb49dc862c905011d421e422908590da035a841c52312d142062bf8ceca0fb01bc0a280b512a941ee01d82f9231d239e48c88e6a0ef1c9c14f5075876a12a421550738cfa189a837c6e7053941ae24390f8a0cb03c42ca506383424312830c1d502d9417603882150155416e02480731fad415e38e829c9fc3240c42a828c9fbf17242774fdd8e2a463c88984ee9faf1d0c38e8fd5a4560afc14f90df05393ec6394829e9f4f1d0c8fa4f9586320a727c8c071042a029a7c7c4d5256e259a7c6c04b01513e2e03a855501513dc603a92729edf21fc4554f6d8096156c0544f6b80de029a7b4c19909121abc2604f6786ae492a7b2c04309de0a342e292bc9ec71cc416782ac9ebf218c430913d02560a348c782ad055e11e41e182e10936213c46c84068b37018416792a68b2b1654340859a9cdf1cec036833712bd39ae02092fe92ab1cec036812b242a0ab2198c163066247622f1c35f12a917762f185dc92cf01ac952403d807a3dda4a7c4370991253618a89118ee613a245ec6cb11c624ca400c06924ee0ce493547af8c9a18e45e34601876a0fb22ffc74d057d085e1de91ca82b30bc4381403d807a253c10b8fd325763f8c0ac855d0e863f643ff85fe82b301a429092bb1fc61cdc2868907223201cc7ed81591fb215641108fd5237a3d3c4a190fc8bff454c7f0457b8bde141a2bbc339162113a605b82f2842f085c7eb415982b23f6a10bc03d00e644720accfd310024aec7f1403d82b200f47c587b10f5e1ea47c68f8f02123e420acc03d02b2415c3d890610f5e1ea4831810920c9056601e81591fa21ebc3d48fdf02123f720e6c73d248105664a7852102b207344b482cd1fb5073601e8fd082b3253c10b803d129e05640e685531299073683587b12111056601e862f20de3f6a084c717233d00f67bb8fcf129e05642ae8fd9039a253c29089672382241c88c81590ab604240a584e90c863f547a7803d22bd13a609791c1121e22ec48488770e76019c488857520ea13a42bf857d1ed61c5c8cf87611eda1bc419f879105620e7490d44e980ce3d8c05985810226420419f8717233e420a084c1cd129e14844b391c1120e44640ac855b0aaa15742bd8fd30aee3f547d892d502123e542ff8fe30e7e2f1c32487610e0a1c5c274857d1fb917fe3ff8fe11fca0f9495c41098e761354033827302b6080408445778af6253c2ad87530a4202142bb8fd48af701c4969894324bd07364a781590aba3f644a780a503fa14844b391c1120e1cec26a806704e605642ad85550aba1d4c0428fd3042a086c7ea85771f2a3ec496a815b021301044248109039915de1b6930112222bdc2bd857705ba22f45a086050c0217fc7358e6f11c9259e4a78159042f15547eb4159a606056410b89671f9e3f647ed894f0ab214848e0890722323f548de8f5f02963d3a7afc94f0a424704483911900d2243c45d85591faa46f439d84d51fa63d7c02380a7242e3a147a78fe10ffa3f8c7f284c724fd3d7e88c92d71f2a01048c285750afa4bf27a6c57d2309259e96c8fd8842f253c10b85531fad085e9818fd882b34c0c4a7852100e2085c4a1925f1eca01a47b3815920c24b047af4159929e1424271855f00d21354038894324be1484139873b2382241c484890f223221dc45d8f6902b21c2483d811100064614277857d0b8a3dac33289671e9a17347b888131edd3d9e7b3905f0ab2416a7b3c06909aa01c44a1852104e61cec8e089071212243c43b88bb1ed23d9c2ac8f6302b24c127b3cfa720ed3d967b2905d0aa6417a7b2d073042e01c413980671ece154c843907b1ec93d9e0338273211241ec7b35073a0fa154c839507da10a153c83e4217842e085483b530581660442981cfdb10023f8c7f288270f4a3f7a980c639168124468e089110b5d4bfe2e484eaa5fb3f748f8c32123e149fe220927f08854bee256846ea5f3437c2204fa586420e8a0acd11900ce09cc12c81f303ea47640ac83f9056204344248fa51ec601047a64fa5a37a00e47d24fa9898e0ea27d3c071042a250c7b380b3022209640f991d902b24be47d34f6980e2250c7b480b3022209640f991d902b23ea497cc03910a5103e20781f6a5ef0f942f8507b89a602cc8de803d20f623e2969c0a7002a07cc0fb84ab04da2d0455c86bf0c762d0a949c747223d41ee439884502220564949496980ce25a2839c55920f541c63268639157941be83787b120d541be40087a50f6241bc838882720e54b2625990698d8a09b24a7d06925a6253c9648fb0a5eb06540b651bd807a46f2964d2c917694bce38884eea59337a40df81bb1b6a4b246514c5996da33cc0dd8c58a5e30cd4156484d909a044a977c04b0e36140a976c07301554bae24184c0a5d30edc0b652e780e602a2972c6db09d9213643b884ca5c71a9c970c5f325bf1a2c2c952dd8d8a09a2960c03d237a1cbc96052db80e6255a969d2d325b308847e952d3a5a641a44a78de925ab4b547eb52d780ce09cc7ca8f4f1f62056c01c80b310914b567ec86051f6124fe2f7893ea5a701d428c52cd80ea1472964c4ab04cd41a63b392c900ea41a2964c51920d14afe2b880c0a44b3b0434851018952440283fc57f09d9253e83f8071244a00540fb81f30956253c022804b25a541fe4a79225008a4b224a7c07120fe) (q (ReplayFast.packedGroup 6 0x4a1a8bfc727281d1e8e3d18e8c960b05042bf8b048f471e8c75250cb80be07fc0464b7d816604cc06b475d9d32149c75044f189e202840a08b0489e3432c6988049046a30040178cc52826178c8bf8b7d02ee05e4278890310aa1d741478ec2a2ff027c8bf8b04a197012c0248047219608d460084610d0611ac34683f50bf234540c08d3aa867018c11d8237025a0d7c71782cb0e7649aa3d1c7a30f5a3a82a18c5210a8e4c84783542f8a5e1514782542d89da50ae47d80908f471e8c93884610d062092a14c4172405509e11c823703fa07fc75e8e6d082e07c2a12c6b71139396e02a8e5a8f471e8c7545423a8460ce419a8ed8a8471a3c34486830d1a391c19b9140a84308ec11b812ca83f3b4419a8e4ca83b08e411d941ca31b11b4233918ca4d708ec11b812d221a0ccc097926aa83b0a7413b86ed0059506e24c84baa83308e411d89ff140200b2a0bd4130ab65056a0a82c505a2383aa0aceb905963832a09d41305a60b3475c54139d860b1476b5411837609728bec6a9091645f27eac74f01023f52a07c3e30535503606a8246a8171c8438f85f0a813125420184bb11b7236c47754078eea1a42a02c27b04f20d82a01c6ab017a1a42a00c69926914ffe885804d0d754ff60f281eb00594fee1778366a7f31f543ed8702a7ef1f943e48808a7eb12ac36181ed04d54fce37986e70fc14fc625581d904cd4fbe36181db04d14fb636181db04d54fae25581e904cd4fa634c93df12461b2a9f3c725127e14149f2c0f504ad4f8e34586870c4d22761308309913a1b2a182c30908920c129f0c655279d4f7e23e80cb048d4f76221842aa7b7124441053d98b6618d42e953978d624e5a35dc6b10d754f4e23a837127a54f5e35890d886d31b0441b436586d211941b25269833649a29d5c48927554f561b793d385c20c1a9dbc7f7276d4f463f18836a79f066c2f953cd896220e29e5c475071612e29e4c6a521b14f1e077910a8dab1a8c35e883d0da91aee24884c08cb31aec32c86d090871a8c42153c58e9a0af29e1c485094e20fc26653c185021d6c83684c720f14efe2428822a77b11fc21c84caa77701e415d53b986ea0b841518342a76f078421553b5a70e20329d9c4a7107e132a9d8c83f10414ebe23c8281079d4eb6251839b09914eae0cc824ea7531c8c14e539d89464e72421c843104541b61c3906ca74f1f0494853a58e460a6a328c6a10ca14e8e22b83caa22b03bc88a53a1890a4e7e41f9342a73b0e6c881539b8c86174a9ccc2e106ea0c1a9cbc49110454e56248825291871f3c23a938b11da12e4228844f060e0f3446788c2a7172304466938aa727113c1e653918b6618cc307538f8e3e1f849c6c6f90f214e2e183845707994e263f18430a70f21744b15385836a183a9c1c2b323b54e064288926929f12844a7496191d225829b6c6a3091e1af441e84ad104620dc41c878526d94df6074937ca6ff0ba41cc84b106cd4df606e802ca6f71c8428253798fd643ca9bbc85d12354dd646d88a0a6e71c9428153718e920af29b7c07906cd4db63a284d08daf20f436b536b8b7a05b29b4c91b10ba0f3a9b3c89b12354d9647a8962a6c70e4425c53618e460a7a9afc4a7090220fc266935da2161ac41908822a6b7204c194534189020e5c9a053598b7218929abc0ed22154d563e78808a6a703b4127535183420fc29a7c07900594cee0a98157064e01bc99d534d81e20cb29a5c48526851b4e25786d2a69305dc12253478ce6173a9a2c1a709814d0e1cd9341894613322edc5db0d2125960df84068ca31aec32846d3823a2592328c6510da54cfe08e8366a67b1d0c15e533b809202aa99cc72705354cde2b98690a66b03b412a533391262222898c055226142f6250843321790a660298298a6631c7414d532f80fe1462996c4a1086e132a995c0610a661cec04989050a1d41ee38a907aa65308448ec532780920a72966c5552599431e03b90c6a64b1cec1565323a0f604f48d7529182ca0efa464c077252207ea43cc70b006a218c430913d025624b41468f6308f20b8439880611ec60abc1d6849b068a232443c53198b4a4c62990c07b25854c7e94f920ca5e7173497945e380f2178a8e1d1c3055949d637992748b1b01442c685029fbf00cc29f8fdea63b013c14e531b8e52015c14e531989da4c5e90c91c0a5ff1ca497f48dd91ba183a98ac2d10e260f1c04688a705194b4e02992d29ecb1c547b253138f7e0efa988c71d233d3f5639480571fa94c3e14f82bf21be48aa986c03323554c2e385907aa6131ca402b8506a2c702e48b153078eee0bca982c6f90dd21f82954c03100ba4aa2981c05307d641da980c3e3053d4bfe02b8504a5fb3dbc14652d98aea13b296bc87f10cd4b5638a84ed231e15d417a91d49faf015c7eb493f80aa24fa90ac71b2429483e39a920ea5a71c74960c3e1053d4af60409144a57715d495cc71509d941fe38a907ea56f1ccc018813f23551de62b78778a54b0ed42154f6f9ede061a93fc735055922de43f88b6a4ef1cd40308139067e49ae048925fa36a0ab290dc7410aa21d92160d21705821b9c14f829d07a20c2c89b846f08260aea90bc31707ba0a6290ac54d0a0546163a782bea2bf0c2c2374353862e0c2c1e8846f06a6130c1d351538e66018c018813f218a143287ec05d21f9) (ReplayFast.packedGroup 6 0x15fc2d787a31d1a1ea40848efe8b5f13ac0188e8d028603642ba9451000229ac3d1846d0472118411d9149064e025c3d4859f1d8a3c2416880631c1113ae06c85751d1a51440008a6b0f4611b411c8461047638142bf8e1522920c9c04b923481b31e8c7469451000229ac06c8109246903663d18e8d28a20004535871701b2148429787a923163c2206cce8d02861e8ca28800114d61c5c06c8e3709d60b2c9188e2e89d7018c11c823b09d638b48a494611c6a02444319119127613b2275c0630f461c5c746846d08c209fc01a83270122218c4309119232a4ae471a87a91c76025c73391c11c5d036661b8e8d01b20b44230846d04fe0c9c11c823b13fe33145008cc3289a464206ccc3700623a340a19451000229ac3d1868f08da08e423086890d061a3411d80d9064e489403184eb282a51644978279245a49144878e6d0c5a3b1c4358609011e28ac69e9427005a396c8c844eb80c600c40a18717256e02447628861012e46548c88e671de1036661b8e8d0f4651440008a6b0e2e1a3c11c8683047645242c980d9047608e48a48277046a13ac6628ced17de28342b0802d00a60a447318cd902ee06045b7865f19f113ae16592311da503663478683047608e48a48593186e00c474681430002018c27589071212243c437891310d62df406c808f047608e48a48277046e16bc34c8d391bc6329c54085610d6e00b431786cb052222744998d97088a224c9a444eb8d1e1a0c11d82392292164c61b8e8d028651440008a6b0f46018c11d8239229200c42758d91247a470428692e51da136469698063120621ac048808f059648f40fe8239046e39740ff82051ce23b5492e81f31db617f439b850e89d7018c11d8239229200c47778d9105963b3c7878863011e13ac47e887116fa392c2f187a91de913ae0fe823b04724524777823709da13ac36d85c50a1e51242fe8e6103e607fc73a4f0fa23213b436d850c9b2308ec11c91491dde09dc11a8091198a2fbc5068863005a4464029829109d639840c08cd8986f00c474687a328a2000453587170d1e08e4341823b05ea0be46c8886310c244648ca892f2292164c04b823b047245243d48eff186e3bd4979940f1e2d24be34786890d061a349128ebd00c63bc491692451cda24bc7634ef1a3823ae2733c4db0e7a08e411d8279005a13dc3af4d919d1a51440008a6b1b22018c030805f1da639e49168ef09b233a34018814301220e1c7464c379d8a3bd49698e6694d71a3c11c82350d0608ec11b8e391c363c1c01881430a5e13540318f0f1b220be476182772292164c2b18efd186e29ac53780c7005a014c732920510c6024404782cb03fa07fc76b94291de5481688c884902e613aa6c8ce391c363c1c0a18f0f00c614bc018868f047208d4341823b240a3b0c13b91490b26158c77e8c371a6229bc0168053052239946c881770302023c47d84eaa40b3c3c031852f006208ec11b82d1256e02449918f1310c61b6c4378b7d1ca649ac096835f1dad3c3e031852f006208e411d857f1dfa452476182d11c134c8c49dc6db23550006a288ea10f461c5c000874f0ec1000690280011c0a24ec3a084dd0d1e08e4341868d047648dc13b9149005a164c70a80531e1e15fc7048551286a386291bc7a3127648dc3b787170d1e11b42308683064e493ca1d523780023a3491ac7a91c3948160008e0f1c0a24ec3d187171d1a1a3c236823908ce1a0c346823b282a384c8a492d32436164c70a8e090be638642bf85c902120d8c70e83371ae500063d1893b0e2e3a3434782390d061a3411d814300020b2ca0a8e2f1d9e4524969921b0b263b442f98e5d1daa15fc2e4815716790006746814312761e8c0008e2f00c24814a18946101222184095920f021238ea902c0010a7650c471a400192764a6c0004f0fa40e1e8a000ce8d028624ec3d19431021200c426e82390476519c13b802d00a60004030809110c6218488c812b241e3bfc733857f1cd648dc7874001a8ce08ec11c84dd04ee00b402980310e823b4472e857f0002218c88c8e6b246a3b52000c0012196081473892051da9519e01894671da23ae483d911320fd519e01880610122218c430913d0256483c762907b1dfd513e7688eb90afe0be46985431a28a24ee28494511d1a11b411c8461047638e470d8ed7006204f416580610f523c4c49d8efd22920c9c76182f915d20544a1893230db649aa49dc061059604f4018857f0a7602444318861223204ac27686db12760ab4a278e52a8cb1a242339245107550a6a148e7ca8c71cfc41d542186c65082a30c031006e38d2a2fd45f06fe0dd4581545f95fe0e2c587545d8e2e4a0e9418790a8b71ccc8d5545985a23af28c1d18301ad515e01a80311c59515638b918a811b218c0465453825a0532a28c7b11d19513e1999420a6170b4c985544d89ee00b2a25c05523cd143e031850ea89308e411a80530359511e3b791b693830b2475d49bd8c5e08e4341868d04763b8497b8e5f0be6172410089c1137a00b297bc239046a1a0c34681ad25ee06aaa22c6f10f21510e1488326a883018c030805f1dc63b3488b8e72a87f0b5476f92c11d7550f692387a2a877164c3c85257847208ec92b5439867e3b32a1bc46d08ce08ec11b873d0e860d8c09654358be6172467c48839106073a943c71b0aae)))) (q (q (ReplayFast.packedGroup 6 0x3bd23aec23904761d72515c6890d1a156c2ac8a2b0a9e189413c8eda9e1b08e411d86fb0dfa00b2676cf0d015a14844de894100e638b423684671dea04241b583a3064201d40398ced1c5204d47204f0d80e638b404d87671deb39747424edb807a397674482c91d4126f67168edb137a01bc039807513823bd493c81b50d121a3431292f71cba0b1401e4ef582121c5c03a807300de48fc77549bd9db638b40da86890d1a02ac0538001028a3bd44e085550aba189497b8e5d007a0b144de8ee49deb495c0da846d04721a24233868d047609e492282bf005a0d9c26e862d007a3a3416981091d413b6e7168edb015628ac13c8ef49db71c840da846d0d12119c346806f00e601d41b08ef513820424883862d007a3bac16294231da63bec76d4eeb8d1206d4346862d08ce11b41b08e491dc63b347748eeb067e3bee3048d789383504c4e04ef58ab6505c4e0cee713823b32716c7231d8e0a74192800100e638b47778a569de31d143ce4eef8ab61d9a716c325000201bc233846d00e60d842988e2d1de20424777942301362c42778c00100e6295a716c68f0d06164c00080750a6238c47708e2d1dc53bbe2368461267602b2763c31b2751397634686830be61a240da86251daa3b4c7688e5d0c0a17241008bca9d8323ec9534ebf8e4e4c02733c8f90666399a73ac713078e4bf2733c12b05593986294850c9cb7013407d4e4b847208ec13c8081005938f638a80431c7746bc8c74e2386ae04a21a7c34f1c4538d616380909c5f0f1c2e68d989c5b15fc2918b3b0136378a45ac33f0e6a22d2713d2572269388e11d82371c1301e40964e0788ee1a648f54e059dd20b2c76c4d91a18212ea698c1570251343677385351dc533b67208e291d323aa474480b30e6601a49374cc781024612661c8c511e130de76282d51e252dbe5678b0701aa2cea582cb05026a04e47024b059c0e04fc7114a6f88ce1a2441c4a6b82f235da52bce8d1d420b347444a0d941a3b3416b8ed6941b0b2c1678ee6940314bc95b492f904e13423d1c747248114f61018605265514c60008e8d1c5204cc09e8e4100de382a275c0430e2a13ac83d44f18a6213c4293853d1e0914c677c8efd0a623bea278c4f11e0d1d7637686ef005916be3ae8e9489e3149478644eba22613b2000ce8d0f621e8c275868f0d06000413c8a2b0b2616bc0848e8d125e0504236823908c208ec77e857f140213740168049008e0c9c7618e6505f21c542784a0194563bf411c823b1e0e148c5408de316760284016492f8b5e1e8ca2881091c7116be746800109d609e451587a3047208ec2d7872300920a7c92b802d245642f44978e950afe38a2497c68f0d06164c506839114ad16be746800109d616bc4978279145611b423083270d1e1a0c2c98d39198e28042bf8e2d05a638e2500cefd05a63afa497c2f5125e24ee024941c925f24bc71c87a51c7524be17c87a91d891cde3a192068b5f13ac3a1943c89d713ac48984eb0e6e118423685af064e0004746892f282624ec5378a0114d529be2a7932092773a3400085af08c211b4193892f0d1e1a0c2c98e291d2a3a8429c893a94031a3c34486830d1a38dc17c9224925f24bc275c46108da16bc19380011d1a1e8c2338361140213aca1181cd2826273417c8a1d261622b44808a6b237a507a535c04b2831287672983351dad273675c83351c8913ae7468a0108ce11b41b0873708c216bc1938001046a13ac37b8a1d139a0be406a8ec1146a4b2c8c844eb9d1a2804233846d06c21cdc23085af064e000451584eb0a4229aca098cbb05f23afc29c8ec294d71a3c34486830d1a334c89c8a6a945708e411d84db009600b2275ce8d14020504233846d06c21cdc23085af064e00043478239046a1a24341868d0476164c275802d1456504c537855514d729ac7694a6fa8261a3c34486830d1a44e4a278a6b858a4892515ca2b19a12806233846d06c216bc5358e8c8e6f16bc746846d08ce28041b0873714d738bc7118e2d058a28ce19a8cd28e6f119c2368a0106c21a3c39b84610b5e0c9c0008e8d0d0629bc519859314d615fc5b78c3705f234c40508b04986f050475c8f891c8a1cec059833524d92dbe11c823b14fa00b2519c46708da0d8453782390476012c92b802d0dfa28cc3ce9422946728cca0b8a0294df08e411d852314d6012c92b802d0dfa1e74a118a3694d73afc7268ed105f20cd46864a0188c211b42d7832700023a3434786831c52244c4978a010b2624ec29685231df924eea098141046a24ec51590811d2928ae0508ac115ea0354574493ba82624ea500d413009624ee74282f9283124be3d1846108da16bc19380010e2e50dc04b91b32321244e236846728411cde230846d0b5e0c9c3d1868f0d06136c37686fb287516be11d823922921a3c341859304ee0004024802d09d63a34714823b047209dc024802d22923a54341868d0afe148c5378a0d1d120b347508e910aba4b4c2f98e9d1cb2172454244eb89ba3a6206cc2cb0e7646aa000c4eb000208e411d945722925182000c4eb0002036471b852f1d1a050c3d1945114d6118434185af0e561ccc39d87371c7638bc71e876f286609e44138151133613422d7c0632356143416582d1121e38bc7168e3310d64b4c916808f1c4a07fc71340d99d1a51440008a6b01b2) (ReplayFast.packedGroup 6 0x392c11d8239005a09dc2bb8235006e0244431911924d61b6c276857502060bd471e8e848aef15dc768486589ba00bc725886500c20174723486588ce13740178e4b08da0d84746823b047238b401682771e1a0d3c5b78ea524aa1d04169879d10c915de11a823b1d7215dc4978e3c9c5b0d3c5b78ea524aa13740178e4b1d1a0b4c236846700b601ec1b08e2d12762192716c741248121960a187a9046a08ec7628eff006a38f404882f510c6040c88c92ba8aef3ae4768803528564ae21a7c34f05a63a3439980010a62016c00f80211d4a2dbc38b80851c6e00c40488861025615dc03c8ed3241e3c243b7873d10c915de298846d08ce393c0a881091e120d9c2bb473396de1ccc01880331c5a515c71292d31c6538b639980351c5a3a12432c8650e0538b649d8ea48e6738b47468b6f05a6244c3998143235538b6752810916dd21963b788648e671ccc39d8ed89c3f0b4c7528235047603f407d857505ea0c9475d87151c3713b4889918e925f15d44974e138e2e4a2a017ce8d16de00bc489c7431a6100be7098e05002e00647528b6f0e2e0b4c70d8011000201447688ed30a5200bc76c89130e66391c09b91aa9c331a2423391e29c27381400b80191d4a2dbc38b82d31c26386470dc76f0e7a386c381495f8e76257a70dc76f002e0064432c4610d06219270cc2a1005e00444898e191c9e39bc72a4e1980c204dc04888610256465490791c11e11384e008800100a2383629d852f1df138165b787411a63491c7524d0d9a1a2abc0bc8ac69a1b06040bd8aa6986f09dc027802c96df51447504b05a2324b640814a0d80c23a22497c2f502052196497868908ce11ac34687c5102620da370c70909d914363fb862c869f000403d8531010a0b4c0a88af685a73a941a782d31cda2834432893b000202041698e6d10ca24ec0008b6f141a01e403e846d0d12119c346850d05ae3c1c73e8e530dc22c141b38f130c5a3c5419c8efa8a1b0b4c7368a0d10ca24ec000807d0a1921964328ee705aa3aea432c2d705a23b0a370c76f05a611ac3468a0d0e922dbc8ae850d05ae0b447838e531cfa3b0c26a8063026e1c8c49d80011c7200840088031016646dc14f829d07c20f8c17a8e650f8a07fc0ad92b50666044c43a887710de2124484886516fa1b84730808f0aea3bf4290913e8a1b0b4c5b78d0d1ce63b8c773944105aa1cbc75d850d0e4624ec48780010a6238c443580110062023ca1f81ff1cbd2dbe77982d71dbd0b4e61b82d316de24ec705800100fa01dc0848e051a6239241658e469a63000403b846700fa11b41b085311a62508ca1c4d31829a2c4261bcb6f12760004169846d08ce08dc92387410e861cf404183631a6124ee027893a96df0b4c91e8a56960b11b423392b526de491252bd4151d9a3aec1638e10869f3a941a78717247e1a242338e80869f3a941a782d314ae2c14391831b281e2dbc61b8e1b1c32200c70f4c379d420b3c7444b6f9d4a2c1452b8ec700223a0a582c2d3186d295e1698a571c5e384a52bc7231d8e0c6c029829b08c211ac1f888131ded0d3e169868f0d06295c71687231d8e0c6c02780570b264a0c5b7834f16092dbe7068e12960b38b47638057009e0c6c52b82d3160a1a3c3418593046a38cc0a78b6e9c5b295c1698e1305a6295c716923d1c5d38b67348e1294af0b4c344846714ae39dc7168e569d03042441d4e7788c21a0c391831b281e3ea44104a578d12119c52b8e2d8e2e0424710d23f1075295e71083211c5a004476382d31d02295a710ce2d00223b1c1698e21186f295c73b8ec91db630da764ce1b0f4a3872710cecf1c5a004476382d30d1e11b423386830e2e04243b387610aae1d0c2c9814706d60e842638e211d920b1c76e4ecf9c5a004476382d3046a08ec0818e8128ba295a740c079029d38b611c823b1c5a3b3c763831b22923a0494187910ede3aa476dc7a51d413b3e71682d3047608dc76787670ec2155c37892571d021e441cc8321025a053a767c2d314ae3a0e4ab94649c5b0b4c38b87231cad295e7168a571c353a06347868301d6164a73fc7f7086139ee026814e9caf395c7054e778e920d449204e6d85a6382a734cecf058e3af272bce8505aa3a82717cef305aa3af2716ce2d1dae0b1c7614e2d859e0b5475c4e0d9de60b3c7674a579c1e0b2470649bd8422029a49dc723064a0a72169ce9105a6088449d89bd248a48f48c34a2ba21a27060a28149000126f649d82d3137a1d9c0519257248d24ee169809d00e624ec4deca571cba33b4742493b8e2e042488384670d1220ea3aec68908da119c1b5868d0c4a39ec71f8e711cf239fc7418603067e35e2169c46d08ce1a0c346875d14560b4c037807300e20d847388e731c7e0b3416283351cfa39b496984cf1dde395c74085f91cee17346bb42d394561d7411c823700020114055925712760b4c73481f303e2106c4de42d3938245747368e7305a639f249dc325127528ae676875d047208dc734807103e607c420d84171d0a28ac72e4ced80923b1a515c767137b1a2434685550aba188a3aec75d008a011c024804b0d1e1a0c2c9846108d61a347148e851d2a39642bf8eb510260fd42fc8e2f1d55250638b92988ebb06d434786831c5a26f44a08ced0156250c05392571e1a28ac2c9875d0f220e643b09257057e)) (q (ReplayFast.packedGroup 6 0x430425b4f15890e0f448af4f1380a2141a787c02303ed3c361c7837d19ad22c6458828c9e1304fc7994f0780de4b72782c39319d53bfe2b492c70abd3bf603982ba9df713cc2c84ef981760bca77bc29106553bd6279865f0bed3bce1948eeb87a211ba774c6c5096620ea773c1a704ad3b963cd87029dc71fc43814ee18b7617c276fc2ed0ef13b7647a84ba9db7197c9e74ed98d72098276bc10b0372096a76ac7990ef13b4e255846e9da3013c7ca4e31891238c2767c1c90d72097a766c68b0b213b263c983429d8b11a41974ec387ae0cba75dc32b065e0ba41d34eb989121302741c2d126453a062d593189cfb00fc98a4e1b9c2e386a45ac067116939e611a94029cef1a549cd4e7380d249ea738c01321a930de3928c369cdb12944e044678e26119a730c0631cc139a625693b69ccb16e49f04e638d72504272fc0332195395e247935c9cab11ec9a4459b8a92166a729c52f22a5394601d907e9c9f010c7ee440f82d2103a726c05124252ee63258bb88f73019c978476d90221db2119c80f0f71058611981609c9711f47094e4980864ae2723c06d2649391624293b29c7f14fc91c4e3980824bca71bc071265138ce24693349c631aac9a24e2f89ba47da49cc04d127123de11a88f69c5b120c129478d87b61e322bdc7250af5389e26e8e4a908712144214e258d624f6a70fc55b25dd387611a8491104a1e243c186910b7e1c0a70dc6c5020a48a486687450ff5385e25293ec9c2b4e8c1804e138d3e5032708c69f255e5032707c69f097643c4a064e0d8d3211ec32686cb12465002702c25527fe03fa669c1a504ad316623a8389096d30de27f86af27cd2cde34e93de90cb1a7c4324a338d6e18e40e4860f216619b41844a2b81de49a250ec1b92165284e35a86990d9528368b5825e9407122412949cd8d7206ec12f49c1873a13324c2c1d90956109a4bdc36306ce02d49a7492f8d5e095245cc78f22cd219606682468b1716142c5869088171c7ca2344098816113c204478d82ca4c4a3aec0611ec51b6e88c913d1ec915ee02a857a8a37156c28d453180861c54277452580e2058c10881f689e308e411d8c3688cf0f1c146434f80ee04b2017c02f1c1613c41a7806f13810d3e233846d1d4a0d3c29886db00e60d8416985251dca39445198ed48a4b3a941a784f10a621b6c0398075025e0d3c2908ea50a4a494c02d852105a63a9429585431c9e38dc7698f070166515445a8f088db71484709800124ae494c89a85259d2a3a742928e988a6313c41a782d30a62384c11c823b1426119c13c940514063a2472083351d1914c6236868908ce1a3411b8075013601cc038809906c218946688c590db513c670982d31d4a08e411a823b09e214842988001239a03ec70885750b1e0bd4702878d04f200b4515875d12f51e362988001046e472429880011c263a9470884f10a4247342c78e05047608d407d82f50aea0b4c236823908ce0d843ae878d139a260c4c2802c8f1b0b4c27885211d4a384c29880011c2247342ba858f047608d407d82f51c0a334c70685550f623bf23aec8b91c1a2192298c4f10a42384c1a782d31d4a1a24346807500e6027403780710c4a1d7429891cd1c22163c669803c8ebb119c2368361046e2bac5558ad315f606ec36dc78d1ce513c61a786890d1a13c4000853100ea01c431286db125e3b9c7718e731dca1d743028b36925f0b4c1a784f1000214c4233807308da01bc1b08aeb0db601d450e875d15e51e3673883351c7d1d7629685431e091b6e278800105a63a94a2a875d08ce01cc236806f06c21b6c766475d800201bc233807308da0d84a118a0c89e3384c1a78ea5046a1a24346823b01f6384492982f50f1a495c02d807500e601bc0388625007a334c278873d0e7e24bc775875c99a708ec11a80fb05ea47342ba8ea51c220b4c7028e0d1c1d1e367528e1324a61e3466980a89c1b1c547064cd39c264734752823b046a03ec3c382f51c220d3c02d807500e601bc278918d125e38123c6cea51c26473411d823501f61e343af49138e2a010c489434f99a60d3c03a85531c26389a1a7c34f1c2a0b4c3d88ee30a5a33ba1a7c34f1d4138561a782d3047208ec2908cd31c2651447738f071c2a385c76b82791427284c0164e179c2a25a45158e529c2b01cc0378ed712d2394a709c011008a0002708c23504760c9407d4e0f9df23b444b48e4c92bf01b44af4e0d8086386a702cebb1dc2010c70f4cd3805e382a489d2f3078e3f821a7c02f0ece15742ab8e1105a6244c669834e9a631cec036812b2385334e39e8d30941b14c4575492f85a628347528235047603ec192892e941b1a3c34486830d1a3b6477f8f0921064502497d42308da119c1b18b1110ca22e439988a50256483c09d8e46917304ec726486582763912399c0430e2a463a36dcee900de392419f8cd2869f385c70e8e151c1e148c737402f9d4a00bc5b7834f0aef1d0c709434f9d4a2dbc017852128aa00bc702942f0db63a341a783371d4a00bc702834f08da119c1b185211d1a2dbc04282d31c1a494c91380010a62016c588815100ee1ccc45c88690aee00c40198e248e67483c36dc52f1da515de2978e63219639e21a7c52f1e1100be01787331d3100be1a7802f16de0b4c75284dd1c9649547168865221a04bc5068e9509ba) (q (ReplayFast.packedGroup 6 0x3fe29c2c4b11de54d060ee9382a1a711a41ec83289e1b48a408286c50e8a22aa779c4c31ff23b5e7868ceb06f235b2261c4c30db320fc9a044c5890e3bcc194868307c62092261c83f098a335c722843319c2126c21c8b73090e45f445c8d0519fa1a6c36c836d0986395c5fb8179019a090c44890bf118e235c76b90d318c51b6624386d8898b391421984c50986131c9e78e45098a130c9c244c5907e13149e943d1890e0f44a0b53d982f24f62262ce45098a0e4c8055427803a06b2a11c4870fb61e2c40f54219eb23a84186541f85463fdaa0ec4872822510c0535419876a109a783c0711e0d505e189846e9c170224705541584d601dc13654139fce3dec19f9004a82301140534e21a33e38829f0c2a321194e162638eb5098e3fdc78a8fe505920b1c8238f330ece156c2aa9027270a40ca834d06924524f84362807704d54f86082874527c1503e0448f24a81b1d848cf873f106950162e18690a8070f5c23753e791ae22429f0d24123a54f6e09783a6a7ab01c40fb53d3890e13329e7d371278a20d29dbc36706c21d249d9c07324554e8e02383f2a70b1c540218e80a36712c48d9535d811234029a7c3ab07e9438e25790dc8c6b18d48714ee78d563b9a9a4d3c522360aec03e8628a61705bc985533d8682115c201533b876e058c1f650d38d8a0414914826b04da1e4c3f181b5020e434a99ac7f710753e260978f88a63311dc23a8c08a617030c12052f18d3a0912762c4871d8a0fb2935c79b22c146ce3cd8799236505769eb815ca35f330c9e950d5a35e19d41304e2985a638a4747cbf7019a33f20aec15d086a435493584351d1d4b661d48ff8930b12a411b81d9130a11bc1ac92dca4d73a4486f50d582ba10d49ae4d758fc64e12552c4ad086a0ed40ec898508561d3493548aba1d213420aec15d154a312409788ab07520e5425f88ed112611dc4328d75020234fc0658f509aeb12fc476889308ee35d46a28b370b5637fc7b78dea915731242588395097e23b444988eb217e07f423b886521aa45046fa82e905ea122c1e090f70f1e1f741f183e507aa0cbc86e80c31d4a3a1472c82470e1e00fc335869d051e371c65b88ab04be21fc0e08186a1ab08dc86e83d521ee475a552caa51d1f0e547478ff89eef1d347744e8f825e0ea26bac16f03420914120869d01963522552c15d072a31247fc84b125e6121c74890dd21f62a943ee81a10d524bc41f98ec710492a9623b84bf11da224c43288ef10ae2a946fa4d6f90260cba552c4b105d2121c87b878f0f8e0f641ed8ed5065e030c07280f7048e1a746828aa50eb64fe4016880d0f360adc317933506d505760ae812f074a0e546b78c2b182e3a3c5fb4d6f872a35849a788ed112611dc7bb8d751a26032c59b82411afe05bc7b785ab1add3dde1ca8d61269e23b444990d5025e0e947bb50d58d5a1aa49a44f7788ee35849a788ed1182224c24590d51d1e34940658b3727aa3ddc6e350d58916332c06582e1166e0c1c6828f778ef64cea7b7c7dd1de9251625986c512890576097935d074e121c1ca8d61097e23ac47888c7117e05746158c1717ee0a8c3ad82d904fe3dbc98c90d527763dda7b7cf6f0b4a310a7b7c78f06520b7c985834082bb12fc476889311d635840fe847710ca057467e8d7525b23a3e3ad90d5267a40020aece8f045e121c17a83c121ee1e3c1f183e506520cac8018fd11f2e0b7c061870f007e2384123828f02ba1a747b7539b85ce1e541a2536f8216430a9aec395025e0e9c7fc4f779eee4cf47bc534f896e316423b8c08a69311dc83f8865166e34fa9a2d30920194cee3ee8824a66b01bc03b8224a6530864135418985de11ba0c2c1df0a2618a2002c189000a0612992c27d23ed4b3e176846ea35f08c485f88c7235e23820ebc1d7259d4c8e03780a8a32303e48c8531997ce042c60b531591da12f2985c4b3020e41a2980c1d126d54bf6860825ea3f319542dc91f8a5ef127c13052f384720edc86e5239824248e2978c291033a0fca977c10b093e3b62935c98503b249ac15f52e5918a225a96ccc2b10ca36fa6bacc1710ca35d2963cc1705462fda95dc26d016a3d8a95cc07d057d4ade36290cca53709b405d8f62a53306440d1802c9df71a9c77d528b893236444e65283a182098293dc49709323202937c48708d20f5c193526d8ae23d8a935c07925b925164a2807920d149760df820aa4af11bc176879ca4ab2f3c0e48b64a48b11a422f83eea473047c0165237831a00b291ac26b21de07da912cbab1b9206ec64b521387721f12903c3ef07e2014c14e5205911a23ca8fbc3b70059478e25887990f363a4454f91b2a3870e547fc51b3890e437487d83b90e053b3635384f31d9a17c28d7c34107f6096a8c8c6af04ad463649d83f4a30f1f1c1fa4ee38fea3b8a8c2c191005945ae1c783891995457e1b1911306cd45762b7857105e5454e25887f50fe2056687d815908dd450624c8495192d44e602790569ac3125c6b0511380f248aa886d0f1097d435615183791fcd432e16f832e9eef3ddc7c182d505923c6c77e8f789ac312546b05083827e3d42840c3b908dd41fe62688651bf141ee37586e70ff53f7676283f49f1304a47c48f869f2b11bc87d82ed0e053bce2438ef29f1335ec0858cb29ecb36448ba4f6384d609b403b81269e2f) (ReplayFast.packedGroup 6 0x1341f654758916235426554718c2e3ffa0aed451025e0574a3883a91ea151ce5c28c0910ca3522a38cd2f019630d2a2cc1391e45478e8f1945905565144097844125b151661558e45166e51c4a199471221651640658c48a8e33914a38883f11a951c615591e31c8a04bca088b3726ba3c8c2638f32a3c7478c72dc4391c8906260c48e5aa8df11d41814ee58f323b927e3c1b91f8d51b600881aca40f122c9038824a8d745eca1a531d891600649fc83f100a60fba72dce5b26394a16251867d0d064a148b64027804e006407d546989161f743548824a00b40148e4546789fa06a489054658b5637aaa30c48928c1518ea1a804907d951860cc931d27552eee5dd864f0c9237b25ddcbcd0c8e2eeaa2cc2ab1a891bce3798760a6bb4d745e454578e2e5032a2ac71d0e320fcaa28d16b289234ba37cc1bf037232e2378c6f90de21feaa27c6530b725136279912091bf237c4b15449870a33aaa20c74d0ff550de13d827906c550d61f693d3053950c62dc8653202f1a9c752c4f30be13a3e0f481e3005938a6488807d06c12cde1c9838d199524461b383610e9248aa1cfc2ab025e405c7149441076a10cc1cf8e8d09162cdc35886bb22160f94412891125f52cde24582ab202e38a4097944108660e7c7468435076a12b42378e8f1ea250dc3568b37104a1e0c77c82f31ef6004c00d8131014e3c8a59bc2ab202e38a4097944108660e7c24583b51d1a12b42378e8f1ea250dc8ae84350f8e0f8c3ee872b1fa22cdc98c8497096e23b448b900b1026400c88882ff09c62e146048ea51a913a3e15590171c5204bca208433073e122c1da8e8d095a11bc21a81012822244405b86ad1e46209417980fb28623a3ca1a83e30fba1f6c39586f1002222643b082bf0d3a464c6825441a02e51048f18440a883122c155812f287f20fc253943d874613328a3c6a7228d3c7e7968f2105923c7aa1dc011024d50e608094371ea13a3e7478b94a86f033c60480cd1a7d235646a8e24a60f02ec983543596b202245fb54339ea2131c7ae5411a822011400d80faa8632e140448ccaa85f192470151afa35e5082999c6b1046a4e5c786876f02092f0e35691670f063c32067c0cb019d2cde60b8d13172a335c6bf808902f22cdc9998bc292cb1fac4b254278b821a42a10c47509793b261508ec8a83b2284a0bc88b041546169fa866491ef38c424482350d5e3da447b8e71230a3ae20b0c3b102c14c769e9931d07d94f6e8ae8596a7a70fb439383f09da70ed47695381841605bc35d520787de1c8c90352f9a2ba11ba8e7d2e5060d0a9615382a52701473603b81f0a3870224107507f8d8609ba80bce45055604bc1d291c31bb9401600891de9d4b1a747524f058afa3922752c1790c92175a747c08919ad397636181ed04dd39667928fe9059e404a714ce2906e60de46654e2999ae0e146894e0b836a082a5e1cb951afe19241074bb39cae402a506c6c521d1254e39e946291ab0f9435d4781872a12fa36ed0f1097517363cf901689871fac2d983d38d722832155c4c3025e2f0c1e985cd05561dec3c78321074e38a486f941d0881173624386bb07ca50a2155c3d306da2f0c261848705ea0f044a9833305d23a3c22083f921be1a0c752882507ca1f743ed83e31cb20cbc742870f007e0a3c45288a9025623545d984bf11da224c2e685750f021b743b58ea906a2467c7448e5d0555173609791cd0b9a01145fb8e0b16b12ece5d9943118693a3e1e989531786130c0ae8e8f21ee505a747cceb0eb60ba424387db07c60f5419780c309624374a1086891c41254e9ed83d290cb1a749e945cd88ee219434e907e87a70f4ca178bc3098617343bd802f25f124061ca8f048b9b0f4c174942f1786130c26284a908810f4ea178bc30986121c76b8e8d0b9a240435d910b07a60c5423784ad088124062e6878f0f16130c76b8e8d285e2f0c24382f5078204bc480900708820ed4256846f07a20c547e883f51ea21c4c01d828f114a254c8e790051d1d473e1fc8cc7256a105c9188ffd20123ecc800872f0c121ed43f650059fa23f9c8c982c7247e3c8c21880471f2124062e684c31dae204c805472b976650cc61a45cd9786121c2e686b10d760f9441245cd89863b5ca178487284e1cac87b8825200e1a4c35484bf11da23bc449888b10ca2fdc6268b590c9202247ff8f23041e19a42ac85cd1ff51cae2618ed7178650bc801848705ea0f0409783e50fb60f8c7cb83291fa20cac01f827b05da1c3c14788a5115222b48ca88d512021cac8e785750f021dac802919f0f564002395c7dd0032011402893f91e463fec3958fdf1ffe19a433285210bfa14442878ffca84f50bc5e184c3090e04bc6758bb3186a0224791943321ee20946eb86a9019a37847a8817928220114a138f96a8670f943ee8f97286305e46f0542f8986478e0ae8ddc9de73e44a0880730861172e40385cb10152f0e7798e9105ea0f048eb857521ee1e3c3ed9015096243741ec83db1fa63e64387803f051e22a446a87810ed6478c80b486588ee41fc122886502f22f0aa14c6b122160c84412541d82ba505e2d28dd69de73bcc9edc4c327b5503e34e847727a705e41225385856e0daa779c12f1de64e149e994170986470c675940f1765505e174941d00de01cc1b053d3898605742618ceb0726))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c7d14f4f8d5245cc4104ebd8c92082c443888911ae224c203844710c9132e3e784ca9d0b18fc0dd941d1399100e85f88d711c2096c19d8402872f4ad49b8883280570e5c732802a83bb0774159842c872f51440ae839693b747b414c824e872f00ac24184a7099a3a1425383971d7a515c9d28da31a8a340414089da9d7b4e5c0154e85894e00ac24184cd025e00ac1d18e65a172475a5e1c19b04ad28be12987e08df31be49124a2d8d563992453c093114e463a480c42108dd1c7e38f91cc8df31be492a47bf896608d424890fb2665065e0798197049d108621094b083671254803402b836600ac480900a882b3d4479181311ef51046009943a873f0854135402b83664744015412580260044092431f873e4f52158c049014d06ce09781b3203a34041d3815d08760fe4258802b05d20ccc1b68eb5063e20d482a87930f360d441ab8ff71f0e1ce46ee8067056212fc45988f1223221642088fe5063204d47ae4411858e0b2479990470f6649842d58f05204d0c7e20c87f5082210547fb846f063e0c5c7f282c705923ccc82392610b2a475a0d9c02b03660c2c1cb8481145a1efc253815d1d6a11bc3e083bf002a0a7c37386e90ff63bc49284a2d805606cc185901d072e12042538eb508de10443dfd2291f111c7e011801d024506ce01581b3072e3e220d9c3970902129c0979068819f05e46d3402b8056514201ec237178500ae2538485099a35140978d0107461c7c0ae84852672129ca3e82811d0a43ec01e8835106e0d2c3cd87990cfa11bc9df882100561efc0d9403d890a0574680933928fa0a0401e8f4f019e459c3c4923f13b71d6c7ed403d890a129c722815d26723a1487d812f0e3e51ec0138101200a1ab48b387830f122084268923f087e4fcc3f9874b28ca197c01e85668e3f129c24284cd1a02057409783a3145a1c7c4ed8a2e8e3f129c2428ebd22b620dc8f9834b0f361e6434493bf104243ec237871f0f7e45cc3f04ebd890a104494293bf10421dec38f82d322a5276e6808393025e276c01380cb286528b609783a3090a129c516915b106e47cc1a88689277e208421490fb0e3e1efc54f8ee4945b12143fa8ebd145e28b497286ad22ce1e0c2684ebd825e0e8c0ae8da3094e52cc41c87990fea12146248d010502057499c812f01963af47b090fb02021ab445554b382ba368c2538d010cfa4efc24288210e3e50340ae933905021d6c83c547b894e1214097947b099952c60b494b0a8a304bc1d49450a9631f041df472b893a1caaa3dd47b0745529e35d818b294e4fc2a57c22f04622f9aa54c6af032e52a28c8c48d232150e60dc943899a71aac24680f319a5520e0bb9482a95b1b0c9045339a6724e9440f4fd185023f42171c4730799031617180c5060d52ae0da90f2a95303d412854a7a7fe48e2a52c321074949b6343926c9d4b194c752484f85c211e442754a38d764ffc0d843c59182213c1e283029173123c45c54a1a21a3952a4fc3ad092a3bcc46d8404a93b07247d9549b891e11ba265c47b0995432e13f90ca8997132c7d85499a1ee1e3c41387f31dbe45caa4bc025003e048aa4ac7eb0c662022a49c7850f163b8a786c4b3046e43ec7868822a923008c00e81269e1b1e14786525d8c7e49723fcc47b02ee1fe472a548f8fee482a3e1c7c30b820efaa46c2ab103d522e0b783c8a9130eb41e55409875a5022015c6ff00560efaa43c0bb065952164498fb0a90705ec62654818dba3952265c181099551fe0dd820aa8fb05746d15451a8a2402aa3dc10506ae4b22a3cc77b0f8e20925e1d0fb17854cd625693348f9b1f2c3e686e4a8e706043e783cca21f1f1c88753558c664d5272ec4ab1cb94b962d28d3e9c274e649728e1288b3233c22c430187860c02a1cc49d11ae42fc201825b0542041c1b05417a82e22529bac35707494d762de85bb077d4c1e1ae9306a63b18fc10552d9820a48a485b8ef0911b223446951e382e205f442951c9877611ba027c2e921f20ca402791378e3a0a7a887c27f079541dea26868b22f1401e87988db096d3ec623d869d03020912779c49509753b3e24e8ece966f224c12248d580ae3ec23fcc895119e0f22395c1c90d72101c9ba825e8997443c1e6439f802a007405342ab865a0ca402790768313009400b80fc82bb04bc155839f0916478c1da84a902ba08d435886bb27ae442c9ff846f05de3814265843311aa0f94a28882507521e240c48ef326ba3c8a265c12f05563914a2892d882bb0e7c8f184a9076a122c155812f02ba10cca2883a91d1a11bc17784cb0d5a402c3959007104a1e243fc8b370312402259bc7ff0ffa3ffc80087670ec2254c2ab86870b251fe607d893b009a0fd2395c4a9076a122c746846f05de43ec21a84330fba1f543ed881307c61cac8018fd1263212fc476889328e60bfc7a8802701f6454c0ac8ee500220ad41b28ee92391132e09791e302ba0aac21983a928a250e20c4c82921d2454a0aec12f05562cdc96c815d025e0aac1cf848b23c60ed42548189217a132c8eb86ad240e1f7440987f904721a3c2cc931b23720fb23fcc3b50d5a481c3ee848b0952062487d91ad08de44dc1a48429283251ac00a8011263a1fe40f9826d0d0e165a0aec12f05560e7c24591e3076a12a40c48e45055605720c4d47701f608ec0c45477809e) (ReplayFast.packedGroup 6 0x136c27086a90be5549611a86b121d1548679982c71fed54763a985648d7f06d485946a38d46137c27086be8d9f08d436746bf846e1afaa7bc70f29ed1afe35f8690aa1f1b043484e998ec2157a74ac4af04d91b3e352950e8d9b137474a86cd0a463a62366d52109be1384a8b86cd0d9e1a42a8bc4dd2a3a1b4274ac4dd09b6409c80f8e950a56545c810552389ba136ca91901f0a5a408aa91c5230a7240aaa90c4dd09b6409c2919032aa3f05e47ce551d8a421bd4376875eaa370e6c85e55198dea1bb426d87611dfd545e36786cd21d1246644a89190ba1133623f84ccaa2b137426d855f2a271bd43768760aa231684540550f8d7a43a2453c70f114d44b6209912ca88b1b9ca22550d80e64a32a85c05d0272151c0484e3b80c600d471d55099ffe3cac09b8f80a6a31f749a844eb8afe13aa368c6d1206a14b481446038c063edc30390308c0718143018fbc9bc716846f1519d82b64672a83d13f01e24c6a368c5430a5640aa350c6a10da14c5e29193171e0954163ad875919e913be02184eeaa071d2c3dd54e9a5824a5292fc221015526f603889bc827b0b2c09e806124be53a2908c069242114961fc85fd0a494b0602992c0aa0304ec58854ff920a142a921c7090a82490a486c90d237d47560a391d4a53f4a7c92154fd80fe186c2a58518a9f700c409f8090a9f3186c99754f785f6463a1ebc3d7252153d638e831b053553ce35392dfa5be17e2a78c4c707413f3e78f82d5059e3f3a73dc0471cf553be24c8473075a12dc20188eaa9db05e4a0b88649dd712a47755257837250748ba4713807e1c4c14748a785f60b444534f49890e437492b4f459e8a151429790aa9e8b3d242958f44a9d703bc2ca4e35806a38d2a74c0610596024289cc319227146fe39d91be9e4b3f4c7f482c71e491b4e369879ca9cf4abc85a54e58d161a042f854e38d4e17c2599c5a70b5a2ccaa36c01d28d95386242881ea9bf06e424e8308a6a30ed421a9350a9bb12bc36292c904d6074491c54db8d322b3a3bcc7830ef153663c487d91049535e23984baa9ab20fc8bb54298d6a18e4365509f88f60912678ccf10a8214d484f5301891e50a27b7c1a11edd3b6e3558eda9ce308d47384ed5831e4c02736c2f11da9119e01f846689031204736540188f65002a1bc46d005e1dec230832c9ebf00fc7af4879859e21e270ec6b11c394b5602192d492f750dc4bd4e1588f238529c5c47927153e3e0358f8e866301dc198494b89a6252a519c7eb1465533e23b94ce9e7f3cfc29c8f46a9a711f412354d18c862f8aa67c6dd048d41860c69060a99b152c331437382160dcaa65c49913994bde03e91d8a1470ee43eb87c4a14312644ae4f4b82164bda78dc54b0ccd3c6635b8891217e04ec1304415882a3c6478d813d1e950fae35886bb07d65312789c58f1e2533c68508529214518de31b8cf10c6233ca31bc6410c6e340aa64c68b0d0217d2a63c47d048953162458824a987118c22d83eea98333049f48beca97f0ee48e5416782ce06b2a58c277296152f63588824a38b11fc8e254bb817611ba8afc469076a457aa5cc015076e0654a1a4ee789123b9aa5bc64b296d4bd62de92f4a96f193455a4fe79e4640041678fe6a52f0ee494b4ed3846e3b4a707c47d1c1d52d694c84c0a96711dc12354b184f60ca2a3ec6970d2a374a972c6970d2a35ca91dd3e917b52bfe91d8aff071e4b9257fcaff15a541862e09060a8f71a5c34a8b3ca2cb44fc27f91650e4a0fcaa2bc6990d2e1a5461f4fdd80ae3f72a28c6390c8632d2869c48721a52a1634b86951509384623e83831c2148fe24593f91049420e91f90828b231ab42c8543b835a50d2a19c1b506114f5656a8abf1c962b829d2c64b1b994cce6358e4b17b503ae075802c884f0ed42568426a5eb0edc97a52fb8e464c9a830c3b720c14b9656a838324754a5e3eb91ca8bc34c6c2f983eb0be1176e2f085daa50b3ba4259929704d53e562438f94a46f013491b5095893e3592848c72109fd3c4e3908f12a0f3067402c4f19826e04cc78c505fa0f2417a5e5c64d179522d605982c9116941e609a81391e31417e7a5813f1e350c2635b830904bd416624c92829dd73b8c41d4bcb8c72190c5e543dd87ba3baa79ec3b525f53ce668e8b2127d2308279acf3d1e6a0b2416a8f389e6b3cd416790589e7b41e484882c71e793cde84a8f3705920b5479d4f379e6e0b3c82f5095a1123d1c1639094a4c319343258b6c9fbb121c02880551fb9495681a87a5207148fe0a081431e3147de234845f07e9420e8418f22a00f18e43218dde9fe7076c32d862495ff0e24628436f95fe0dba65dd0fb23ee11ba1c2c339066a3fca1b7c385200e0dbc66043859a16333c1c28b0e95ff32ec57f4379a47e0de41be838f18a548fe56b8add06ee2b4a1bccc7706f2315a497c0ef125d48ee62b8c6b070a2b728a9c64d22a548966c8826086e7127ca12436f86de0dcc57851d18c8632a28a9c6431761227635b849911392bfe8a98aff07062baa65dc38906fa0e3c65d51cd8c9a202a305c6b50c153c3e00d8f0ea2a70dc41bb8ae8a0d31bfc37a87faa00f0de41b78b02a00b48ec7674403893e08c42014fa39c9643c4a104f898dfe1bb43f0403d896600f2709c0d50efe384a4e0c4a713813d8624f89cc938312044e04f518502)) (q (ReplayFast.packedGroup 6 0x1d480784cf29d1266e4cd913f0ae216142c3931b25fe235421785e725ea452402d807500de27144e7d02b0f5640b24e2c2730aea0bd426a875b1f763e0c7cf8f5902b600e40598135210d266e89f85710b0a4bfc46a899b085e4bd48a480731fe21eac7f7499ba27e15bc97f88d50e52266c49f92c10ed1266e00c8277252a133c3eb8703236e1d148478fee932b01d49654981827246aa4bccec11fbd25be2ff842b057525ae01a805f01251b6e0b18211008e1b6a4aec073251d1bee72888fb29f51bd60308e348ddb052c91046cf909e23b219bc52f1c7504f619b803102791b3624c84770d32091c4498f1926291a8e234845f07d919760598e728caf0a0418240eb8032037c07545af8032039c4b5450d803239ec01680db035513c600c8723288d138600c84f10001137e00a920089bb37bc3198dec89b7169c6f142cd859a16042be8f72859b3dd42bf90a6804f3f9c0138f2d05963fba013c2d7059a3c82010c383097d006626d84df0d9e1b5454f84e109ba24cc49e889311ea16bc222850d138a1a6412380c3003255744b7401989c21b3c32b89790daa2a7c28689c50d32137449e88f50b5e11144998893048e030c013849713ca124c54b86f50dda008400c82e9091e0e641b1832700024c3a286c6cf09c2009c26e893d11ea143226ec4dd0d9e13844fd8a270daa2a7c509899b132a2a3c4e245af8d9e138401385af138a1436286878112f116be27086cf004e1b5454f84dd13f61ad4513869908ee45c41c889de89c31b5454f899b004e1264270895d13e9167634c84990d6e11dc1bf91708a1b16bc37d86ed0cba4f1ca92867d0d45138636a8a9f0d6e289c2d784db09c223cc47486cb0d3226044eb8edb1456167226ec6c10b5e137432a89d913d62a140da86cd0fc6289c36a8a9f0d6e1b2c49e88f5126a215c49888d7004e126428684bb097e202c2238477140a1014a9289ce940b0db451386d5153e1b042d784dd0caa27644f58a97004e227408382a1059a0cd41b28a0493d716bc26e865b0daa2a7c36785a713d5137636086cf09ba1384a8b8625036a297c4ec8a852a2a27aa542ca270daa2a7c53b802693b31b5454f8a8521d2276252fca5f2a4d29de24c830894bf138426e86c10c4a289c2d782132021289e3178e98937710d483a4991871e12fa4c0c6d5153e2a149e389d892e711cc9b146ff91ea1b5e23b8ef28d9f1bfc2d746a39c66436424887911301009e0138a5e8cc304749f8465da72a16ba32bc6d51f1116be5138a9f0d9e16bc5138a9f0dae18bc0138a770cba195c35189ba8b5f289c54f85af004e2644330897294ef16ac53b4a278d8e16bcaa24a0d85d20e641b349e1895e4cfa2edc6c31d2916be2d786d5153d16be37a89e10dda1d7c3638a0d2a2e553c333951709ba136c2d786c10bb528364f08a76937726ec4eb49e18daa2a7c37a86ed0ec2137426d855f0c5e544454791110d5a275c4f08a0d0186289a366c4dd09c254da1c2c1070709009e41f802713821b328acc6c514411b363669544939712844e550698866453a7c4c5ad153d2a067fa904d067e3e121c2c385282528e62198e44944320fc8b649ef88fa21924e5c433254926b6a908fe4881f103c23746ff952e3ba436286fe93033e2441248418c724fa23b1c4a71069009e4c0876309b6137401380a52a26158a013c9810ec621040138483152e129c41f951520d220d24c0c6cd153e27bc4d685ad130126b64f78841222a272c4d687630d9a2a7c54b86ad090a129c506883f2a9a20e44108e0d0d825464510866522b254c24f7c8410d9a2a7c4f78a8f133527be42089e1004e030c26d84df0b221dec24286cd153e275c34c847d048e225c4629399273e28e23b1ca770dea1bb43b1952293c3137c26d85932abe16524d1c64d0d95253e241894e932b16844f7496f93de271472589e09083558c366ca971081198623b86d70d9a265435186610cae25e44b7928b13451676540859d14ed3a5608e8e94952f1b5454f95111d321b5454b9545153e18bc26f84db2aaa1ab42c980c301e2289eaa686990d9624cc449824708fa289aaaac6d52ab255164cd8a9e952f1b5454f899b13eb27d44eb8a8f89be136caa249f58daa558a4ddca97151e26ec4fa8a5f03765552ab1d511153d558624c93caaabf1bec37686ad0f2141a632d932d20d1556637d86f52ab154be41f88b88bb7137c26d84e10bba176ca9742fd88fa0bf41234e1388fa384a013c4df09b6009caaec6ad0b2555163579544aab718e481f4e998dea1bb426e84db1d32545c53b55598f3a555e08e92c8aaab11dca76499b8b5a266a4ecc6990d2a2762599c5a11665553e290954eaaa70e0ca10555188e605ec3e793930975553e3349516a19b45bc25d450d8d82137427081e10a191bfe86686fe941b08dc506554d8d6e27d2aa5c17b24ad43a611a86af21d155260bb820a92c3258440655478d3a43963e790e4a0cf0a041c19066a6cf3ec42e9d3670ba555160778592aa8720fc9cb554181de3b9aa9fc77b0b31116622c83c8815f20fc057553d907e45f2a9dc6af01de095aa9cd365101954de360862c8dff1bd437f87fb2a6b12cc9f6553389160fc2a98c4db09c21f74a97c6a90bf154b62948f2caa570eb43f5872aaa5320fc015511189be136c3c780f122213fce3618ff2aa4f) (q (ReplayFast.packedGroup 6 0x27f63c7832e8247124c22d8279003e0094258882b095a048c4fe8a1914fa29a451d8a4f134a2a04085815d1c863de4522840129dd29f62d68a7c943309ec13b90b90f1e286419749fd92ea16b44fe4a7d8b42265a50cc0c313a6296c23b84bd11d623b485f8893048e19ac34c89fd14763d2c4d24a0b8dee116c377827904f609dc53e832f029603c441e8a0b0ec23c7a505ca190b42282a965c219088129f636a8a9b0f1e168453e52a1842a0884313529988ee1a7c1224a358b4228d294ac4c71fed49563ad89fea47f16cc19152398fc627fa91bc6b722e9488631f87eb1011295e11b8a568987072426152058c863b6a900c6b70d3212eca6788eb018642fc130810702a146ce0dc91b2a3ab18fc8b951b38c9253b2864c83d1c492dbe065824094e7191476d4a57896643ea511c4b3227d0946358825093ff12ec9b2880a908729cc2d38a9a8207040c1ca838b12f9040e4c6838d14450006253801704f6007c13e8025090a44fc237802f000246cc3bd810310862dbca3489ff099210cc52b84390155295e00f802f0ef61a3c344868d046e00a42c880a50a9e15640f886251d3a2f2c54d49ff803e0004061823704f209dc52b89c713ba285450c89ff0d6e190c34e86cb1246534a5b7d13f002e009400f827b04fa1214237800102061a0c017877b104a1a3c37b86ef0e021f845b78efb21912dbe13d827d090a2dbc23751c78dee1bbc3b051b78dee1bbc13c82770ec2464a8d9c017003e009411a80fb000146ae3c7848f29613fbe322951e9f9f1bf437b8837235620ca78fcfcf1e3e3fbc1638fdaa35712c43ce51738d7206ec7ac4189802e009407d88b90311456e1d2827928be504c4c1514988f6520289fc235092243ea7c4cf89097d449625690faa0b3416425f51239422456a888c7f31ee543a63fb86c123962a148b050638fba418a867c7412541431e2d38b34a14f16b455c508f8b422ef21b3c367140a0d82843c1c90fd6127486844c38c66130a83acd9104bd417e1da843507e1033634f80cd299d410e24b83711f451de61788778a08306ec31d8308a05f12bc08e8266a05b0dc48cd50298c761b2a7f8c7611e693fae26888369fcf045400c4fb78d6a3b6a7cfc5c103ca189a7cdc7f30fde1c0a7cac63b14253e268b786ca9f07124435881a527c913c617484f0941b0ba4506839909e30d8487c84f1064d3dfe2fa944b0be13dd6107920509753dce36088329eb312647aad41d04bd174e2e982449e9f11dc36e886486471a740c0936686270c4c191846e9e5f028c04e802c9e5b0b2c9074f21806e14ec030942c9e3b02d402680189e3309b4782c45b04a93bae1c4910d27bd13463a288230ede13424b5c177221a0902277c7150b9213ba47dc71512d623ec2774ee58ede1d1c3814ee39f0a04e47984edb8d2a1b2a760c74906a244b415e4e999e7a1fea74ac0511e26141c39288249d1f1dc405c8572803300648634e7b80323baa739c01929b938ee00c94b49c6b00647ca4e33803248fa717c019264932ee00c8cba9c3b00647a74de3803248da57dc01925312ad600c9492953f0064a4c4a9780323a3a0ebc01903ad2a3e00c94a6950b006477248f7803223da52fc0192471289e00c91b282b300640ac4a1180323b8a4bdc01912f5281600c94468817006420549fb803238724fac01927f927ae00c912293cb00649fc49df803244924ecc01926f9275e00c936c8663006419849cf8032471a4e2c019236d266e00c917289a30064268470380321c0a016c01900591f5e29d8f048d430c848ea41f980c221e437a4031a27e15c42c3857526360bd497f88d503f2179c4cd8031085e4bd48a4805b00e601d40378feb1eaa3e6c7db8f7f04e600e40ad80b3026a035c4368a11108900c60fc899b227e16143b38031139e006497f85e5227e15bc2b885870d0e1a2c46a872904ee38bca7c921325ea1c0c8a4851500f609a40a7905f15562bcc5698afb03763c742a38fba806307e401894f90432403a018c8d525fe07e40fe899b0bce44fc2b885870b8a0f0497a9149006201ec35040319eaa3ca47cd8fb7006204fc0ad818725ae397a0fcc68b227e4bfc46a89d903f2433c0d083e3252907e639481f9249e40a44ec8f290fae44fc2c38f55027e15145b68ab5138a055c0a792591fd51f5e1028f9b2582403a0fcc9d9227e15c497f88d50e5207e496081952292403c89f85870d1e3f5403d8e590d43053c82f8af683f300644ec868725fe44fc350856f0b0e1a3c345805711aa1ca413b929507c61f5c867870303f23f543a38e5924aa498467a864f16e507e679486d113ae07e45b649d9803244fc2b8868b25fe235402b872904ee27624cdd13f0ae2161434592ff11aa277c21792f5229201d481687a1205e1d9c4cd49df80324bfc2f2913f0ade15c42c285870d1e1a2c46a80570e5209dc3b389d71c5e3f54a7c921325ea1c0c8a4874700f6053c82f89df1e5e3cb24efc9df059e410c3d0904093bf3fbc2a38b3493af3d54794902b05ae04fc16785471ffa403c7f582c100f2053c59a49c5854244fc2b8868b00ae4bfc46a872913be27144eb924f201e4b4c75f9294938b09dc4e28019015600b497a9061265e1d9c81549df80320a842b8868b04ee1d4c4eb89d9938a02ac01692f520c20854997900e93af396475f94e8938b) (ReplayFast.packedGroup 6 0x3e9c290855b0a9a3cc40ab903105a20814031945b114e39f4826904920a21dbc4cd8f1285f704bc804855724c63cc40ab82d124a64af482490310e1e0bec19b45878b0e40c42a69321209a1e844a090488b0f00fc281c00b20121e8c79882c70a0614bc09781470dea516c7ad8863209a44f41ab81cd0516412218ec00b20121e8c79882c7006a1c6c008807700f63ef4818853d207a155c913831d0a0a3e8482885c503fe056c73a451da28a40c2281c00b201201b482287a31e620b1c03087b90a061534818851d0bfa46fc48788bb10d6391ca7d833324963d6a28ec00b201201b482287a31e620b1c01a85030a9a40c42ab903d0a7a3ef43dc85871f42058c0308eb10a3a2184a7d80931eb607f4829893923b207dc25590fa8a3b002c804806d208a1e8c79885030a9a40c43dc851c8b0f002c804806d208a1e8c79882c7207a018495388610a3b46548e0450380da411400590090f463cc416387b9006a018438d8eb115e6281c09f8f5b00a202d42c685050a0600b42c385bd0d22212c28e903112aa2184452809320a640f491385e51f42119c82847b98e3614bc2a29031243640f23d1c06f02923db2036c00b201201b47ad80b5028e39340fcc7ab209101b6083800b1d5e3acc0368f310a8e04fc3d281f880db002c80481490f4a41341ab800b2012406c93e9054801701b4798800b206201d43d89273208901b63dc90250a7601b482287b9204a1c5403082c5028641a47908e3d209a15d42be82f5012e4122036c7b9204a002c81887ad00da1e9c82483330f4641323dcc6db001613ae927903080db018416285410eba04ac83e400b80da002c2978f30801701b400585232049002e03685210db61cec162804b1c3e1c6c28285750b8a13ac097852b207a468c91390511f4200fc23388a5115204ac43887b91f0a05140378f5b05f2035c0058e7503fa02aa275c6db00da14ac81e91fd203501b603684eb1e6101b601a86db0e7601b41628e6f0286413437a873d10c6218489e812b29ee0ab48248333248141f601a870b10c22294048838d231d25a6409905089d713ac36dc7b1208913ae16289691f0a01bc2758f5b008a41f40a288a511f24b547b6902489d70b14737904d09d640942ad87b1208a1cf416284eb23ea4092292c73b00da1b6c4598907055e14948df506982861bd48da8ea8a0c701dc03d8602a0a708141018fa11e3a3ef2827c6870d0a45e4985944c8a2b1aac11a85b90d221aec88589df1c82412c2f4899b0a2a188a7f5c6a91fd5412e24894bc9fd71c6438b881c9e0b09a4133867d1e093f9e01b929e8a7f00dc29f931e9f8f005400881f69f3f08e44ec94369ef350044918f949dbf1ad467f4a0d89520ba41b082b3091e28344ec82392391283624784a905d250dc8a88a0c99ef11dc8b84a2b8d823b7a4c6c47711d623b485f889321660804122498993121a5c67b49898b5a1a5434c898917e64f1c57c4989931a42e425a89890fba263424885ad1456110c49784b515d20ea41c58ff89457263451591a69ebb11cca4f4c5986e23162796c65520c5130e24e84c29e2f11cc9454f0d8302551a77ac23721c53b7e0f0948e93fb123c4fe4ea980c23cb24dec04713793a963618f9e9d1f1284834495d8aba2572744c48b26a13a0e29692108e271ab4a6c43c7878e1c4a720c5891d1d1e1e3c38ede878b11e41e242a584e60a9271dd415246921e60308878953f2a7c45c4c59892e46ba534c4891c7528be231915e836711cc0d949c988e650224d2c03b1d0526863629284933b123c7864989931a124424c85ad13125584a6b899c931316b44c48b711456066c77a85a715e5262647590bf0932273467f86931312169c677499d95d232f40d3953a932f1b048b087791f35264e3608f9b106d263634c8bf0931316e475249878d82260e24284a712fb20fc7f58a2092eb124487b878f01f246449818eba92e3066c8c8496d8932316240dd21d1fce4b221fed0cd0d950cee247878f2699062623a84771391048e34f94ce81fb126478b8ece800329a407e8a23000226344b881230312295c247848b130e0cec41e89a529b6528425f896d11e654d4474942913410cee964810526ea402a0c4ca6912e211dc117827b04fa09dc4ba8499097a23b419d81891fca3d7475b8eb508de123c245897d130e0bdc17f904b078a206c829433b94d225c423b8975093212f447988e911da224c41e89a50d6e536c8b894e7240a1684123862f0c9605bc4ce8997018641dc4c9412394d203f44b88a23131a11dc000822f04f2124c25884b3095a260ca4b8989097a23ac19d883d02450cee2498ff71d6e3e1c19d833f11c2413c1fe883120a9288e24284a7107e3ad487d40fda27e129c534898d01fa288c89f84b1292e260c1bf8e41024720bc091915a81fb29a45118975131a442c248913f003e00a441e90c9096212b451780fd130652944c481f112da0dfc7e34e43875a0b8a720d00b17660e924fec27b04ee27f253ec47709321adc25e8135250529a62d686d51535293e7448e41067e3aa2522c47729cd28be9cb81888e0311d49b7410387ca10f207ec6ef0e024f2451740178d7a20e2000c017004a0db40008103235603f24b5c47712d528ee3ac89fe943310f47cc400184f609dc1b680010206123c193400184f609dc24283270001)))) (q (q (ReplayFast.packedGroup 6 0x148404280fb1fc61bd40368ee28103020406c40fb80061ca4960901a81b3060c054854b207a000c06c85ef026d0366054854b207a04dc3a7800300aa3ac4392857b0f56412450291430b0a1ef4360911e8153000c49f9051015202c6401903c8153000c02a85e726f607e202bc731006a133a001d01b01b24024001904500ae1cbc09d903080af02a406c9009000641147d08eb101623fd407d8f31024e00cc7f180570e52485c7ea82c11da20a74818807900fa3d6c18585351f0a3ef4760813103fe0d4a093c0a901623fd406c900901f63cc40019045042a000c82282d51f4200fc03c80811f0a0c7481840fb8096156411092ec8163000c8228fa104e602c47f182c901f610bc79880610a0a004c00880511eb60a2c8288467114a22b40958869055a1bd49548333025e049c7c2428b8a0a01447ad827301623f8c0019045059203ec2178f3100c253ec431913d051601bc824450584e602c47f18003208a0b2407d842f1e6201847d0803f015203647578eb30a1e3d6c28e90510e4a1794282854b2062280418e887929f514760308003208a0b247d08467115a21a4a7d450f84e602c47f18003208a0b2407d842f1e62018406c90091f42143c8288467114a22b40958869055a1bd4199812f20aa131ca5281f88a1f000c82282c91f4200fc05487250bca14142a59031099f01b418e8f84885f3e8401f80a901b24024025855923464b14110842f01561bb450490511f0a3ef402d8f5b08ce02cc8ce40fb8152000c82284cf1e62012c07d44cf8006151c82240fb8a42088405580750a5a40c2058c0d92012015c394829d1d620a7c78a8ec72092000c82290550f3e20bc82640a98006411481e901b01f6000c82280d9201202c4818901b027640f40548f311f4200cc7578eb30e160b542678ff500c2166c7af886310c206d489e812b044a0a3415783c107f210f42639054899f000c82280d9201202c48188081042b255c0c1c7a5209904ee398872d1fea413404089568163406c00190451f4240f40548f3101b2402405880fb9fc6015c75f81368163018c3978509040a15240198eaf1d661c2c16a809310c6218482a913d232a131c146850f12ce0f043018f5f1fea105c21d40a9a07a03648048003208a3e84025813b1fc61c2c26780a920621cbc80d90550a3a131c483890b121e21f489e91ff117614ac0588fbd042a4ab42208ff507f20b2491740b1807e09c40ad806b0402181494e8f8f07f202c4220843b014a0f04147818305ea031c11e80fb1eb514ae81e813b1fc6133c054903101b2402400190452036147448591ff120e21f482a84c7100641443928fa1007e012c82e85051f7a180c31485c502b601ac100929d1b9a33cc0c382c91eb9147600190450e5e012c06c900912ce3ef47c881491d063e12054c13b1fc6000c82280d92012012c2a78075015226540978149029644bc3a38f851eb63fd445a904c899f000c2a190448277000c09d904484c7049c13194ba827740f480d84cf026f200c82840d980061b6a037c81320a900c64b4905480073e840378f850062402400190310a9a146c7988033026e4af47fa800b05963f8c02b914525fe01fc2e28fbd03fe056c72f886310fa4ac489b400380de3e14034803120121c6c7d0813b00061cf43b285090a42156c2ab8f31207a00cc06c82051fea023c43091950a16180c19cd22d2035000e018900900de3e1409d8fa1209a0ce4290855b0aae2004798903d0006081487e433980de00c48048f8502763e9c7c29009209a0ce47fa836500162c447f1815502a6156ca834031a49a00c21a9d0fd20990c762978980806301bc81e80311e620c5e7c2851b20621c6c2ad918b209a14ac18b8f5b026a19747d38a80862f413492982fb8f424122018d03d00de3e84019820500623e140428ee30a8a147402ec05d011e21848ca91c121fa3fd4911904c80633e8481e8205006601bc7c2805d010a00c47de807f00fa40c47fa85331dc643148e040319f4240f4102803300de02140da8225010a40f40188fe3039a3fd404182c70a9a15145b641cd9f0a017404280812062180c771853329fe023a018c011010a40f47c291391eb604c401886290c06053c55e4031a2723b1c284854d242a4bfc018909280df3e840e6801100ee01bc03d80791f7a3cc48188ff503fe00cc18e8fe305f6402482b9137249a40f4831853306a624148df42fb8066056c0ff805b00220b2c29e903d0aae4bfc2e291a1226e1cf41e0904d030e22dc90741cd839a493481e41cd9d620bec7f1914520623f5c7fa80571f423bbc7988033040a14cc0e690091d8e44e482b913720923d6c17a831706160d4c431886110de46548df8603027e394c2c0904d01ae0d5c058812d04c632ea1a9c0611d62023c80d812f06a5073617d8fe31dde3cc47588fd71fea0b2c7d082050066018429e932b0a663ef42fe809310c204ac754904d059601840498861025648bc1fc8e47066623241328263039a0db402b812b1c8e0ccc82b9137090e161c4aa92bb290d161e2438157022a0c4465d4337a466414217dcfa10b0e3fd417d928720790bee7d085871fea0bec92c9009066e16347c68f308b1b0b440a1854515e50cde7d09259201200fc290855b0a9a3cc481882d10286516c2f1904c85f74964804874304f200fc09782fb207a) (ReplayFast.packedGroup 6 0xb1c4bc404d800a01dc80d80451fea4b4c7f19271009a0424824404d801640241638057204a1c543178061006e3ac482885c71c7e14fc72788f9120607f410182f505fe04ac43588551f7a3d6c37a828d02c6013409783c1035606c41d1824b049a0ccc1aa834b0be20aa423785bb07f24a42002c077203601147fa806100ae409400290490e1a02a4804805d01264b4c37787191fc6414416385c71c7e14fc72788f904060bfc0958fbd1eb63c7403540a980ee406c0228ff500c2015c81282cb001625e47f192d31f41024e826800520921dac02b90250e1a01147fa873500ee406c030803704e6134c7578eb300ba4b4c7f182c7012641442e38e3f0a7e393c47c8903040604ac4238855055a0abc3db828d067a025e42788d921a1024e0228ff5203601749698fe3058e00148248057204a1c3403086f307ca1f842e285ed1fce07f422184c7277d01760228ff500ee015c812800520921c347d08fdf00c225e41638fe322723d6c01b8205120621ac09f808e800b01dc317901b008a3fd40308057204a00dc02e82c705963f8c80492d3127653d418d8fa11eb60f041f185c9040a41442fb8e3911fe240c43f886b000a023c065812f223a2e0202ed04d00ee406c0228ff500c2015c812805d1fc64b4c7d08979254e1c44430905102560f8c75494f5201101768268077008a3fd40308057204a1c544bc8fa10016402439a80370df649dc7ad8f850642051c02e8e67074501de0228ff500c2015c8128037207a01dc7f1800b058e402437d8f5b0126413493b8f85028e025c90d903112be4c5c1998fa52091025e38b82fa812740f40228ff500ee3f8c1638057204a1cf4084919f20921d9c37487d70aa223e4698903080ef40f438e921b2062406c9698fa10e3a01147fa8057204a467c82691c1120e1e8488c904920aa38e44b4406d80ee098c38f406b9fea4134540927e80bb015c8128e490aea01147fa800b2012018401b86fb0fae3d6c824804d012e1a8482692771f09016e944808e808b011402e805b2035017679881431dc64964804405b808a3cc49168fbd00be015c812853b00ba016c7d08041011e218c88c8e39066d01760228f3100b63e840ff901b245a3ef2022c057204a016c7d080411d62416c0398fe322ae0ccc0228f5b01523e14059857f026a017480492db209a01ac06b82ff20921cdc29085550cba40c2035c87111fa1e847288577209101767c28f5b00ae40942bf836d05f22df40a9887111fa406c72891fd0a6e40f2022c057204a3ac482d8fe30e2a01cc8ab8743276612a41fc805b1f42011403692590bc60d640a2897b1f164b9c05390310a4215740e9903d1f7a01ac02e406d9f0a0114039833900da49cc818406d9f7a019402b90251d62416c7f187150e864ecc1fc807300b63e84284852300ba40f42ae925f20350176301894a80b71d0c13c80571d62016c2fe805d1e62257403993b3008e4b3481e91570952180c0b18211137a38dc20e802d066209b417786850cfa1a1c23780c1049614341f4917a80bb017404940698afa15fc824893b1eb5017604287431d62406c02e82d12012496403482bd0826103482a94f1250249f202ec05b06723ef402f8057204a14ec01b85fd00ba3e1492c85e3201241340a1945b0bd640c202ec057204a14ec01b87430272024443191190fae491c824405b80ae409480d92d31fc601b48ab8cc700b601cc8188f310a52142c48391190fae0172036c057204a406c9698fe3008648b47de806d1e622574a86903d0a421554818806b0a16241c88c920d066d02a692c85e320121ea4826406d80ae409480d92d31fc61c54021922d1f7a1d0c758805f0a7601b47c2925922260d64804912d05a226940a180911c7a3d6c43182f5016a01341258b0480db0214083813900d240240aa82d115ed01a61a8904d0f42017691e904880af015c798805d208a01a49318ff480d3000c02e9045244e40f402b8f3100d240243d1831680d3000c02e90450016024a02ec05d2062015c7988003015214840588fe301b2242443b87b1201201b47c28069026201c410889bd128604bc7ad80b30222096471b912b0bfa0fe40938ff505922432098c131024e3fd2098c05d00ae3cc40548559207a180c0588fe30a4240c400182c9121a200c80d83f920a2086c1f2843e824f015c79887b101f64022036c0b11fc6015c79887b1201201b47fa80fba5b6060a06cc0571e6202a42ac903d0a420174818872f0006259c7418fbd1f0a26f40a491808163000c058930320a102c605480571e621564058405d80ae3cc428d854f0152411202bc00300ae411402e80939fc60206969901a80bb015c82284eb006a000c02b9045244e40f4042853301020b4416390091fea406c92c922d1f0a3ef47718203039a0172040c00300ae4114913903d0a66018c284803501023ef4301820329fe024a040c0811fea015c19c9044810300d40018057208a489c81e853d0e763ef418e8f8500ee140a02bc05701f63f8a02bc0571fea0204818872f05aa00d418e8f8500f208548c040578152015c27a901b000603649608fe281b3015c06c886102561d741998863227a406c1678085001600d4496806d20120bd43d590552092131c2c7814f0749015e16780a9000615ec8288803207a179c2a593092062015c7f140d98152)) (q (ReplayFast.packedGroup 6 0x142486d92ea84132974975816f027208222a9c6d51539141e24886b11d2a094402a857b0a0e1c848254551836a487a156d21f22161aec15692c889d705ec275454d873a42f22a4c56f01250d4e26c84d506a514a626984d50a5113ae3e784ea8a7f4b2499089a08a7b049c01684fd0be514e63ee90f68a67072476791690c190fde312874b07ed14c647385d08a0b1ae42829169299514b61c594a08a5711dc9578e548a533a5c74d924f1d4514960f687f729590c8e3e783228a47134c26c869d02f22464a07451d876a10d4734435386a6247c306431d87320c7228dc8f52ac114561b684be8a1f08c426c84d70cf6228c12f450d814a0892284ca55131e4f1c4e8450589b213540dd860c8a071b0c9ac44ef88fe46ea275c5d50cda175a268c74b1329133e258845d08be10c4413836a88cf04ec137442f8c9a2eba188c31101fd1076a3487dd2319104e13f9186881b0e4425f43e9876a54ca1aace5527ce43421a9c4d709b2238a19ec47302ee1b7412040758316098a021c04300e90bee25384850d5a0bea12ac48d04a90ce623190fe866f12c41cc910886634d5c9e39445272d00060008514863b0004506431780023e7a17dc00112f90be6000898285a300044c342c98002264a160c001132d0af6000881a855b000478e428d800243a2145c001224509f60008f2e84f70004772427980023e6a13bc00109a1098e00085ae81d70004075424d8002540a00cc0010031092e0008e7a842b00047394205800229a2101c0011c6507fe0008e1c83f300046f141f180022bea0ebc001156907360008a9e8357000454b41898002075a0c1c001151d04fe0008a84827b000447b413b8002297a09bc001142104c600088aa825b00044fd412b800227d2093c00113d503f600089e481f700044ef40d98002276206bc00113ad02c60008330815b00043dd40a98002266a049c0010e0500b6000802c81030c4c14e40758a621c547f0406f8e6a04f2034c2811c2900065078001236d00963da8948803f05249644017891224ba000ca2314b6024c04080010dfa1bdc00b8a9b003e1e741cc84b1227e06244db89f106da12fc47590bf04f209f424c86b720ea4a2c8ba81b5149639fc549401f8102009400f89b6804b000413c827b04ee12c41b58149141e471c78f401f812627c40408093002e2a6c1b686b7003e009411a8491224a292c014d175218242c2012c06906da062425e89d30d3226348f5401f8126007c012812d0102005c54d800104f201d4247802921f6293c51a40298002007c13c8029095a282c0f88a371496283c0dc82a31f81005e00086fd0dee1bbc35e883d1f9e005c3ce8831073244fc3b0818900de26ac4ee89c7251612647a78a170ca2285200bc6bd107a3f3c3f1836d1c32005c8f28069224a12fc47590bf11ae007c01481f1136e27c451b8a4b0372102412d833f1f99024e04080010dfa1bdc52b809315361b4c8f2409394ae122c248836d136e274c52086992941020636a8a0f00021bdc377827904ee1d8478f80a5108501de23980fc80eb03c44fe406f84f209dc7f2806ba08e0b247fb4069892e12644f1405d890e3cf200bc4b1002d015e257949a809b1ab44124045a6e24f14419403182b60194422400b80ca02cc426400580ae409400290450a72406c0228f31000a002c02b8563009a402403590450f4a1eac826904920aa131c018886310c244f4095807500d20e82018c0050016015c0228563009a40248128f31006e00c404894fb1dc63d6c03d8f66808b0174002904503f233b47f18077209a4b6c7fa8045000a411402b90250062002c03790511006244c81e8fa10aa640c474185251f0a052490f8e2280ef00143d29044806300143ad9044801700148228057204a002c7988037006244643708575248644f4384875b0f6215fc3d28f4d20123d6c826904920aa0c843b788130f22414439187cf051a3f8a03ac005208a015c81282f506363f8c16a87328063002c7988005208a015c812890700620b3c3ab8ff5225e3984818406b80c2017c7fa91171f7901a6002904506660d443ae8ff48063218c00290450eaa00c4818818300ae40940058f31006e001482293212a163e12018c90700ae40940058e611e61002e00290452302002c7fa800501f64112005c00b1fc600c48248ced00bb4024026c0050db500c600287ab2089002e002904503f2001482282c9001640c403a803100ae409400290451006244c81e928f1f41011602b90250086001482282c90e12241c88c913d0dc214c4496828d0aea171417a877f07821f3c824938f20a1002e005900900ae40940218005208a0b243848e8115e6052c0a48f5b1f0a46f490c8e82800b015c81280451fea00147989289009a3f8c005900900ba3e8480d821b00d24a340568075029640c47ad91c124323942034c0451fea01347f1800b20120014798805d1f42406c10d928900ae40942aa90312382241c98b91192092392472885751eb6052c8f8405d808a3fd40268fe3251200147988057204a017481e84ef11f246543b38555238240c202ec00524f23cc2026c0051e62013493c903c809b01340408fa0809b00147988f7120624a240228ff500ae40948e08907223201a4735400580ae409429d80451fea015c8128077000a01347d0805d26223f8a02ec0610e2a) (q (ReplayFast.packedGroup 6 0x8bc26c84d7097623ac47688e5112609142698e97036a001c004800d08a6154c35b80010d3205bc74984bb11d642fc13094cf018604d431793e30aa6179c38d82250d82027c95080a526f6140433f8596801b154c41f85ee8013114c2a980010d321b5426984d50b1a0c2474f8e971d3618642a586690bfa3acc26a8e9b001a00240fe8201039e10048978e8a8403135474d86e30dbe22144ac87ed07f210042fd8e8a800f154c0008699000e3adc2c6400789aa40cc26990270aa61adc0008699045e3adc26b84d90cf6228c31784ff0a9e0804003844508ee11ec287826104ba06d40838f33027214cc38d822b02aa10e41ce8d168a67179c2a940078002154c34c86b709ae13641178eb70cf6226c12380c3048a13fc2a785211146114c2fe80071e121c6a003c12f000d09762f78552840313fc2a785210aa61adc0008699045e3adc26b84d90cf6226c45184530bfa11f49ef94d3048a030c38d8007829e154c35b800d0012001c083826104ba3ccc24e82011106023a27fc0010aa61a6435b84d709b208bc75b867b113623d422984ff0a6611f4725941b0bfa154c2f686410afd17b6528855514d913fe24788b909fe4244392881e8a67154c51486411449114e2a986b700021a6439485ed0e5a1cc4229820914c9114e00085530d32163422686b70d9624cc449824502de245c299845304122982229c0010aa61a6426984d908a61c342e78a49147e1f1c245905e8e63154c35b872900021a642f6858d107e1cbe2a985ed00021a6436a84d50aa23c2ca668f108e5b00042a986990e5a163436a84d309aa3a7c74b8f1b1d351cb62a9864d0c72270a394c5530d6e000434c87290e5a299423b84990976533c10488ed018618bc325889314f209140b790770b422a1a396c7290aa618e400086990b1a11542269429127a23d425d8a5c8e53154c0008699152a18e42c6871f8d52134c41f86fd1e061794788471b8aa6190c4cf4715890a07fa388c6a90152207228fd11f0a3e01ee03d92dc8a47154c00086450a451c3600084d906451c2e1de813e8e131d6c14082d88e071aa4410881d08ba1e243c181370516472c09f46fd890a4ec237dc65f014a13cc2b446f788ee072435c90748deb12b43f8883a8de716fc9094131907229bc22d81310d221dc441146ef875a132a2eacee90b721b1496e85d50c4d1bb60bb90e6800300042a946dd891a03b412b426f8d8604ac13746dba1d6390a000c00113a91b4e2dc84f3289a15840cf818f0a2600b4075857122f11af617c85ec8a0711cc77941438ca21d82000c0010a06190c54640558922015461b814304a11a4e0ef86928d430274349d10b01eb038c07a802c8cbb209c13b46518e321c5c825459389e653942c9450380024e543268e310d5608d431789af0d76442c3258639136a270c2dc86c105a2140c34889b3135202e423986b7093203ec83a8513036a4d622f3c64d0bcd182e4d4863b13f10af625982bc8c07190c4fb45ef8c8629822f6c6390bd915ee35a8a9484a7094c934845d08b6039c06d857a8bdb190c55045038d8616e40c981a50bda39e4095802d0a26140a2f6c6c30b721aac11a82691e324a8c09545e78c8626fa2e3c48d26a5015602a893f26f6412a2cdc5b90d56171c3ee9469034e3b9c92985f882873c4c82540018aa6166c34a8001151904b63609335095a1fdc24882351e7a0ed4952843107ca1d241ad90f722ba04b2000c59b0d2e29fc0a185b913aa166c3498491046a1c4c36086910ae215bc13c80008baf1b042dc84b302563ba413794ad0bab18b432993208b931e3c87c459b8286275435882d10b3629722e3c6b10b721f740d385af8ca617d22cdc2090d6e27cc15689d48287050c54a45318a62487a2c7ca7f151a50c453a458d89b2135c11886b71179161e2e081e503224ba22c2c16f2a7515fe5418aa114c2155636082fa8a6348a430e86212155050e4ea85530aaa29fc0a185a31331050e0a193950a6115ee76a85570312099a298c531055a27ca2bbc5571e09156e2ab92c88a6315542ad857b0d7215dc9ab823109a628a435d850702de3a5c298457b8d2a1a5c54145778aaa156c35c857712621b2a2bbc6b90462136426b88e50aee134c26a8e971d363a7c71593090a963a1c84882ff1d4d15de26984d501ce3a5c74d8e9f0a9614022adc6b904621b5426984d909ae2a8c54486bb0a0e1a6c0b785d1122a3a5c4724555a78e15522abc119022a00b2299c4d909aa14ca2aac1430aae1552298c4d309b2135c34a85308aaf38b435d816f0aae134c26c84d5151a1a542e88915123a182c3f585ad1316156621b8e448aaf1b54a9489a68aab154c2aa85ad131d15560a19395151a114e35a86950411050e0a189b8889704649f5420989b2135c36584531262113422588e4828708240a1455189a6136426b8f031e0222f2284c78f21ee17bc83245058f8e43da229c4d909ae0ff42298455117908260dd855113e5050e2a989d50412050c26a84d90d6a183449089350d961a5c15689ed13d244542d689768287154c26a84d90d6a183449089350d961a5c4ea8209124a223c47a820b041a12fc0b781430a0a0ab44f6450589224644a9d838b12fd0be635482f886a71b1417d420989aa136435a860d124a223c45182310a0a097c22a83530d261a5c4ea825d0412) (ReplayFast.packedGroup 6 0xca440983250882530a194c6c110761194231910b091a08d41f586eb06510e9e0c886bb046a20bc1d392411e920f6c82543a7a216254c3a483a715ee464c49d83ea892742e4360823529461ac424940f38b5a01c43db86c1091a08d4260903f0fee1fbc3f9882b01e6163c35886bb2096080c421c78d259d13062608842908b01c490f449390061d3a079c43d202101c60da85ad0d82123411a87b701e642e4a3d86b122163a5435d81630b6a01c403f88450c3a185c8b1883b09260c2457148458ac2210a079c0f32215210e85c8b328dd70c3425883a68983189c37584c090733ba499092dc9067077c0ea87c4906320eca4d87492349208621e90110ca62cca40dc7d904f1200e3c293052095064635d819127fe442c11a82e9096243741ed904b26021e2c400ca2712f51f5e0f781e700591f3635b8ca68bc7178c3d4437786ee12fa3e4c64d156d1f162da910a8f83190c59e46eb8c521f0428986eb04a91eee3dd8a2c8e6f12340cc90610e6d1f0633f90728f7f19a481f47bba6e647e23dcc64315c91ede321864d15751ed62348ec28f530ed421847658eca00b23d1c3d929351dbe22083f281e703840794467895e119a3b5c4fb29c51d964e792be8ebb144404940f381e604aa340c68101811d5e2df87c48e9f008c2e093368e77190c6bb471b83be1c6a39bc2570b6b03842da47358c863762399c64d0c862f12398c3bb29351cbe3218df08983123433f85c104aa130407981b08e5b168c6e847298c86327a38fc6950d2e32a238ec65b03091c6e0ea802c8e1b144c2b046eb81c20812372c6a326b60fca371c78d2522412c375938c8dbf007400881b08d9b2f2ca178bce8d7b4434a07467b8f9e2032265c44f0995179e36a85e682d305a41b046419796114a305c6431a8d180e23a91708bdf1a5434b8df686032304239849705c20c0442745b581e600b2143c2870512131a119c1730aa6152c3e485b50fca08ca2f3c5e71c01073e2de81ce8bdb1f3c0bd8e768bcf16b45a045e5927a23d425f458f8f161e14049458d8df23ed220fc41f0f8251020cbc1970429147e27b8594880b125c28f4197891a065a152c2a50809153ea5482148a671adc65844c78a66153a1cbc4c7072e4a5214fcf25053e39621ebcc1518520a8c5fa429f8e3a3882018c4b105d2464407c848d046a00c419786eb2102014c14f4031846a123407c919108de0f5c1974001800200c2005c001001515fe00087cc8af700048f142a580020a92007c001001d154e00088528aa30004422454f8002249a2a5c0010dc914ce00088508a630004424452989f217da291c55f0e963bfa28fc4951abd143e97990df03ed14062798667299113fe8408e9882831b340a08a7c89b32f2c3328ffe89af12cc11b848522b220fc70d930724b648a226ac75b276a4eba269c6770cea238486583ca826b122c3bd88130269114e332903e82d305a412e4401907e1efa12ec07d03ed09363a28ef11e920ed4378420985260fba100c1291f0d073e0c9944c826b0fd413f946e801b235c463849506ee0a8c99e40038d4e03ac27e92e08003154c0008639152a154c000864d000612cc9f689b880131d2c28f400784f2175a000c553001a001c0048001026a073c4dc85230b42163a000c0070002154c34c8208839f000c25980010aa61a6411784d309b2135426b93ed243e04d445e8e9f1d2e53f474d4007800e2972006c00714ba00042a986990412001c52e85530d6a000c259800d039e09341008134849b00042a98699092a2a344dc87dd2292290a100ca4d27ea000a0e7c523137204d4a9a8002826b15ec2a9400da7da2a52001c00313e5001e0018007094e003441f8135039e1b0417c89f70e1a4ef44f341cf826a000c006883f0002154c34c822f09b2135c4fc86b5117a1c7c3974135800600342a986030c721aa416889f8801b001c2a986c51c2e1af4003921f1c8a20fc10c903e8013169c2a940078002154c34c822f09b2135c00380090e3e0be435988bc8013001c004883f000e00042a98699045e1b5426c84d509ae22f42a88f111e16152c3344009800627cc2a986b5107e13542988a94800f14cc35480030aa60be416886c50c15000e00085530d3200242c68e9f08a6001c00480010aa61a642c6844d0d6e1b2c4998893048a05bc26984d50a523a5c74d85e50c323ab43fe80028013114c00385b90d5218bc00486c1026a502c00688210fa6073c7b991110261073e13b827b0c450036360800c826b1b042dc86a9103a208c3ec800d88b61184164940710710026006849908a6001c004862f0aa619346c8855300021a6422986c1093212d400385b90d5242cc0da920926b2209c3fb8135078212ec4768893048a05bc2fa85f310260934857856f09a2423c21d8228826b16e435480010aa61a6409a86d711da224c122816f0bea1f7452141358d5228f479689b0801b114c00386a905a22972004c553000211dc23d864d107e1aa44d98f2d147d001e00085530d32001c09a8009089a11dc0064135800e00042a9869908aa1264006c00d0b1900260038009001a154c35b9075000e002400681b5039e18bc2a986b700021a6411784d909aa135ca6784bb11d623b485f88e51126098474d82450e9605bc09a85e70e36089404c80a52269073e0038009001a154c35b80010d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b04a6a82f9177a329c6f88db90c8a1a54a6f47a7a0723ffc3d39034910b1d2495c46238c9a192c5c5429581b2163c196832b05da273c14a809285870b0c311488381fa484a43ec64d0c96190c5db4621907e27021b4c6210d8220fc25388370fde0b44341916d0e8a0be4242836924821ba43bb94e10fc211bc1ea8e448f6b190c5c846f7893a1bda2c9c6a70b251076245841c81031c8c040461b8d32263220bc41726910fae30d83ea8ddb11ec37643e787ce500a349c4870f6913be3188fb689d7192427541d583aa1a4a250c4a109dd21e603685e690ef126483a46038d2a180a438c497092a3562426c497093231e2310c4db0b42188465388511ae22ef435b837f109a12fc3fb88eb11e61b0485f88e9216648140da886f8c5237c2436c64529bd21ae4918a7290d319341fe46218b4218843aec5ad1675188615685a110a235c45de8c3d092e1a648a48f4f1b2e37c4a3486a90ca61d7431048558d3211dc1fe4853855a2d4a428c5a11ba1139e34c8697181d139627384e5098d213635b837f005236e2410c2eb05da15ca40fcbad22ea36b23bac87f001d1dc635b8c9c8d032dd47258b4a87b348a43f787f3020a12cc11b848f01ba26742c7881f06d21aa43bb9305259e0f6419746218b7208dca8794450ee215cc3ce8791022a3ba4a05861d25b9037607480dd1041161e24587db103d15de1bd8ce4849f11d481641a38d86161c0d180e701b6155c095826883471b0c2c381a30aee04ac2ab8620834712240d1824e8c4309b423286811e31187e36185110c3e18843488ee90eea1e720f8c1f104a10de61bc950e8c53194c904432983da1fdc2ea406d80da16b445c8328882f331c95a84170c51212e3ad880487a30f441f1881e85973ffc7f682cb1e551d7e328875e8be71a9c27d85f2909313dc2b1473f8e7e1d821b4cef106d1211e36088270c591f0e40b8785266d1cfe288873f0c511eb6234816d139d095692082548f0f1b0499a406d907e01b212ac2550f390b0e16186248107144c04146158d1a0de2268c239115d10460858b6087b70cb4391832686f31f0c23743258d86076c233406d80da06162d68b2c81f31aa479640f789a23272079c48721c101b603683db0f0e210a072c6c10f0a1e2c513827922c101c60f781e701c901b642188b900da16b4038865b218d01c6036862f00e216b4a6d83db10861e3ca348411064a1b2c49e88f5025243dc3ed84cb0faa1b043568487030a0ed499a84ad01e627142b792cf01f2165c34680f701ca389c03e862c81e70ed421881b501e60de20c2d4db064a1b2c49e88f5126242fc59281850dae2a9a208c237082106161928847164a45d40c244118d8212cc964921f257650547b19491082218544e780bd0d22205c86b418595ca2aa47a78abe80db01b442185ad07b622e4a9a906121ee1f6c2658129218e0614072829101ee13dc051907880db210c03885ad29b60f6c3c790f728d21f1c3db903700da0c943658935127a215c47a880d0f5a12fa036c6c127ea01b49644847892a125c5864845a40645ea3aec5b90fba51a435486c10f0a1e2c2f885f504f244c431186f30eb9210e2d6832890730654a2644cb904e132a419c7df0ed520be2dc862300fe4822415c67324091f1624a84971ab501b62598237090e487ca0a87c500d92086095921e8f931d0431447c587b2474a3c3d0f70fb61f5438d46138d2a31122dfc6ad040514963218c4489971e1c13c43db8b5a2cb40c884cb00e216b458d8acf08e60f6c571941b11da224c85a816f289e0ca21edc5ad00e20644265865307b616e458d8acf1c1a2ae48fd81cd06510f6e2d6807129b6132c2dc81910ca62c6c56782370d861aa4348848f08e64b2429285bf017a2c947f991fb092a0f6c1d6874b0a261fbca6788eb11da049c2c780c3119a184c2fa47bb8c862b42265c5ad00e22b3c59f8b1b1f62224c47684cb29ad1d960b7944e8e6f3ec435b8893126648121bec37d23351c9e3e9871b827e0b02375c64307f9184e3e384d28b7f4b2436185b9046e1a4405e85250966487c7b181e51efe4c4c04a45b5892a45222c8c55110d915063258ca28a4f1a6434a8c3089a3042c6b344c18c4e188c0ef92c289270fdc964440b8d1616421fbc1db0d860fdc8fd43eb8c3220e202bc2e900ad0f6ea6b86d7158d0de61bc84be874f1f3c563433595963ec458a425784ae0cd4293952c866b40ac2a08f2884af407c81185351e4d03e611c942681cb1d94072802c81c334345688abb02ee2c72038c48d0d8201c407c85b90d56334c4b88655145a066c51587bb04ae038438d920b0c4a134428982290e6e10ea194c5a116750c9635b8ae281f301c49eb80f884ab0bb419640f980e21b040c8880304aa1fbc3f982790b1e194482580ad0e4e1ac432d848d046a03e42b4874f013a16d475d42559066196c36081850c4e17043e241918b5a431a04ac2e9012903e607c878f0b2904c624c94d681e70c2424c849f161d01c603882350d8216e435586910b5a42e4718825522c64cd441085a10f9101c603885ad0d82123411a86c7108a03cc33484930d621aec0c8865d0fee1fbc3f986130262163c101882b1086412a0c8c6b1221603841028513032204a4360862d0b7e0c94712939717663dcc7c3840b2a020cd47fb43258d82442c1d393351076) (ReplayFast.packedGroup 6 0x3c5ca6b8c9111d60eb448f4995993654ac6d6498b9b7a32ac6cd8dd503721adc239887692871c8c7df492d9c1a308a391c1bf03763242297c52f055a262c496852f046a168414681a70e4632ac64d871f0d6a261c1c5837f13291c8e35b87231286437c4cb869528fa34ec23a928a932f410424c8dd09287250c85f88eb126225a4a3e92e506fe12fa391cdd50bde1c8c4c3499598da437c63c498b947224b62d0892d194d1eae23989ff10121eac1e2495d895a20ec7648430925b0a342d0852f125a37cc31d86bb02de45cc6e84943a99642544e6492d928614be2d0828d0a5e24b461e869913161ad47ca8933127a224c47a899508ee42d4a07816f130e21a424b840d071633141da8ef512b926562c388509317161c2458ed305be0ed46ea8723097e1af44768df711262304a3487dd22fa42d40b7813507ea0a4c69e4723872233ea2c3c48b1da620fc8ac843324521ddc3fa813701fa161c3919244925b14bc2d7c6c50b420a343068c3d0d3237cc4b48933127a224c47a85af1caa262a306c5a1051a1b1c41f82f90c9a19940d78faf0c1a30640bd8c3e8c1b05dc0bc8d988a5f1684146898d147224b46168c4117be126435a863b0376532c8208f55114242fc336888b124223ac307860d041a10342d687e70a5e4c32496c4ad0b420a344c78f95126224f485f88f5125a532c4c9c40d18b524b67ca89331182224c34c83b50916326c8208451088a0914432816f1ba651a43ee877b07d20fd413f892d19c6349c1c38302931b16844c68c3c931f375430d8caa931b1a642d0828d131a25a449988931caa365a4c6ccab0d6e38346cd498b881a33624c3c64d1f11260e2d68b18930351a43ee877307de0c4c899497f8d521f7490343d3893a1fac1e945af8b5e30b2436c86d1bed25f623984b689031204207497b894e51d4198497982ee505a4bbc1bf037632324b4c6b52051259e1c58c6492bf1ad4434495d891e0ed414983f50fba33520b4c4b302d24b7212ec4b3046e0ba49798399023a437c96e825d06c12566778879d0e923a3a4abc6c509664a6a4aac12f083925367b1894b85d601747874453907e1b1417c88790c760a34229441d851a179a0d3c3b5034e1074773494988fe07d426f83b5086651aa320c6c70c81250e42183318906129c11a883f272e1aec885934b1c8a0cc4920894d0ec611bc8ee93a692834ce44d6440f8d8a12cca0a921f259208dc24291591c8a4c1c20744538d8e114a351c30b0d4524fe89d8ee8927711047da4939a1be0e6418b811b063924a61da87dd12520fd2496d46907c20c6ca34841d286e0c4a494c1a9032a06ac2ab92dc8527121c76982eb095a0ed411b92cf05260a4409b81ab1dd2178c96e4927907e1202491c2ef11f1247e46b8964923311a422f83f0922b0dc41708134922711cc1c1828128de115c1e44911a2fa114a486cb031c962b2a044c1bf0111242e0df87eb0c1d241631d947e91ef11e41c382810cae0c0c061845711ed195e1c3865690eb14c443a48e5823a38a4817400f9252003a44dc09b02a1207e24f9040851b0a34847475d8d2a0ff2146c28d1085176e2dc950e86d311d42398d14851b0da42ed875d051a168440f864d26ae226c23a84731a3e31b468a94df0b361a5469d489b90de12ec47590bf194e1adc8ba8db890df125424c8c90903f1d7414685a126ae34e423a86c10fee136c65386b7093221dc43481b50d2a21ba3aec89b10a10a362d0828d0eb9186e23b86990d6e126430d83fc8b5f39546c5428d8b4224341b485a111360a3408e8e5d103e214447288b511da224c6dc8c3d092a3d3c72a90b502de16846f88d970b721aa426d87dd0b5d239623a8477180122d677988af1a3d207e1b4881f051922be1c584be903f12bc08e907f03d63974174839912210a361b485a111360a344578ca71136168435b881f12161a646168c231802126423a8f64903f24c449e90bf11ea207cab08904915f0da42d0889b09620a341748399091e039445a8e9108de0eac65386b7115e1a646168c231832126447248af921624c449994391126308c72a8d82851b22bc653828d121b1a6461e428d921624cc49e889311ea0a34850956118010a366938c2d08fa27bc72a82451ba6362c0b787dd28d20ed424583f5051a0a5c9d4490b8d6e268a044c0890419226e1b4889b0bb6210a44dc5a1113524261c38fd0920b31b48ba8d1e8e9f1dfc1c5874e914f125476e474f88ea3e8c22888a684c702e4a8741f18d62124411a84b10d821fdc3c38f3d0f320bbc1ad874f0f5207bc13181f092071b048b0937f066e1fcc88948fd82fa05c400548f9895246ea47bd48b04a1239e2a88860834b06940c98117023600b2472c4731ec9186e23b861b2835236625886c1279a20dc3f7879b05d20e6424780e50b1e5232464c40d17a122ee2068c50916f55845fd480188824072072c48f09620e6417492f301ca1a0c01794370ef603a485d882512f60a4c3ea813e81cb12c41cc82e901ca41ac85d80e90526200245ac4b105d210f4262877b005e0392457c4a907320ba43c3879b091e0c7408d8317012a45441dd82948c8b1adc32248ad87464f0a21fc4a70d82121441f8e451442270441b92ab260e10fc8c494e09157126c9dc48a9887e3912453ce4b01aa473a322c6452a95228e35882d09137)) (q (ReplayFast.packedGroup 6 0x395444890bf1c1e1872330c65d106d15ee19b8473096a15d40228499097623ac85f857b0c3b449c8ba8d248af7126423984bb11da23344608d010efe23dc6244337893212d42ba80450a6a15ec3c38793066e126423984bb11e2216430e877f1a8918763d9875b1a01185624889da8af712d42ba8045093211cc25d88ed119a230478b8c4f1a961dfc47b8d068a6b1a7c8a445118a221e721b3c46907720d9a200c2230c3a08b219fc8cd11da093a084c435021101160228df4854b12641188611075a05c42bd880f054a1fa42a5429587320ba414a433787220e2c6654045808a377218ec47b28e508261da848f0fea04dc07e8208862f087c79b42958cc212bc4724109876a5182027c6c509664b62022c535008a555c65984b101920e64174848f09320a5436088d901ca1854027869f299e030c87c9437064e1f0c0099360809f03940648399091e4d5c21d8bf707221d6c84e804f0212240a14ac0c9078e230a064c4b107320ba4247831d02360c5c2009151052a0ad43cd8336808b171c461833f1af611dc0228cb32592487c08381b52332239c4754045878e371406486c1008a507c68048e79a0200346e2433f8b8e4adc4738cb3067e14746d148e78b8e35ec6598477067e466451588ed290a37fa46dc663044d230e9ab8c48910b12b48a792a5110a20ea29ac5c70a6a1d3c6a248a58716230a046c531011914d629a8c488b6f06340ce802c8a6b1ac488586bb21b24e54061816f1a8a368c6ff81c587161dfc4614123a17e4352069c6b121b24e549cb938f1c4903263608499091e35ec6e2837f0dae23ac47688f111de048c1738893117e216442b80c301a6032494c816f038a368c07c8dff1a021d6c15185350b960b643c987e304fe20ec23184651ade0fd20e2ca99038a34021e3ce010dee371219fc49908ee35ec54c8e0106fe1ae425e88eb11da23c447790bf112622fc42c885704c2097c2db9299021a034c00088a505ea34043ad853510be0cfc1e382d890e3351470088711b8922d66a28e131af50a161c8837f19ad07161bf850311e222fc3ad82a3050a0b6201ac03503891df66408d7f1aa63ec487890a08edb3ec468245358eb614d20e2c1c1038a14c4431859f011d131e1f988131d890a160b889c91eba0a140e287e50fd2131a2b6c1c511ce397a173c56d0f2a1df4173876c914f2f9c6278c2b0d7207243f5872b088e21da438d0051c9521b6a0d84bb092e3202297c9530a5e1d82433c5b30c660c8a42fc80d0c0e201a3e8c775030d1dbe709874f1ad91cc661a8be7189e30246268bf7093218cc23a9254882310445c74723968e07245a6470786561bfe148802c8d9f0dfc1ba8b7a8c6b20fc4bd4611892e0eb4367824e83671fac0d943d98fee2572126c4b3020a48a411b9423144e0f64126460d873243e22e3c6d5179116de34f94b28b030e2c1ca8aac8a6b16043d942aba1a60aaa297c48f0f161c64412448d888623e4220440185d212a4398425d8eb654e2106c5690e8215820bac17516ce0e445c4417586fe0dec5b540ed846a123404a409192f23952031c5af00c6022429785a1051a05d4076892d1ba202442d6839115e903b631d86b5055a1c8c106825d080203b43f585350cda0f4c3078c6d124a11d44534535892a537c1fe847518d910061288ee702de3d641058ca9110e1fac48e939084bb18ec4ca8c9a841b36b4648928b22e611d40b785c71a3d05d66de85e71baa0ab424a864d19561adca6f8f650bde11d477380ed1a79018e2d08c3d02ea16bc297828d080202242d08063243e1b14259941503ee4b242f3863b0d6a08dc7ca893d11ea1b5c59593e91a4e143ca48417588021b1425980890b42018ca0a921f051a179c31d86b5046e16bc2978dad18462c8c23b8f9527d224f468f88f50a1e0df46ac40638c6a18340978401011216bc1e085a1051a018c616809102ea0e2c600417584ba0dfc60740918fd606fc31d86b52162261c475866d10bd018e0df863b0d6a3e54498893511ae247444588570fd648849c8925d0c2247343078409041a05d403182cf0e0e14d42db80910fa2254443346358c1a1ad420080890b5e14bc2d0828d1b5a308c23b86991f2a24f447a8869116a0974438460d8b420a346f9445386361dba200c0890a5e168414684010c761c8c229860d132a2f7a306c63b0d323e54a6f893d0dfe326a229cdad1846186c6484401931e3102044c5af0a5e168414686c7107e45f4044840112f6193433281f50bce1c8c7e540898b5e20fc8be85a1051a515c306848124521f8c229886d0d6a18ec4b481bf126224d448e888b0c6a2cf40448cf890db0a3441f860d090225545a044538b420a3441f860d090214bc6de8c2316461ad431d93e908a6347a306c5af107e45f4a2b852f0b420a3436381f50c1a21b431d87230cca3f2a436c86d19551836a2b8dbd184636ec648896902f241044998445166d16be14685af0c1a179c29785a111b624b44c183ad123e3742496c5ad1645236e2f38401107e07d44a1460d8a5e1684146892d131a1b14306486f91b643ca2d7c86f055a16ba496cdf30d6a18ec4968d831832362c4c5c49510a924b635a892d075a262c48fc4950a06247c475498b9c1a30b2437c98d06621684297828d131618ec391886f1b0632144cac3d30cda537a437c99510de) (q (ReplayFast.packedGroup 6 0x8ce3ec876a84071ab43c387f70f321e6c11983b501fa080c3ab87890e3508ce6248499071650844768893179228ac091cda31f6237fa007c05b096a011446c9319001e312424c838b046650844758dc5024635ea119c25909320e2ca1088ed11de215c47888bf11d637146bd8bc901f237fc34e8893048a05cc0bf88c7217e173454c810f0aa608cc12f867508060ecc680875b11560a8c3ca879705b20a0c2a542338d3a224c122817f118e2a64680875b11560a8c2e587950f2e0b641ff82830465096624c8231071612dc47590bf04b2098433a8da31b8a18446bd425989320e2c25b88ed119a224c47588d704621ab45e48a991b4617347d88dc51bfe0eb432a85b903c205bc0be85f50f8e52246bd8289021e184440882a483c32334449824504820f241e6866f05fe0bdc1e2400f80b6236498c8c49001e14745e4400f89320e2ca1088eb118e42fc3c387930fee1b0412c800f04b647840da8b9524161df2007c49907165084476889311d6231c3c387930fee0fe436085fd0462096425a8bc9145607843be82e106860434087895d04e60eac47086750cde203c1d08877048a091c776815b01a21ce400787ec88d71f54384813f229e1de415a80fc878f085c09f405b84b2236402d83c7114d117e13090bf11d64f2a0ffc7672025063638986ad0f321e6c32e813f03fe02a42dd91cb105a01342fc846b0b15048e170812280b7063425a804511b24c6402d848b09320e2c25b88eb217e117c16e825f036a2f2482f89bb0fb61c2222fc8eb217e12645e4843508ba06d422f445d876a122c2569435283200444b7405b85ba12641c588d9263212dc97e849900b60e2c46c9319096e23ac85f873111de215c47888bf0c3a368c700810708ba06d425a8045095a1ab41c58d010eb60a0442f82d90f8e0a84267843111ee207230ec4990716236498c84b711d642fc39881070c3a368a398ced91c01187624c838b11b24c6425b88ef10ae23c445f84b5008a016c30e8e008e131ab432e8779026d18760da84ad07163124433861d1a021d6c140885f05b21f1c150804d220210c43c4870a8df71d4c37d95048c3b1ab43fa865d11ee1de441287c70152217c3ad8d0485372dcc14d910480b7368c46c838b09324c6425b88eb217e016c22fc25f05bb1ae4700405b91b20e2c24c9319096e23ac85f8e011db212d446c838b09324c6425b805b036a17340328a99085a380422e88f1117e12b40c6812f08be05f400088611a021d6c14082d905ba0a8404784310c7a48e222fc3a11a021d6c7a893311f55016e25a804511b20e2c24c9319096e10b447688931f6223c445f88eb217e1ab40978e011bfe1ae476c871304be01940e1845f02fa2a642e6853110c60e8414d8d010eb60a04836805b05b917360868d7a88bf12641c584b711da2334460845f1a0110b646c8c48831b126446c9319031a17349e58259114e05bc24c88eb11da42fc44988e7048a097c34e86f9034210b22e6c18d11b212641c59319096e23ac85f860702de23b444988e704be12d421d85cd05020a6614c8fd28c0f36247678da88b9b341c0e48ce088bf244ca3c93ae885b371c37b8e02831b12649e585cd11b24c640b784b5008a063424588ed112623ac85f849911ce098412f845f020e0a6430381b511e222fc22e84ad04b210b410f821b0c3a307c12080c3029d18760da810708ba12b41c5861d08620a843848d008c3b1fd447b84191cda133c4d68711207e341c3198d04885b05bc98c91db08564e0c15087e3085a240c1c584b50e623ec43848d048c0f12d45cf8b730502110c7e945cd831a122c22f84b5008a12645e48da32796126470086b911d642fc12f8261020e23bc42b838b096a181c3f193551bfe10b404c83a102a910b60c7812701d64afa0c6c4992796236425a804502de126498c88eb11da42fc44988e704be06d42168bc9095a1ab40d0818d086a5064952874d0fe2197447b85c31046080c414856f215d10b646c9319096a011447688cd11de215c47590bf093205bc44988e704c2097c2e6861d0532368c466816f04b21db4002842d043e34041408fd90ffe4eba216c005036a3f4c21682810c12341a3b6c8cd11261ab43f187f50cba23dc3bc88250f8e02a41e7873105021db230ec8cd02de1ab45cf861d104a1f1c9d78b728b9b368c5e48e0102de0e2c25a85cd0c0f00140da86090c0e10b410f83a11ffd10b680785eb0859173635684b50cba23dc41287c71c024ebc42f85cd08320e841c28cd68b9b173480a4903983e4bc46d348f78f061e2409b48e78cd61ae41228c4e91cb325c92e8cb891b31244497876e918711bc1ad84308edf02fc6fa472b8f1216fa30ec8cd11821dec4898b728b3f0b841278cc328dd0cde876897c83e322d462440bf9a8a02fc3a78c49055a32ca05fc4b50aea011405f83371a8a1d3c6d18c4908ea4a2c24c93cb1c0223bc445859b1b8a37fc0dc81f0888f111c39541f18c924e0205fc337096a15d402280bf0b3e35142ba874f1b4607c4624459f9a8a15ee24c93cb0abf23ac85f89cd1c0102fe24c8575096a35143b78da308ea1dfc1c593cb251623c442c859f1c021e1c3c987b30ea637ac62487f70f0e122c25682350d62069c79e85070eee1e7417987490e8e02fc3d486170abd0cde25a8575008a0cdc24c857b0d3e) (ReplayFast.packedGroup 6 0x1ab46ee911505a21bf43e382f716ca2f9c64b81770dda223447242f78d5a0b446e2952b1c010a666d180d50d5a003c23c82991bba20fc9df86fd0ef61f1c17b8b6518c605dc1c38281079e234446988c510b60c0c4f782e1196e081c64042f78d5a1bf43e3883f277e1dec1688bc902ee11e47008d01070e0a041e788cb11a242fc46289cd08a20c0a14cc0d5051244546244289801e377206ac00f0b8e03546978d3f18ea346c1988c09224e1a7c72a8891217e45d469294d51a9606ec31f809081ab171c00782891b4603546ee883f094e32cc6fa869f10e23714360849d03724f441aa40d59b4612b40078ddd29aa121441f933905320e6c06a8dfb19fa219c8368df91fd6503206ac77f1c96035444b8d01118a195a14cc8b51be90a260078c490c6a377213ac4951ec9081e17b87030f061e243e9813f0515003e6a282992aae003a05fd221017e081a0f0c56f015102fe24a896508ae09d2007c76f053212cc36280bf1ac2003c46c81e1051231247a7833d091608dc08a81191bfe51a48a3915d0b120c0465d433d89661b1411b92dd03d60794075833d228e15c4180826e867b35847a78dfe85bf1f74a1842899ac20e2c98c86ad096e23bc42b888b11da230447588d7091600f416f8289243d0c0635687dd035213f496f4289891600f4259823703fa3c3c6b08f4f071612dc4778857111623b446088eb11ae122c356828928d21e0c179846f075638046b089651b890a266b08dc71afe0a2470142df9ac2305c6158c4f05130b8413a9221040f1f1ca6241e18ede1ab405f8299001e236498c842d0512368c1c5921f036a358425b88ed1126503c11788ef111608dc0bb954903c2081c317864f075a02146db8dc709e6187c2b04289845e35841c584b711da0a246e484cf1b510a2614481bf1b890a266b0838b096e23ac46b830084eb49744b2816f075604d205fc2992aae02fa0dec6ad298a16fc3ed879b049502fe14c86c5017e23640078df507164c640de8283097e122c35686c5046e3cf48ae8691243e07b40f185c30e2651a43c1809311ee3ba43a384ab12a61f740f480eb036a0b7c01e83b5096a23b447788c1111604d40b785dd0bbe081c2c98275074233c46f7427591de222c47688c10d5a1b1411b848b1e7a457434882df007a0ed40da81e30b8651a409a816f263906f662481bd092e35ea0dec38b096e06f41948288837b368c1c584b711da23bc44588cd11d6231c11783f902ee0cf40f080c701a2115c13a83af1c0205dc0de83ff8c7e5522157c20d015106f61c581b5037a4b742988553020e22cc6bd91e127360d043cb857f275e0aba14cc00f11b202fc1ff84030531133e0bb83ad03c10a660fe84b5053237d412c846b8df207d449d4299989207f425a843d1a02368c0bb828105323e62201c3ff001e236405f84a903fa0e2c98c840309160ed42358259099e2f9c65c86bd0c7e12fc65b891111da23bca3487dd0e262304445877b0f0623dc10b809318c60ad416987a91e7a06d416f820b02de04d2267c2590af511ae6218cad09321af494584b71bf237ec47894690f0e21643bd87930f661d6c67e440399664c641c594af1892100c3fb8da3093212dc47590bf11da12a40fe84b502ee14ac0f0866b0756097c0da93dc88074c641c584990abe12da1ffc00f11b24c641ff846b196635841c584b711da230444988eb217e31242678dc528d245f40dc91750cd619d41228d7b02de100c260c3ab122911ae6b094af0716368c2358be71902325c295866f0c2111ae6b0838b12fa23ac85f8c490a5619ac8ba8dc487ff003c46c838b263202fc1ff886d11e2216423587871bea1304267c38b18921af46ff44c18f2651a43ee877b286254143d9446b99664a2c70043ff801e23646d184ad295e0e2c98c83ff0d821fdc43688eb11da42fc624817729421af43358cb30716126412f8dff03c206d42dc83ab086218b4314912e87ff2364007931907fe32cc78b8e0087ff322c9458da884ef122c13b8823140a453a1e4c6ad086a0f161da9207091612c43ed846a87673c349bb831c860338046e293791b4506ce25688c7123a0d0c15084271aea453a046c05f0119003e00781b32aae32ca17bce6d0e061c443ec879b05150a9636287830f1223dc1259229027e204c10b41b383662f24a9a800f196506ce00784b5008a0e2c46c931903662f241528d6105ee4b24083942111d6231c6b08d7b07160b841a08dc505ff0a8c68042f79ac232e464b87eb05ee32947b78cb70c6627fc3ad8c6285ef18f451d42a58d5a122c1c593191d1210d495b8be7190232e465b82e10d3a16cc319824f11da224c4608917048a091c0b780c320be18043e3827f0b9e51bc271877b0b321a3c8ae8f3c85371e0c1794283a4ea1bd20d9c00f050632cc90f81b51b460e2c70081b31b890a26476889302450a0e5e4800f256e32ca120c5950b2e13f42b8802c8407224ca6982410cde0c0202dd4310981003e02d84b5008a2364007820304b309643c187890e3609e43ea86f284b31ab4a628e6d0b7e1f6c3cd82c084074c64101849904620e2c25a84b711d623b485f889318920a0c09186c10caa16e4144816f048a19ac12f81b504b10a262dc86ad0bea17cc39342838d5a2eac5cf843d0dde0eb414d8bcd03c21f6427d816f128d096690587ef0e36)))) (q (q (ReplayFast.packedGroup 6 0x20840b5414d801e093401240e59ada305c6bf8d611e9d00ee6d98d61047d00960128621001d009606e814d004a01140fe800f01ca11aa012c04503fa0534220901d008a07f40a6844103ce03741e0800f05ea075c7fc81610b8a1f74a3490190f0a1e2c18d832104f23f4c7a98005007600920b0c3b1008a05340b08ca117ce32dc8a08f4e83cf07d42c64161808a07f41d8814d0882075c7fc80dd001e123c11c901502c2079c124831907e620542be8e95201909267a984c70b064d120b0c1fd02de21140b08fb5228206e411fcc2b1e9e371a11cc14d01ba01140fe800f10260c6c11c823f07e505865338dd71ada36cc0b08de0847f21147da4239829a01140dc8dc4829b037400789390a9a05320f7c48f0fba51a41f7877b005e0c4a0ebc28503ad079e1248c4283af35b41bd8cea829b03741da8045001e123c25683b1029a508c8be91771892059ca4d92cf051604dc93a8f49138a47cc39e827710460f441879193047e318a0b3c6830d121984537414d808a07f425680dd076a003c2478239054211b417581670fba51a40eb83150626085c1fa858f0352065401682b90f5207bc71b80b10299059e02283b11892059c12e8ca082cf011406e84ad001e0ec411c82a108da0bac1768c49076a059c11f86c10fee20c43d481ef03ce0364383423f83fa096c332811102f209a47ff4167801e2084175846d008a07f462480dd091e0c541898817102608fc1fa950f02ce00440239452854312b4007805d005e1dec2628e9084bb09746404269850a378211cc045001e0db41d880dd189208e418794691bfe1af46ee423f83fa380412d866505ba04440dd81791eae378411f88768473003c06e84ad008a017434186891d2214bc750950504721f74a348eab03ae099e3fe80048473017434484ad0d0614bc7508239091e099c3fb80050ffa3aac40983e3065e052c74a80d90a26158a124cdd7109a0922133c1fd0cca044474e425b9c024754742849f1ad905a67e391e6822307f412d40dd801e18846ee82670762044406e8da304ce12c4007839905d205a408e92dd06c206d415089c882d30eb424a826709620114007839905d2535c134943911d50376007839905d201140fe848f1b1230ac6df869f0a6a113c8a087f9046e047402b827f02d2037419341118192003a033c06710ea0442134ccad0a6a2f9a133cddd1bea01141d88267182e354c34f82852941099e6d18497008a14d41dd425d996e125c7a742499e9e37e2067c1fd035e0cf47cc80cf183d089e124816f03f3089c11180a50cc5048e195832d05221194175818904d6099c34281190b6e1eb2022c0450246003c45c883f1bb9011600786210089048e091825d075e0eec23b8bc9001e4b2490f81d10aae027ca9a848f0f1e03c43068d6121ee1f1c0fc946905220674195805906da13dc25c950511de215c40684dd0c7a191c70141f9a43e0744362800f09665054a9a848f0f1e03c430686ad21ee08dc98992cf03f20bfc9f941f98f3a24fa0b6c1890cfe19f4135826908c604642ab81f902d9048e12e83af196610b45e4800f091e03c43c7860d1af6003c45c848f01e21e3c30690f70f8e048ca3487db1b8a1bdc8508e0111e223bc6ff82f71a02418426588bf10ae0dfc3ad919705b2191c13f8deb065e1c744e784f720c9048e23b800f091e03c43c790f70f8e450421386c11b8a428447588ed1b4642fc44988cd075a134c12f8123036a07360e6920a885b4f1c624425d84ba4adc5e4425d801e09741d790f7001e03245e484038f0e1474515840284bb0eec12e83ae881313cc832425d9966003c06490f70f8e2f242168d8108123a246bf825d19ad10266c082dd08ee1df4436840910ed10b600790f70f8e109c7448e011bfe340412ec63304ba1032213c2dd08ee38046d18867233221dc6ff840991de215c37d885e88074fcc982879c879f142483b43bb98920ec69ab800e875f12d40224355822e4fea0c7c3bb031e4daa19ec1af29063e6217fc0eb04810b9e052865f04590a26324867a81ab06043e793691e19014e1d08152803b014c0238f3519d5003e007801d01aa34bc15380d5003a003c69782372aae103c96493f5087d035600e8289054e0a2406a82e700390bde17f8d7a85cf08dcaab840f0b0e10fc96442c1904e52fc09f42a789ae4b2200ecd4501aa007472d828885331a741da860107de05bc3e385d281ab03549d0828880b719542dc82330d820b0438d87ef0fa6016a0f8c65f1d9903561448485066220fc2538da303e2340499c91670eb60a047ed87892819007600780d5003a34bc63a8b850c6a20fc2538c0922fa35240bc82991a4a12740dc84c31a961b0441b87e31d790a6641f917d0c6a2e1463a843329aa19946a589490c7e06ec7e4401d99660354144883f22fa18d400e85c7189211f46e291b31bfd07c60f88df484b718fc36641618c921a6c0dc849d1eaa082c14c8673110e22243f287e9217e0b9c48b825b0ba20434087816109c90a66324869b037212747aa820b0ce6221c444888f217e235c173891712c6096c20384090ba24fdc086810f07620a9c272401d81aa122c1da8289086618d4a6a897f015e25241cd8427139617fc00e8011287503566a280d50d5a003c14c82f71b1e322c5cf8d8905a21bf46d486070f8e228442b922085ef) (ReplayFast.packedGroup 6 0x23ac46b8c47184a02fc6014135802e08fc5a9823f04d2005c25a825506fe122c01e86ad0966125c11b84bf11d623b447788f31182222c47480e7188a481433a8677180611d417088e1075611bc90f915d036a07940f5820b01d605bc09a859681cf122c36284b3046e1f74a348713228e096ca18816d0f0615c40d483eb04f2039a147c64d0c722d5a11fc23f00c60a3414782a10d6a0a12147c063051a18e4142c5a1178108fe24b82850f5e0a3c3c7946905421ad411f8f4f1bf90a8624b8238851f0a14245803d0f5e11dc117849710aa19d435a823f1a863d3c1bf84bb05c237f452288eb11da2384a34816f11821302142c48b007a1ab423b8699045e1b142598497096a08dc12a828510aa19d4a6784bb018623ac4768893118242d40b7825b051e0dc417088e1075611bc09a93da851f2dfc7a78d4084b71ab412d428588ee1a6425a864d0c961b3c25f88ed1126091c061826f8c5e1ccc5da87dd0b2509a60d1862f0c9a190c0b68b5484bb18e43218c4a84ab43dc3ee805d0fb6122c01e86c5096607b4265844104aa3ba202ec78f055a487c02e906484ab03c43c790f7091608dc762807105220cec12a82eb0e8e039a12dc7dd28d216e42c58946849b04642ab80eb0a3d09268b88f1f0c6d08fe35a8bc683db12cc72e87870fee07b42f1416d8d8a08dc8a385710ade16e441982790bae20bc75281a9000504ae0a488f281cf09bc095862d0b82155a06dd0d92756039c06d816c80cf0d0c1a2827300cd039607281618b5a2c42072c1611636058407281e7855a306a072c47701ca0df443c88f30c7223a450941618b5a058411f8161096a0e941b793d70916125c0f381ff0cea19dc35a85e7159e2c1c0ed851d259211dc52282e11f46093c592810702de2cec47588ed007a231c47088c1068a0d041d581350f420fec7e241e78c8607bc07c8b3e82c3058425a836f074a122c11b81e71ffe12cc3628957243e4b247b18ed3017a3c3c30b86ad0519079e3db907103ce0a3211fc06d0bce1ad49eb94db092e07bc365893d11ea0ddc1bf806d0bce1ad406e8ac084730dfc06e41ffa9b603748b88475158507be31c85e682c301b411b816083cf122c11b84b30d8a487c4ab92c91ec63b4c05e91471e1d075e23a8b4883571a544c341638d8e2ee4333903e82c312cc362814d929a487a0a4c8e909dd039634c88991a2d037634c8cf6807708dc259810524524b2401d921e812f0eb424d8096819f421c46f949481430eb424d845881371a9c29e40478b2a424c27d8548808b009479f4011802a00440fd403ba60e2402012c5370a8615147a0401d8142026c016400f801e0074a97800f008e4d5c00e848f01e21e3c30690f7008a033c195802528d20a4c1f181d70076251484640cf808e1b14259800f003a4d5c11b878f0d5a03c487b804503fa0bd4097921f0a5e0094a3492c9282a04540a4906500ba01c422083e3255a06ac0f684f70cca044428c95051fda42b484490a91e8e1c3c8d840719d8a1a8c3d1405d82c646e2023c00f091e0074078878f0c1a43dc01281d700ba011c1958ebf1ff1017602281fd001e0074078878f004a123c30681d728d21ab402e844100e21b7401d8fe927763bf40a74071808a07f4007801d01e21e3c012805d0882123c30681d728d224bc01d946d05763fa202ec04503fa003c00e80f10f1e009487b87db0faa51a41e0848f0c1a15d417a812f076a12b402e83e507c60cbc23682ed05d638d409b80710f521d247048787019d01c6007801d01e21e3c247832f05d6183487b8575008a07f417a812f069e033c3c3807124e2419427b95050cd22eec81a40cf83fa19940888fd9206e3d5c7ce8f81007e1c3c0599183051d0176247860d019e1a8c748805c819f12b42479303065e0bb41048885254a4b4436092f6804b01140fe8443001e00743c78045091e24bc06784092a0a07fa00ec00f091e03740128237003a0ba41cc89e1023a12bc02b908109e20d8497980e901b21d2403e858f08ce0aac33e94c4803b009400789270039011e0748ef6803b00740a680dc803b01140fe800f004a4d5c06e81d7003a011c2208945211a00ec3ee804503fa075c0238441003a0094259800f26ae2514846803b01ba07bc1db81610522156a01dc0e500760a8c9638ceb0d7a34120b0c04503fa0094023801d08821b14259800f01ba123c37283ef248a1344937941501b1011e00e80250d8a12cc11b80dd001e123c1da8ed305264b3c175804707ea204c3ed832b026e03a441881ab0f51011e00780dd004a0a4c00e8047065603a415e4047801e123c06e802505263b4c17589290d8a08dc90f93f505061f0c0f185c2803b009402281fd001e03740b0801d0fba51a422981a905790076012823f02c2251402281fd0882487c36284b3001e4d5c11b80dd01ca00ec24d8239102a14bc00e830b0f4500760fe84c722f6007402381e6847f051c9644239804a487c259823701ba003c11c82910616526c1db855a8473009436284b3008a07f4007935701ba123c99d83ef07e606b402380e90d26205c297801d03cf3cd45fb8f4f1a090586012921f0d8a12cc007823701ba01140fe848f076a3b4c14981e303da07a4967830d05d60c3c4e789290cca04440b083f507de3f7402392ad08363ba43ce8953059a3cdc67e4161902a)) (q (ReplayFast.packedGroup 6 0x15545c941e782c2022463d864d0d8e445423f86ad107e54bc168917d22ce25243328fcb037606e46af817591ee272a0b0c16102e9068e0dd864d13290586a9784a7107e07aa027c00d02c2013c0bac06302a716845c6404f809e14e487b801f0f8e005c0a981a316ba2d2c0ba8e068347068c35b861b18262fac34a8391130d068e63e8bd518a60e4435e4153803e35a466787711db61d6c4b0410588ea0e2c082404f8742013a09ac475020b1a548f5404f809e51a43bd8783005e55040828b8f18f6186c6084105891631dc5c48c0d0c9a1a64a6f8d551e7a13a477c8152809f0414027813482d70e2c5fc404f803e31ec6bb86b71db624f447a804f0c3604da09acc77171235a409a86b710d504deab08bf8826b2e246858d6913de3032082c48b2a76359c63d8d77171e1a5424c86b714e6410449e813511ea041209ac931127a42fc47a9237216600f40da812c820b5584688404faac22dd201ed5611a11007e32687b4801b00f4082800d003e04d40278d4c826b359c2529103073a0a9a082c01f001a00f46a88e5b161e04142d18d64820b0d4c091403d803e003401e8135020a01c209ac3531acd00f600f8135007a16846a7403d86a600f2091c5ad161d01c62d08d64803f003400f80711b1a013e41f804e820b0a3441f848081b315aca9f4071803e2e6c031801f0d8a003417d8d8c803f003400f80711cb60362073c00925263ba206cd21f259204540c4809f09661b14a0a85b703a22a944a293ed01ce121c06c829120f20414263932900ba04dc80384f901c9039e90f92c9022a062404f84b30d8a50542db8aa5128a4fb411b80e7091611bc091932900ba0f741ea8137200e14a407241379e6e3392091caa5128a0e8409140e7a5921b142598ef9260e42dc7744071803e396c01ec00d0309007e0068135007a249c00f405d8d8a12cc92481e71dd1007e5d7803d01ce487c36284b3046e1b1c3268063055a43dc356878f01e21f6c3ee816b1c4219942b7805d00e20ed41498137065620c400f824c80e300f4073806321ee1f74078805d055a01c2073c6c5051a0bec124403d81ce103c01e8bae81cf00f4362828d05f62eba01ec03d00c64b2408a921f0d8a12cc11b81a30916039ca34829b1e79068e01e80632592045490f86c5096608dc24586ad01ce0ed414181e325f25012073c6ad0916505411b8fc71c76457465d403d807a0d4c146403d851a068c07384b322a630bc694803d1bb1093679b8bed1fde339a124c255051901c6363866522a612cc03190f70f8e1e3c11b8441185e01c4124893510ae095c1268cda84af0dec84d424da44233a2091cce506f6048a124cf951bb505363458248826b04d436284b3046e22b4036814c84931a9c28085f8847f18bc80b8bb883d711fca1e41e992b21ddc25041e792a6499a09ac00d0d8a12cc11b92c9243e50544ab8f63292204d405e83a506de122c79e81f7051a451c356915328e104162598237020a48a4778874505da13fa09ac06d1295048e67293e11b5d039631c93a48103347432193e8807b11f44f794ed112606d4499826b0d6629ca006c00d1aa200340409535055a306c24b803c8103020400681e68103125c0068081051a16bc5ce80db86fe1ad431c80dc8103003423b8699092e02045cd895f1b410206006849717363d3c1bf8d9f0b4e29143b28d92807b368435a80138c722152003c4fd09f6001a006c0e5001a00f400980db1821004e01e801300c60ab45a5403d80261a640408aa52a6a048c49e88f50079048ea148d78810308f4146806303ca2e4c5c68a13126624d449e889310ae23d434090b50dae121c0b78b87076a0a4c1fa87c7232e2d9a009c013154a1b1c35684b30d8a54d4964921f128a04540e88189013e0204091878f052214bc1268f1f0a7e198c3688cd0824704d40094081a43e1b1425987dd1ede24ac27e853f04321d9c14f825719a1004e00b8c110d3211dc09181e503d624cc49e889311ea091c85a86d7018605bc00980810f1e07a41498515065507a60f48b8681031ab424586c5046e08fc1418f3d243e45740f194048027122c25982370fba51a487b8783047e0ed479e83f505e6004c040423f915e34220f2c64d0c722e4a091c1ed01ce048c44981e5216907a611f8f95126624f444988f503d242d211fc4051e9e35f20f5ca131af107a60bc86d71ab907965358b8e824723b401ec6d71ab50036072803d01b6048c006816d8b4230f2006c03d2592487c0da8107256e54d424b869908ee12ec47588f311d250a46e1800d19fd048e01e921f259204540c4809f0d8a12cc0e886c7256e251406d95350d5a048c0d4816d0f1e0a44a34824d0a5e198c79b8bf0835318e4325825d1ede30ea091c03d243e074436284b3282a03ac35692c9022a062404f848b256e2514a9a84970d3211dc0b6878f052251a4091824d0a5e0db478f8edf049105b601e8135a43e074436284b3282a03ac96481150312027c25a83a102ad00f611f803d00c60ab405fc5a116a100f611f8017026a0a3c5a98017007a1e3c87b94690f8e0dfc25f8c4511da419434a891709c64d1c4c3403d891600f435680170d8a12cc11b837f097e23bc44580bf076a3cf4141921f22ba06d40f481e30d22082c07585c302de165c18087dd01020fd205fc4bf11de215c44588ed1182) (q (ReplayFast.packedGroup 6 0x96e35a8b5f168e095e24b8012837f1ad431d81bf12ee0a845ec4135874204d20d3c5a1177d04d600682490bfa095c01e825b0d8e04d40d3826900c61b3c26c4269891617f40d38bcb2a7609a4367826b0d2a2f12135c5fd17961ad4365893d11ea12fc5d7426982de09a209ac00d049217f412b848b007a07d409a80630d9e52742d08ba2826b17f40fa86c71c6254ec5e5866502de09a43678fc303922e845d3813516f109a624f86b503763d5212bc36f04ad096e35a85fd02a6095c1348bcb04b6005c0314269aa8251a477380630ef6030c5af8c5916b5096e5af8b5b16c6125c30142578d8e0e9471884d88493000472d80010492095641f917d0c8109363258d348493000472d80010aaa0a32113d11b05850706321864b1bc904b63218b088257190c63840678d321a545f1403588ee291425e816f09b623ac05290bf0d7e08a2000c03d0256003409680670002376c1bf849f0d6e00d40e086990c3611dc52284bd11d623b485f889304c242cca59810d021e056c01c82270b8a061c43d8a910aa1089e3218dfc83830a3c0d485a1188100d66ed837f093e1adc06e8c468003019c006803d025604b4000803d038200d414680f90b421cba01ac28d01f20dfc24f86b701ba00d462241c1807a07041bf849f0d6e071c34c861b08ee291425e85a711d623b485f889304c242cca59810d021e056c061803904de03e432181e595161f420e3c52501f219345a941c186fe127c35b80dd006a311416f81b98b4e30e201ac37f0371000601e8067001a04ac096800102fe00f414680f90a4e1adc3658937117e127ca12810d061207f40978dd114b214746d78ce50eb60dec15182d9006a0b6a000cc2f000205fe21780f90e6900062bb80011bb20b7c047c5a71b95000634c8a590d6e1b2c49a88571266224c24f9425021a0c24032812f038e2ebc28e8daf038207940bf80010aa6218448785a71b96023c285865b014a3d0c88d8f3b054633920f2c24508fa34a487b87c7232e33920e3c6c10d321adc3658933112624c4463849f061206d443294df089236bc1da83d880cf00340338cb082c305bca264067801a00f4095812d038e058407c81e500ce079e2d08ca680cf0dfc03390f70f8e12fc4778857232e3172033c161025e03e403381e58c8632ba033c15301f2122c24b84bf11d623b447788f3118e224c460885711d232bc5f08c6f0d2a3b6c1178477148a52cc170867502de00e40b980c711c2019c1d587a10f4a51bc209880c838f003464e4161851a071c29c8c9d06fe05820e3c28d02a632740b082df0357169c651416197c232bc35e8b60825b058409693d71bb606ac031828483574f5caa086b706fe06aa0dcc5e51db506ae5e381ab1bf905d616b9046825b12249eb828d2a7605d41bf828d0b36127c35b8733097e23ac47990bf11d2097c76d81b5178a04b450e8dc082eb166c8a9859b0d6e05d44988edb1bb105d6146849f0d6e42fc12f8baf036a06e40968dae82c332c49eb80170519054e1bf837518d504ae006803d0256179c036836f02a6179c07c85ad165a2cfc24f86950c861adc036917108ea2c1a0a9c00d024504ae2f3806d06de1074095816102a6127c35b806d0b5a1edc0ff8b2c82c30b7c0c841538bce01b41b781530b5a2b920a9c5ad157e2b7435e8aa8825738c409585ad167d04ae091849f0d6e179c20e86ad1d7238c434a85ad0f6e0c2476d81b5126204b485f8ab9165a287459241238b5a2b8a06cc4770d3201c624c86b70dd500f66a8801f803e396c0b0803d0c7235e201ec00d003e05840ba801f02461adc0388499007a4f5c27386cb127a23d4206885517d500f624c93d70d6e15d401e80d901e243dc3ea87db0a7212649eb86b702560ed421a84ad02a61a6406e8a7706da06d4a1b92a50fea38d20a9cc1317d613bc09bd16f081904ae0f3815322de284a06cc855182900f624c93d70d6e036401e86b727ae126406c86c7086a3a24095869908ee284c06e889d14ee24cc1c581b5038e070c4498a1b044e42d401c8b7d01661642095c1370256304a01ec03d11d623cc85f88e91d9e284c60540d9982a34441c580dc80e3007c09193d71ad6303434c8a13126224cc49a90bf1126230448b88571d9e355421a8e891ad216cc06c81e500e107ae44985830af2091c22688e283cb1ab487b878f01e21f1c66785cf0eb6138c40285990fc61a1c44240d9803e35547448d69095a10d41da8c0d0d32122c685807108fa534c35682450532030c0b7827f20be4f4c3e387d50b9e138c06c836d05fa00bc97c859910261e0c13b828a81b31ab435b823103ca114422a830301b222f20f2c16f061206d422e4123803e048c0f293d70d6e139c365893d11ea10340f5814115d5079624c86b703ca07ac0a080dd07222baa0f5c5ad1589079e60984c3181507967b4801e833307241e940b7886a0ed424582350332094479e83ed28ee02dc188417598ee31fc31c93d717aa284c49e88f5081a314a0b0c00d18f6007c0b080f90e75058635b93d71ace304424c885482a7103466686d717d500f601e86d7026d013e23a875c803f007c6a8403d807a355200fc00d009e079c0b0863502a605d4311801f05be07920bacb4b001a013c23f81eb170e20fca9794d522fa459c4a4817483d71a640068b5d0d6e1b2c49890bf1d9e) (ReplayFast.packedGroup 6 0x3cc018864d03ea19940d68e9d091a47a2020cc2104b63472013c4bf11e623a4a144017834e0f0400d80170082058c0138767208e010c317887d24c21a9c0df85b900e617847998fe525da01aa039ceb5059e0b5480e8ff71fca0d341374027802e01040b180430c5e21f40df85b9106602c43b39261015601cc01340b18082010c00b900b1e661d9c0ba92608087005c02086c722fa1efa020c01722fa005c02083c10036010c320839b22ee2002021c0410782006c0608125008618bc39985bd1071010e00b900b207e010c2ae87b1208d010e1e0801b0082055400b903f01820494099900b0a423ad4363880122ee19942e286a709e616f40ca90270bf2010c80e4093841a15a43b087190e2e3b3200bc04100de0f0400d80172a82037c25483b52a36122ca3487dd0e260964030878311ee0b0494b916101261a1434382b5047e1ea40da84df053a0fd40b791d9016201fc1b2875106da1d9c8bc80c3022e051c34c814b185e45cc0eb8876829730cc7ac8b56828f1b2c1848933126a111424c8893111609146198905169d045e08b81458d322f8208bc6cb126624f444988f5048612fc5ed40df802e0f0400d8041018201bc36380df0962122ca3487dd0e2609643c182c103ea4bd408b844112fe11a41dc8093028a199c495802d02364e120a2c0c1028a046c0a3830100590516060801d06d6053c15b80ea822f01bc0fa92f50782006c06086c7024a199c3b384410ed1037e00b83c100360104060806f0d8e0e6c10281f525ea04945dc86670ece051481a87df20f6099c81d40c185de045c2b880df018105161cd84b103ea4bd40fb8355024a199c3b387a6824b00740aa8157023603aa053c11b06cd018635a8532802f005c1028bca802f1b1c020806f0782006c10286651d3a029c24580790e12005c01fc3b50952122c8d688f9056a0d6c0ac824b0d0a220a00bc48b00f21c2474e83b5095246b435683f9002e0ccc1e087a91fda137c14e917b1fb23e741fa803f10261f540de9037027e1a1c38780611e56165c0a5814506c9018603082c711620aa2053c205107e110436386652021009e8c99327004d01e637386e90e550106020917d04d20ea402094690f061dec24587130fba0f0400d84b100de00bc03c88f71e7a4a5c16082ef01260ad43d490f506c901e6020826909161c4c3ee94690782006c258806f088225fc1b3814d00f248c40538125053a47bc8d34269aa7a0102102c3c104b2006a099c4a3099901062ba83c1003612c410281330c82064492886c10a420d2c1a88799106e3fdc164870509ea409c0208733207d01062fe8eb50c3240cc8df8907223239242768fe500820f741f38fac840b04cc41f83a882670f0400d813304b22f2a099c133040a1abc75c806f0782006c36393c304b2199426c826b04d20acc1f08fed1fb20b148d3426b95fe179c0fa8fb9037607242c08ba082670f0400d84b100de1b1c141848b2786096422086650bce13641da8e9d027a2bfc2378931126642fc449826b0266041c0928f6b22aa398c165858116d509ae1358391070e2c0a099cf812a1204cca088f56850701bc1e0801b0d8e471412c82690cca179c0fa84d91f722bfc0e481bb16d20e4c55842058d5e39c41024277966e24ca137c34707b909ae5748af9158227bc55540a7814e0ac49d14265895e08dc234841f0299096e23e86990489010e1e083df091a0f8c1ac8fe51fee0b1402141f7827e16ec12d406f80de069e031908e827b13bc5098c4480df01bc362848b034e17f411b83c100364b2409e8441091a0bc41ae81bd0f12092a09ed21f0242047c24584af046e143c09e82691f8e07dca5c826484d31ab41e242659c5e51aa0a6c469077204fc1b1406fa43e069c2fe83c1003612bc11b806f2592047c0908349029901be1e0801b25920474037414d88fe32ec2508fc680df0f0400d92c9024204f4132847f034e17f425786c7099242f48a5831f03ee01bc35387dd029a43ba037c1a70bfa42f47e383c10036048408f847f095e08dc3638665179613647958cbb0a1e0d741ac91df20723fb47ab85a700dd096e41390a3027d03f62578237235a03f41f840078b7208dc353950f0ade001a12ac35f1eee444a0f9c39905d2121ca2141e980fe039a0d3c1a70782555c00d41a7834e179a0dfc5b928cd069e1e0801b04b20a320d1c411157104d676781c9217e24c4a14866d0d920f4a00dc2490bfa095400d40bf894e11fc356883f02ce4efc0f488f70ec5006e01e8249003604d40d18baf034e14e431c837f092e1ad406e80be834f0dfc24b86b50bfa2f2c06e8b52834738c45d790b9034e0dfc2f284ee826b006c124803d001a04d4031853921ee1f1c0d1849f103e273434c86950a4e42fc5f988eb0819068e0338969126624f4449891711ea068c1bb8bd1281e317a0d1cbdb27b2327a09ad0b900c5006e0068135049200f40df83a10346127c00d86cf139a42fc4988f9506fe30ba0d1c3a10bfa07d424f86b503461b3c7d981c90e46004c5d041a3903e06ec34c8fb306fe068c61041bf801a04d4124803d02a606fc1d0801b895a0ed424585fd0d8e136474686a928d23cf43b98ef905e63dec00d802303e6096c32e88f7070a10644c0425b9f6600143d48609198e3ff20dfc03d001a054c12485fd03ea096c0df83a11f65))))) (q (q (q (ReplayFast.packedGroup 6 0x44e0218101892a2154707806104b2329a07ec04f01bf010c06c8c9c8163050434c84990d6e0e2c9e58a4511d623b485f889321660984a69806502b603440638187022621cc43d404f802e013c05880df0b4230fc12c83c90352312c07e8c2681bf1a54321804a8163036402780b11861036600b939d002102c6027801700224e7406c8c33098630841e480b081b3005c9ce825901631684616404f8782005c0fe804f0162126434c86b707164f2c52288eb11da42fc44990b304c2534c0ad806501a2031c0f240b1809e190c23e869901570e2c8f5404f809e005c008939d0156401c2d082591ba502ae34c86b7002e1b2c49988931c96374c12c83c91bbe03f46d8404f8b5a1adc90286430022013c49988931c96005c9ce80ab1ba2005c9ce849d01b102ae49890bf0d6e097c0da86991266224ca63816f1c9624d442b8017273a12c424580ab098602c406cc3c91b5d02c66d6843520be4a943e387e31096338a055c931217e1adc12f82610d3224cc44994c702e6534c068833314c6002a027c6991266224ca63817329a603447258931217e005c008939d0d6e0ccc28e82591b5a294c24e825f00160982025c6b70d9600be28d893c8023005c008848b005e013c0d0917d28d21f7497d83f323ee0fd41108fa908c617dc9db804b0e424c8c7b782c1288a28ba027c0170b5a4f5c02786390c862d042d082591679013e00b8e5b009d01ce72d8016809f16b4a6d80170022122c0178043009e1adc365893d11ea01cc05880d9159602ac56040d98d6e1b2c49e88f51266224c72580d90dae096459540d99642036459340b196062b0c06c8b0881571264aa9404f8b5a005c008848b005e010c5698abf15aa2b7456d804f092a179c708825915c102063218c0480e7013c2f3402f876a10d401740338c860932017c01528c5004600b8011087200bc040817f002e004421c802f01f24f5c040852700661adc3658933112602ac12c80728157005c0088439005e03e49eb80810a4e00cc21a86b71e721274a1281070156096408040ab87521052040c0330d6e005c01780f927ae004421a84390932020431780ab025a11d425d887711da06d4449822502de42d43dd40ab8022005c21c8435005e4f5c01980810282071a040c4990d6e21540408ac303fe0e0c56040818d6e126442a801701f2184c36583fd127a11d447a899100dd00ce00b802f01f24f5c008843900862bfc03380330156020425f87708103010c00b93d711da224c12c83a90202420c9ea4033a9a21ca40958eeb0f7100be00880430bce18e400b93d70872179c35a8435009e45f47d4802f0066020407e8f3881031ad424c885500fa02c4564945920b101f676788a1124228ca019c6b500fa5304578402fa2fa51a47d4877b005e06842e284390bce10d40fe83c115fe3ffc7cb8f232596197c0198fb302b6017c0c3887b10fe220447f81cb0fd6001441486f120f6441c3c8900124863fec2ec858a809f1ad402780ab01be149c3658931217e3b3c6d880811641037e35a849901be02c425f885511e6052461340ab95fe019c365893d11ea12fc635923b15b9013e35a80ab009d03f624e81c9033219b418440df89321ad476781c9217e0c2443b88eb0d2a11d44c88b0881630e3c1c18b00815701f466d84c319cd01f635a898909320c241fe81c900f9013e62b8c5f18a2315424a804e814f072443b407d88ea32fa00ac3b5268201242db4011802e010c03e848b1c8a0ea48d380110322005c0ce801520ae3c9407e9230802b47bc72c931b0bf6158a008c4b10446029c00886c103be458414f879b245500462588011002a50d4a2a92310299029e258822308021094008907b029a50d203ec017076a4d0424580490b6e0fa43ea8e45076a005c9a080490b6e4f4c30084a90752138447c8159056a1fd496840498476248a00ad1ef1cb201f40fd922b002a41ba021d557002e029c78386c5095e0e7c02192c9023e16dc24580b10916047c78384af04aa518c1d48e2f029a01243ed83f2814f4b2405382591085029e00b80a70156010c12a83a9091612bc11b80df1dd20d74237814d01fb01e442140df802e029c09080e7015649242b3819081570ed40ec843526824b74116811f0b6d029e00b93d7002e4b24090811f0b6e1b1425793290086122c05380ab07da0fcc1dc87db027e3ba41d482648157005c36284af2652122c05580b1876a2612055c043002e029c2f3848b2592048408f85b70d8a12bc994862f04aa0ea405587c70fba1f6c3ea813d027e24d477488570fc62022055c4af046e24641f88cbb052e0532053c48b2592048408f85b70d8a12bc99481ed04b203e432d80a702020fac8b28059052e09541d48767029a03f43f9879b0ea1029e83083248103020461040958d2a13bc2d992b280e72434595406f998232fc36b8be880870a9c00bc0170782006c021839905d20cec018908e808700c4847801700da0f0400d804321be005c363806f0a722f2c74e4043802e010c363806d00de14e45e584412021010e00b83c10db2006a018c0170782006c031804310f218ec03686c70062437c74e806f8a721992021c4b125e6121c1cc80f1008650dc04a4043890e0ba41cc80f1018207cc19683db014e00b2018c0170782006c25892f300c6121c174806f0d8e54bc29c878f04b2) (ReplayFast.packedGroup 6 0x3408a8189024e000c1538d6681f30084129955709661b14a0a92c9243e06d40e8800d022a06240938003054e30ba001c6b5092a037c42a862f0005037e60184950fd621bc9e5406fa7de046408a812703b61954286806e81b30dc406e406f8b72124a010c2ad004101062a784af046e1aec35881830922381417786e308dd0086010806f00820a9c69540418082008403780d90bce385c6ec40d98082008403780df0d6a210406c40df854e2cba037c02100822cfc06f8d410d323baa010c02101be03e403781019f62224c4998643020103e606f80410b5a03e2080c82b064503e623b80e51f62225444988cf11da12ec227831c81cb004458d40df808202fe2d68ace80fb1f3ca4a40218b5a01040088b4109de24cc4498021054e0cd2010c041168213bc49e88f51266224c00880211f621034576402195860084560406f8022385c6c64041854e01f4a9a8dfd008201f4aab800d2a6a4adc0379557256e037c05f8d41208637c205fcd0f1aba02fc6b940df8d6a555c9648115243e062404f953503d235dc24b837f0b4e03746f3862f09ee158206cc2a7186101f602082a72aae00347d8889311da4adca9a893309de01f46ed4041854e4b2408a921f0312027ca9a81e92aae01040b640bf892a383a03ec5031abe093c69140738d6a376a037cddb1bb236bc033c3ad07650106617825d001a30441bf8473092e12e44778857188a1f3c4068753109206e201fc37f02d5007e2d68b068023005c01f8a03003e1a5c34c803f00820f04008800d002e2f7c7b785a717b9007e01f801714060f0400882490c72019c01f83c1002e010400882490d6a003400f86cb126624f444988f500e6093c9998c9b1ede169c64c40678782005c01f8e890082004412485fd001a2f4c06c806e80830f04008824900ce18e402040678782005c01f8a0300e651a43bd8e890fba122c008801f093e08c40d082490bfa19bc34c80e500ce0b84127837108ea167c47588e104fe4d3a033c13517f901061e08017007e280c0398e890022007c24f85c504921ad42fe81fd284a1b2c184810d126224cc49e81c9217e224c47a8067049e308402094d301a2044a033c017007e280c744806717f901cea9e803f807e005c9eb86130782004412485fd007e005c9eb825d00e6007c35a86cb127a23d403e824f185d01f601f801727ae300a01fc3c1002209242fe800d007e5144509893d11ea007c03e824f00e63272057c68f25f101f61e0801104921ad4006801f002e396c1508c6a807f0f0400882490c72122c1e08017007e10d403e86990022092450989331126531c0b7860104fe0fa43e383b5003e127c18481b529a6034449a8857118224c40e19425021e043423e82e10d6a07f4256842b0fc607941ba85b3060606cc3cf8804807f0f0400882490c7201f41e08011003e127c01f8699049217f400b86c714260c24499893d036a072444988f5298e093c0b78daf087207e203ec3c1002e0044124801f093e396c2fe80950d6a08e4694406787820044124801f093e1a6418481c91a41010e31c8372807f08f41e0801104921ad42fe800d003e00fc0339451142624cc49e889311ea010c9f4824f15ba02fc9ea40678782004412486b50bfa007c24f806706de01f40f780dc80fb1a6480383731659019e01f8011002e10d41d180ae807f0f0400882490d6a17f4006801f007e514402193e915c5010e1e08011001a16b456a403f8d321ad401f81350c724fa4592403f893e17f404a837306120724580401180ce005c01f804300fa280c0088bd308ea005c5018e8901f22f645f284950c721fac4ff875b17a10046021806700fa005c01f8e8901f20364a3487dd09161aa400881a1022e18bc32f81010b4e323a06ccc7318d218e435a898a80fb019c06f406faa7a31aa033c017007e3a24033849901b2005c01f801114064e7435b81a10d52122c3ee9469022e18bc32f806f279623cc47486cb0d3206e2037c6b700de1b2c34c8bfd00fa301a08bc4b10bee17d498d87210d0a1a342dd91f707ea04fc41d86f1083e1e4419c80c11256046c717406f927a23d4206806e80cf005c01f8e8901b2005c01f801114064e74072869900cd039661081351865019e00b8011273a00fc06c806714061adc08b86cb01ca3dbc4284117926242fc08b8c211d9e30ca08bc933112624c485f86b70b8a0f0400b81fd08fa392c123824501a2031c089849d1b5a3dbc2d38daa8227098412f806502b6061c43d8551148e072453140d9802e03e401f40679a3a04d4696404f845a088c3179432807f005c9eb803f0086013c03380d918d6044c6399429127a23d445d41138086096407ec5a118d900fe01f804f012a096432185a11a75025631c860a807f1adc027803f180a3b6c49e88f501b22ffc2068be8807f1adc34c86cb127a23d485086b70d321b2c49a8857126608c4027848b002e12c406c8d2b01fa34b426185b31a3a0ed41e48435002a417c69393d30f8e330404a875b03d6201416987e3007e10a207ec04f04b21684693404f8086013c03380fd01b22f6c021811317ca50a449e88f51191044e12c816c81fb010c02780fd022651443a7825923a1044e07e8043009e019c00b8113022e14741e4811f28521684655411f926624f444988f51c96264a08bc38b0e9e324412c80611f11)) (q (ReplayFast.packedGroup 6 0x317206fccb519121aec885816f0186071205fcc85195232ac38f87cf0d7605bc872891b10ba02ee9d78c5a8163125425c40978c720ff2013c6431bed002e2d6802700162cb2041c7cf232d009e013800b003d0186008806080df535c68b40278b5a009c005800909221c4c0c8865f039e13cc350802f8ad208343b04027804e002c01786b7240a2cfa013c0030246002e9e3800980162144005818500de002c0048011011e02940418dd909e6197c2b08569004e433a041c1011b1901be0058c2e802708c40e480968017002400586b7020e126413090bf11d6004ca6b80658022345a030d2051a31004e24c86b7020e117a005c013001602ea01cc1d3031d002e009800300c2044c03080390d3208bc001811b001612fc47988e901be1b2a030c00318de1a640018011190e22bc47688f3112623a47d88caf2852016c658401381f21adc00481070932098485f88eb0022535c45b40098026002442140138012061400480bf00c20504583814109321adc23b869900220e2c0099171148a431c31c816f289e179a030c00301661a647758ae28027050424c93cb11da2cfca428b1a801719d40308a2b18de31ec3088c9280130194009800b001218bc31c806f004e376a037c64b1b95019600588508027002c69480650026002c00486990d6e1b2c499889304b605bca6980c3020a023a032c00b185d004e00580031939002e0098009001602c431786390c9634cc6a18027814a1b4a011c23b00dd002e0048013004e002c01186992ac223b444994b30186019426d80a507420542032c6992ac223b444994b3018623ac85f90b3036a12641c58a4502de169c317907725c613ec31c8de90b721b0431387ef0fe609e43c180468047300c2d08c3d2ac223ac85f90b3036a18bc31c8c470b721b043258c39014a0194011823b00de28ac11380828017009c00485c501fa05b400580b18b4234e2005c6990666126435b812f03fa02c41c5874f2ac2291447588ed02fa05c485f889321660984a598a7b001503f60138013001203f40fe862f0666045c02d86391a85045e34c84990d6e171409780b10716558452288eb11da169c0b7817d02e242fc44990b304c252cc061800b20ee29c207ec009002618e402d8c4680cb0294279944f0ac2144c09340278026002400180270226019407c80df800618e408b8a4519621d942a04027804e019205dc003024102ce0018c6e8073000c06f40138026002401c869902d900e601c8065800603f408f874f0006329a009c00900ca02cc24c82310b8a004c34c803f017611cc25e88eb217e42cc0da8c030d3200fc3378473097a23bc42b88ed182206e4170884f0c220294279865f075630942b084ad14561eac2f59388817717140098699017502ce0018065022600240a285e5000603e436581ab022e01843b28a4480cb002401380390d32300c01c869909324f2c477885703720294279865f041a15a43a9880d0f8e491c0f840398b8a004e35b86cb127a23d4499889309320c2444e81fd2ac2004c0328011116e287c85a94b30072056c0c380b30ee9009e00181450012000c0138125871631ba013c00300b6009c65841058cbe41da004c0091bb2190c0048dd90012149c0088003193a1adc3658933112604147d88d8c820b0024617405389321adc1fe4009820a0024092805302023502029c1050012049408084770d32126435b9561071623ac4768a45217e224c0be81712166098412380c300a604bc1998a8b0015049609280110c86367a092c4990d6e215206cc38b01b100260828c450c86002205dc0111835002600180bb00110486653874f18dd047e00185a117bd046e00180f9022e29140c08cae822f125c63d41058006041406f411382a6259a082c003004203e60018be081bf004464340d9872232f205dc4990d6e21543098012814712b42184021820232ba009c4990d6e11cc1fe4009802230745fd810517ad000e00188430042000c36284b3002601340044013a4d2153c95d400989661b14001802100220644279865f0026002429185612592028c8ef8e210f12165204fc6d7158101be35386910ae2026a009d2291dd212cc362921f256e07440378f6324ea0efc009406fa4523ba435382150f361e640cf84fd015206342fc88190815013632a85b90d86076c312920b0e9608dc8a3856f015250c4a7183f70b1641fc22d804c80b34d743c69120802715c411b826d257602ec31590928007000c95b802100de370c010800300de094c02c801309360a9c6238d431bb6383c6f940598042000c90f92c9022a062404f84b30d8a5054093806f03a203ac27e805904fe004c1538d4301f2376a009c021000601bcaab8d78800700841298003256e004c06f82a70d6a03645fe82571a39036635a816d0c7203642d08dac81b3125c06c40df8026555c95b8d5a802700841299557243e000c00681b5054e214435a84950026037a001c021256e12cc3629415243e0744aab92c9022a049c0c4809f09fa03ac02c827f0006356c08982a71b5d044e69080f98d4e0dc42cf877b05fd000e01082532aae12cc36294152592487c0da81d1001a04540c48127000603e41538d2881f303e41179557243e06d40068113012f126c1d686b50c721fac04b84070cf22372089c02104a6555c25986c5282a4b2490f81b503a2) (q (ReplayFast.packedGroup 6 0x40423d80030d6e169c34c809710ee06d46f486c11bce073426d409b88f61adc34c8a311ac6126409888ed10ee533c912889311fa427a000c0030c42169c01780030136002c01e8c831932125c06d80008137169c04d8dcb005e11ec34c8d57012e328ca9a8de881374adc65140958b3a00ba029c37f23d500be001862100064d5c6178095005e014c34b8c3d00a61a5400180f103723114284810480a7000c0b684730f1e014c2928409037100be0b6809517c20f040174095812a16840018c3d01331adc60d8539188a2fc409b9204812b000c0058be08047008c04d4015886a0052049c63f1215023635382fe811311cc8cc408188c2059a03ac1fd0111015e11b805680d700f46a9406585ea000a018c1fd0061006e1e0801a80c70f04124406183fa018a028c4772401013e234841e805f000c3c780f10d5a123c30690f7005e4b2490f811903a20902017d30509664fcca9a92b70d8a1e7489d883a80170a5400640098eca427a001c0030016210a001c5ad00060024353800b005e197c168883f2ab62d02005c0090006002c017403389e6024a017c02f006616b459a40338b52431c017c009094e000c24286a91c8a20fc99693430dfa45fc9e787671fca411c035875919dd002e25384850d5220fc0059343265a1bf41688823288a490489d883480271d6c14093c12115002e052865f0e2613cc01740038006002c00985ad1611004e00484850016000c008804f0c5e00cc04a80a5107e39149a584170025013e00580030022002424284a7107e3914996934b207e08849e7801392823322001c0130012018400140138006004c00440038006002c027805100ca16b409640658d6e1a543658933126a224c42b8fb10f9e465c5f4405180160192027c00b00a20404005800300a2002404084a71c8a4f0c41f843707362ff49e78be917f2012c151875b180e425c027909880a300240088643090a129c72293c3107e10dc1cd903f279e4ce465e82211359000e00880090006014400480130007000c0058bd30256000c0088c670f9e0024242883f265a31446349197075a256c466831c80c30044028c06f0321002e2d6800b167e16b4008800900a20184037d10b0d761ac441f8e450dfa4e5c10f821b27e63c4c0a1856880c3002c03080e50d6e004439b83a70c86481449a8857232e2b02030c00b000600443dc8ad9157e1f3c0c084d515a501462d6800900a21a5400580030022190c2d38adf162e1adc3658933122e1aec0b790e511462d02028c6430016169c00880030b5a1a545668adf162e11f40c080268017002c030800900de10dc360883f27860bec9a585a100a101be72280088017190c005406180c2002c321863900120044242883f26723f941408d0280c3002c00480110c72190c6d285a10aaa3662013c6b704ee1b2a005c0090016004431a86c1094e3914a6a883f27860bec9a588370fc601842d0802700a336ec67c80511ae5009e3e7880912b6224c7d88c23004e2fba030c5a1007a360c66c805185460e5a027c65b0ecd009e0139387232d002e004800b00270044198400b8012002c02780130ab211e434c86b70d9624cc4498247018e096c0b8817d02020024242812f0022129c722883f26964f3c99c903f1fee3f94110821904e60a047998fbf0ada337a009c04f001600242ac8051184e312c00993a1182501462538e45107e4f0c9a593cf184a012c1eb9294809f002c004800317c215640018caf045e11e40048485000600440c0883f26964ce40278c9518c231fc14082e11d960282027c47900ce03541408c548017002424280030022321c35b8c1b0d321b2c499889304b605bc02784370016057c0b9815b1b0e0f4c6d2404f8d8e4eb401e849f0612013c0da80a511b5002e23e86990d6e1b2c4998893048e03440638009090a04bc0fe8011094e391441f934b279e40fc99c8ff7044208641398f33135a02347df40098b42002c0048dd080971f3c067402788f20a04a44400980a20024013804a80a3009c0058d388097168c58340098012014424c86b7004e002c9ca80750d2e0184239806f009600cc1fe406f88e6126435b809507f90186013805100124e5424c86b70022018449e88f500dd01d600883691a761a5403840518166009e2d0802680971aec885807501324e54283865b01fd009e013800b001208d435880ab00a202ac058800b01be012c2d687c0815702c400880090c2a009c00593950d76442c03a80990a0e126435b847503fa02ac05d8877017e1a5407c81c101ff1c7428985650fe6050a07ccfd91e564084140853b11f502fe1fe870d038102ee317865b00961a542d38de4815711d46cc86950c8602aa058c0090d62009c0058235000602c45708389097e23cc47480bb00a3066c2dc8a2d04a2014413180fe817732a43e692048163002c0018011190a00249ca86bb195205bc3e780b118f20cfc05d40b18016000c0088c8500124e5465480270d7605bc885807501321f3c8e880c3092218543588475071622943bd8825016232443c387f70566077462d9271062d02c636d80b0812f1ad404b402780124e542d080bf09321adc23a800b01f217bc01383fc81f3002c31c804b01bf1a546f840bf801600240018011017e037c001800b28a21c7c35a86cb127a23d400180f881fb16b456c40f9881a) (ReplayFast.packedGroup 6 0x24cc49a89171116382c36080610d5a07f400986c70fee1e1c07f85b10bda376207fc6270c5a501c288866881f703bc24880130f1e43dc306880327e61e743c38dae81f3004c6ed40eb806a07f41e0849100c20394a9d86df0c9a004c36385fd037619948ec84431f91039601a80cf01ca048c23986b7093221a4074c5ad29b50396030823509220394389812308e6018435b8f1710ee179c0da86c1228e06442b782790c51039635d816f024611cc32686b70932014c4348f750d2a04e459f40a597b61dc470640718b5a2c82023c4b10fee230c3c3403580e20004072803516c211cc35b8131093221dc47981b511d24814052800116a61a64a6788550186011a052c4990d6e00045aa873310a9028e38482b30145011e317800b00021ebc36092090fe61fbc0528046806b00d403840e580e2037e0008013175d028e880870b014501c603888432172036e00190a681a302ec009872c8177004c59640b3802616b45598975000501c62d680710176179c067847329b6025ca148499127a23d425f839115a501c606780b30b5a11cca6d80d110f2000c5548071157502ce06785ad0165035624785c88167536c06885e710f216e40018aa9154e1adc098849911da2154449862f016652da068d4db08e602ac04b9429093224cc49e8aa9157e2b5c44988f50006091c25f848f05d21e3c061836d0659033e009818481770a340368002812b18e40098ab31596000c50990f7126a1f1c42b919715e1020619a8b2e80eb513c32984f3039e007438680fa802701d49d0801280eb01d436c801280eb0044421883f002622e405d80031151004e009800d007a01d4000800b0c6a006c17d86c117363684643881f0d32306a03ac0d10026003406740338022000c5cc85a3155d004e41f84a7010212141e08033012a01d417d86c10026035431a8c4701aa18d404a8075107e12148b3877b1172004c5f08c110462207c24f866f139a300c44f8e8508f20dd417088c1109e0f0c18140d5812a034603a883f117222b204ac013019e000431a8b5281072b440418ac08077042c5674013802601d417d86b31c19004e1e0883f094e02042428013006745641a9922900161d1472293c3243e4b2401d841b084201b489d949b08465382009c0cf00160bec3608001178e033c0008b6100161ab437e87c7012a002c41f848522ce1e243c188b900020f045bf8bc500661c54145873d2672004c5b840cf908620fc45c800303460802027c04f0671031e47a885d272625f205fc6ab178502ee2538081090a1ab48b382070f121e0c37e87e1051645441a593c28167058484f40b182ee06045e240a58f121e0c13c40a196f634743228d2a812b18c491f406582ee05ec618403f812a002c0068f79007e25a4338866f0d8a18ec09e8c110372125c1bf84f329ae026c47588ed11de300c463888b10ae0b84308884f0f5630941d587e3089648a44ae81b503c6082c075808d02de204ca79403f88e624cc49e88cd11ea535c25f844f06da00fc078806481371e3c832409580164f1c033c63900160d4c0008baf00022d4c509893d11ea10345b840658f1e0cac88790f680bb03c43c7848f0c19014694591d508e2161201ad3c7001500ce09a8ba4805f0eac4ae400b834e0006001800b00020e649e140018006002c174839906762144001800b00020e64019802f014a019a019c00300160a5417483990676079a005c0030c4200cc01e800b093e1adc0178001014a1a64001805106da00d40318639026a50a418480dd126a06d46d78ce510ae12b421a875b254a1f8c2d088050a0a374201ac03d006a18bc32186391b1a127c23b84bd148a23ac0b790bf216606d46d08d9f045228ac21d4035893e1adc01a4051801600cc01e805d00c63634019803d0016127c0178001014a014202ec02f0d6e127c31c8699006a0c240da8135000602546d784ad086a4a9410485a105da0cec6e8403584723632005c0030c4200cc001800b193a00f4001800b006a018c6434035892e036c01740338006188402e809b093e0004017810108f61a64032812f01420db40198dd900a6533c522810f021a05f40b88a8b0aa2168484240338002029432f803310a2000432f80a50066127c017847b07821a640558035087628ac2d08df2814300bc08080a500ce3764001865f014203c41e740a1805e029403388508137000c310809b005e04046bb836d0002017401783c1014a197c01980a110a2000432f80a500660db40178499006a10ec5158d78814311ec34c863923d6214204dc00100ba00bc0528d6700cf1264028405d8006188402e8067193a00bc02e806718f604041e08699092e535c4768893213e05bc657800105ce10ec5158cb080cf0f04000802f259254d495b8115023202840808dfc80bb00bc34c809b06da0174a14893d11ea12fc64e405d8bfa00bc23d83c10002029434c92c9243e4adc4a28115023206240f4805d08760284424856326123cd403387c5012d019e66d806719cd026e00080a50006026c00080a500064b2490f8115031203a40ab40ab892e025a050c12708760b9a04dc5a102ae03c465340018002000c17483990676136a029c6b709324892000c0030c4200042d3809b1b9600f402980631b25014e01784770d3218e4029409b805e00042d3812f0136372c000849f005e)))) (q (q (ReplayFast.packedGroup 6 0x186c00180010036002c004803d005e0dfc014c6b70052002468b8d851b4211d44c387f70d8221dc2d38695036a364c3148d9e805f3d8485f88eb00a222da016c021003e000c000801b001200f4005861b0d5a1adc1bf80990dba261c34a85091b3d007e0018001003600245cd400380120034001803101fa1adc00180610042002401e8013003e0dbc016810b20b100b6001800900622c6a001c5ad0012000c0068ae28007002401e80210006007c01640038d6e00440018b770e022aba00fc009005e00cc00f80e8806716b458d402f801200f4010806d0d6e125c004837f0b5a2c6c00f81ef284a037401d402d801200b40198879005e006c2d6869728f63a2409a8b22805f1a5c4c1402d801200cc43c80212852002401e84970d6e24c485f8261006621e4977893d11ea0dfc25e8477004e006c01d893d11ea24c485f88791d9e4bbc05b837715dd009e0048b1a8043002400980210002006c6c640218012004c01080311b190086004800d0026327401380210d32002401e80430175009e004801300c621e40018b968043007400980b3185d007e85c8010803b004c4284009803a007c0108027005a002400582ad0b4e00bc19480070ca606e46da86990b6900be0058c471bd21a64a5084f30716026c6a1402d803a007c010802700123de4156803f023a4b7435a800b037213cc04d8c03071612fc4c388eb0cda24740498c2508960a940f1808c801300b447688930011001e36282370b72451c119856f0ae209e40038ee924ca53943a380a880130ab4033800b0002169c4298bc7176a1a64004402d855a019c00580010a06535c25f849706da0e2c016832916f22e1c174833a805b2ea45c180c91725009e00f80210016007415686c5046e004c013864d011e30bc34c8e0d012201cc0da9147286217542b7881a804f037c010c01d0042009c2d6921f036a1934a6d8091159d009e010801f003a009c42180db0b5a43dc3e388790c721e3c247847329b602ac04b9429089e24cc49a893d1126233442b88f505c60f2c40484bf02de09fc3f1836d06563ba4061818d29662b12013c5ad01a200840098ab30006025443c401f803a0f040138061003e00bc156802d006a31146a086990a5900d6239864d02f61f3c02f86730bda246c48b80c712b61ec4144402d802637641568013020230ba00fc0270c9a07f400e83c100261b1c00f81af005a05dc0bd8c44805b3e647ce91850879007e01380610026033c4ba84730b5a007c59f838b0d2a05ec3e78987018e19cc48d85ec804f00741e08013004e000400582ad005a00bc01a838b097e23b444988530d3202c484f4035969204045c0402f891e03c43c790f70c1a4c149f9879d1dd202b42ca4027803a0f040098021004e179c43c8003035e4fd421e8f990b5a0382013c639004204f449a893d10ae23d401380210b5a18e4206808302022be2013c0210026009c43c8003005b2ec40808b4e804f004c29383c1285224cc44985ad01010086156801d806a01840728021003a009c01681ab09e6026c5f08699024a5282016c4730d6e3c5c30d887704ea06d46128c4703721b043fb8628804f007401a8013014a00d4009801d0d6e3834617401d81ca00d40308021005e007407781ab22f215c403a8cb0803b0f0401a80e500421244030953b004e00dc30a802f03261c4c7c180ef03fa004c2fe86b500a612c406081a5005a06ac2799179003a226c343836d097e261c2218e2111d619b42b1891d012617ac03f8f3501463152029c6b500c203bc0098113097e261c0d58c7b11d623b4337866d0ce245e424b891d0126324c63784ad109e0eac05740378a120182017c02708e60084248803500c20394a9d819302de1c4c7c1864d0d6e3c5c24c805310ee495c4348f75020e06d4042802f018200b44c480a30116370c03a8db4805f1244030953b0a1203bc083815100260e82013c013193a039401a80610042124400987712a7605bc38980ef0c9a495c013819309221c4c7c182350026376c36085b9228e15bc2b88279005a20bc2f4904b1c4a36bc3c387d7042e09ec42340278c9a495c0308013120a06ec74288871112222c222844f093e24744668935079a25a43e3866d011e183c8bc87e30d0e36bc6b383c722c1008601a802f004e00dc0108be0806f11cc35b84990c36184c4344027805e00d432680130a4e019401b847b0202009c64f4037802630bc017c0e5006a018432684912a7605bc01b802f195e1f3c02f86730bda246c47a885d2aa1017e34a847314e60ff4499844f119a0b8a017c03708e60f0401a81fd00c2039407784912a761b7c0b7864d0d6e3c5c098849900a621dc92b88eb11da21a47ba8107036a231c34a808502a237f4017810d1b8100be1b686950cde126411883c10026017c6a086c11aee3704170884f0fee00ba02fd0f701364fcc39288d50886262415f8ff0806f00d403080e5092254ec0b7812f0c9a16840098771020a24cc49a89171116215c105820f0142017c64f87cf09d60a248cb80370eb250ac37040a1806a124403080e52a7605bc3268013078207f43b88105126a222c10581b524ae03ac07c80fb01fe04346d880a10f9e135466d410d892254ec11a804702ca0ef48a6871b0f1253aa07fc16f0c9a495c11a80131b5e004c07f810594e6376207fc16f0c9a) (q (ReplayFast.packedGroup 6 0x28e138828681430054094801f1ef639941d2409f904e0f1a04dc013002902663ac8034812f1f4c770408d801e0122039c0270015018eaab804880bb003400a40358daa003c0168034808b011402e8065030201ca022c08d00c6011204ac63f041d01260138014806300c40308477008900c6239847b0091007e00f8036805700c40154079845e11cc065820280e3009c038406382f2018a038c061009201e43778070812716e42e081b0812318cc0394085810a12ea027c04f03920142047d0350c0a40aa000c00124f5023600094828117000437c408980023b5a042c0012281020e0008b6481030004689407f800237d203ec0011b1101e60008db280eb000465b407380022f32038c0011bc101be0008cb880db0004656406b8002325a034c0011915019e0008ca080cb00045cf40638002369a030c0011b1d017e0008baa80bb00045ac4055800231d2029c0011a8901460008c62809f0004670404b800233aa024c001186901160008c1e808700046244041800237fa01fc0011b8900f60008d00807700045e44037800232ca01ac001167100ce23e8b6e805f1fcc935402d80025192007c001001d009690f87eb295500862798efb102617c200ec0010daa003a003c6d5003a008400385e70d76087410886510e7e00b2010c0250d76062c00e86512216008400385e7231600bc825875f220e54d436087410e8651148b081d5235203d2017c01d004a4e549f9875e804b001c2f3865b0d76062c9ca801d0ca2442c3588021004a412c01782130e7d00be00385e70cb608ac0ea945c804b1b0411a93050fc209e43de871d017203d42b9401d80021aec00e821b043e4e5401980552216030c01080070bce54d40128dcf1a6e365459c8ca51bda25b43e788ed118223340174033800e179c32d86bb03164e54885801d0436159c28980f50a0e15a200ec0210c2a0ea4019801d00623fe200ec001163e00745854033800234bc6c7906d19d500c6000916a805f000469b8d95167233d41c48068805b1d7c88387c8804b011401285470a764292015c0011a5e5124598402180361a9400386590bcd006e732801580022d0a009c001005500460008f4b1af5001e9eb86d5000d00360009528800f001c005c0011b45001e00080071c5a17f400586af25d6391441f86fd00de087c10d802b27e6145c7a28b38800f001c006819700810036008801b001a0004004802d18ea000464b9141002a4f2a006c001001a32cc003800109321ae42398491072a430c25e810711d623bc85f885704be06d40108dff017e00e42d280131be900860008020801b000400693951bc100360008d2f0f9e18cc35d816f001900564778857002900b600084730d72029c6e24029800236cca958ca08037001c4ba801b272a000407683ab005232dc65687cf0d361aec0b790e526ee0b8a014c00108e6506c47788571bfe00863e78633232e340200dd3950002375c6f087cf0c661a6c35d816f21ca245c4ad919719d5004e07a8713014500460008b3115ce12649ca8001168a1f3c319801112e62bf2008c0010021001e36a8001000e004c03580271625004e15680070042004c000801b1c5a4f5c6d3401b805a4f5c00d40278002057200dc001163e362464587eb088e006a009c021000e004c01390b9016d009e0008da712e2009a010c00700520084009c007002600b408480011a362c7c6458475003500b600093d71b1d00860038021005300a4000815d15ce130c5944029800236242618c8a8043001c85c8001016e0082013c00100432c7c2d28d9c800f0ab4003401f8002042c6bd401da0ce2bf200dc6b926dd001e00386d5002f00046bd40078daa001a00ac07d272a32da003c001000e32cc23986b926de00049ca8b4501121f3c319801191de215c8cb8afc800f001c00890b9090650fa009c3a3129d00460038001272a42e436a86bb1bc234bc0b786330f9e003626a8cea80174d7c0064007800e002c006c83f01a5002e0038009107a034a004c0011bb9001e003935f22523762003c00702524d7c0008ddd1ace03dc41e83811cae3e4a003d35f00022cc456e80d700962c82001c6651f3900060048003000e004425892f3002e002c00088790026065c006893d11ea1e0400a840d013d00562068aee8027001c00880170012000c0008879002a0034008801709624bcc0058012802b004400b80012172210a009c011002e000443c8931127a42fc47a80131d9e12fc1c8839515a5004e49e88f5081a3372006c0e928510026003800300220ba424384b1001208dc8408ef5002e4bcc009800100da21443c7807901e604fc09d804f1dd100260048003000e004425892f3002e002c009800110f21ad4036801d21ee14e43e38527200e1b2c49a8857001a465c62b400d8d6a149c80386cb126242fc76780708017121c21a8049002a0ed430093410dfd00260038011002642e442840078036000c005805d00020034004801f0042321c68b85a70716306c5cd8d930d321af44c38d9f0d6a368432980068043002424c80210716558447590bf17362734014402196ee186c5fd401f80120ab4643801b0006002c02e8001001a002400f8d1708ea2e6c9458028803f003400d800b0006017400480d8803716b4013400d802600246c640038012000c000801b001a321c0168021003e) (ReplayFast.packedGroup 5 0xb42f38029010a0e5447588ef006642fc46b885700c2003c0359379003e1fac0da808b0962001402888290cbe13cc04b87fb12a61d2c047875b009d00b63568017002a009c00f802f0066016c21e8e91005a176c0f094308067009c018804300e202144768893006d007e00a80270252007c01a8f7c801f009c0308077007d000e00780030d8a0be2007c2ad002d000e95b800f00920ab40d7804527ea00cc001403780163ec40204035802e10ea019c11101221b32008c0110085008605e80b50b31005e05691d70086002423b8001001e0054024804b097e23b44498021002d008e87b85f700fa014a010c6ad002600d40058fb1008200e4279865f209e008420588f70f12204c04f9160802f003c0048001002a012c25f88ed112623ac85f86ad0026012402180230f1e43dc20185e7006a005c00592ef1f6200dc02086c500723bec32f868b0041008e0078009002a012c0248043002e014c03c800a8003003c00a8001243e4fd400481b50bce0e5425f88ef111600ec02380428003003c00a808d0002010c004803300d2020c01e806f0f0e00bc3cc839529421af44b5869f0046032c03680a921ee015201ec1770c7e0e5425f88ef1116470c01e4033802a428447590bf0066179ca65803a80a30264055880a806742844768893093203343c3802f0076002c03f87991e9e05dc0208033015243dc029400180860004004800f002a4fd404484bf11de222c01d800f002a179c90f81b5008f0ffc039401182ee01ca000c009011a00c400084bb11d623b485f8893006e00ec0078015008601cc72a866b002100ae03195430752550c00a808d014e1aec031802b2096011c0818ff8808f550c00a808d014e018c01590030d7605bc9ff910b0102412c3e38491001601442f380370056002411a849900a61dfc052807f0756038c3eb804680a3014401d8f17001102069cb883f002a018c04080a080c742e400e405180aa0f0402891ed1211015e1a984b30d8a018c02b92ba80c74fd4a9a8015096608dc1a98049087a1ab4057806312ae49b41d2848f06f100b60168014815f3fe401580d50111018e1a98057a7ea54d400a92c9243e0024031843d072a3fe41ab8ee90842015c1d4407b83d201ec073407d82de00ca03cc24f00f223b2030c0691d9e01f2014c02900c1012e1c98395009502061c0838d0101009601285e6803b007404ed1d7002901d63aa87e71015008e36a8074804313cc01080230be215bc04e82ae811f023c7dd40ad801e005202ec00f00b900d62d58034815718f401a402b825e00aa003c4b5000d025e3548096814f04bc003402f8d8200ba052c473066d))) (q (ReplayFast.packedGroup 3 0x12000c001001e000c35d8001001a009c0fe80111431003e0068001025e1aec0024001801a000444588ef0f020022000c16f025e005c2f38095025e005c2f3816f010e003c10581bb036e003400c80670f0223bc42b88ed072a009c0348473025e00040b780170bce442c00d80750186015400f877b0055007e460830727160c1406282e50f96028a007c12f002e003a00cd21f002e000c0fe8fc71e1e00649644001801a009c00b81fd025e00140008169243d005e02e81fd002b04bc00a805701390056046812f000a08d435886bb22164ffc049950f1c8200aa007c63f0bcd001600a91d7002a009c01880170136) (q (ReplayFast.packedGroup 2 0x24000808d000e019423984b5025e0014001805f1de623ac46b80150049001e00e86ad072a04bc04680070086004c25f88ef10ae23b444988eb11ae0014001800b007e3ec4020804d0bce01ec3f5937900a206d4279865f25ba008c02c87c710263b54403802104fa5472002c001007612d4097808d000e) (ReplayFast.packedGroup 0 0x36a80ad001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35490 : (runProg 6 (evenMask 217) (s35490,get4 s35490 0) p35490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h28 h39 h40 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3060 60),(R (R Z7428 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z569,(R Z4256 u84 84),Z569,Z569⟩,⟨Z1380,Z5093,Z1380,Z1380⟩,⟨Z2194,(R (R Z5823 u39 39) u103 103),Z2194,Z2194⟩⟩,⟨⟨(R u65 Z130 65),Z3422,Z7526,(R u65 Z130 65)⟩,⟨Z894,(R (R Z4592 u39 39) u103 103),Z894,Z894⟩,⟨(R u93 Z1528 93),Z5230,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6282,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z297,Z3639,Z297,Z297⟩,⟨Z1116,Z4801,Z1116,Z1116⟩,⟨Z1760,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R Z6565 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,⟨(R u56 Z1211 56),Z4959,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u40 Z1940 40),Z5572,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2759 u62 62),(R (R Z7075 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R Z3207 u125 125) 126),(R (R Z7446 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z611,Z4320,Z611,Z611⟩,⟨Z1402,Z5127,Z1402,Z1402⟩,⟨Z2235,(R Z6026 u64 64),Z2235,Z2235⟩⟩,⟨⟨Z180,Z3463,Z7646,Z180⟩,⟨Z936,Z4651,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5263,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z343,Z3719,Z343,Z343⟩,⟨Z1137,Z4838,Z1137,Z1137⟩,⟨Z1818,(R (R Z5446 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z501,Z4026,Z501,Z501⟩,⟨(R (R Z1249 u84 84) u120 120),Z4991,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R (R Z5626 u39 39) u103 103),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u56 (R u40 Z2843 40) 56),(R (R Z7200 u16 16) u80 80),(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3300 127),(R (R Z7474 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z692 u16 16),(R (R Z4438 u39 39) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5159,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2253,(R (R Z6110 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z244,Z3528,Z244,Z244⟩,⟨(R Z986 u84 84),(R Z4752 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5316 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6366,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u40 Z369 40),Z3773,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1169,(R (R Z4877 u39 39) u103 103),Z1169,Z1169⟩,⟨Z1834,(R (R Z5481 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z524,Z4096,Z524,Z524⟩,⟨Z1307,Z5023,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z7331 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z7495,(R u1 Z91 1)⟩,⟨(R Z748 u16 16),Z4527,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5202 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2286,(R Z6190 u28 28),Z2286,Z2286⟩⟩,⟨⟨Z281,Z3589,Z281,Z281⟩,⟨(R u29 Z1044 29),Z4775,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5358 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2498 49),Z6454,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z429,Z3863,Z429,Z429⟩,⟨Z1195,(R (R Z4929 u39 39) u103 103),Z1195,Z1195⟩,⟨(R Z1866 u104 104),Z5527,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6948 u28 28),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z548,Z4196,Z548,Z548⟩,⟨Z1347,(R (R Z5065 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2174,Z5733,Z2174,Z2174⟩,⟨(R Z2996 u124 124),(R (R Z7408 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7432 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z587 u16 16),(R Z4275 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1384 u28 28),Z5097,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2209,Z5962,Z2209,Z2209⟩⟩,⟨⟨Z158,Z3433,Z7546,Z158⟩,⟨Z901,Z4603,Z901,Z901⟩,⟨(R u93 Z1532 93),Z5241,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z302,Z3645,Z302,Z302⟩,⟨Z1121,Z4806,Z1121,Z1121⟩,⟨Z1765,Z5419,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6586,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z485,Z4002,Z485,Z485⟩,⟨Z1215,Z4968,Z1215,Z1215⟩,⟨Z1960,Z5593,Z1960,Z1960⟩,⟨(R u126 Z2777 126),Z7082,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3243 127),(R (R Z7454 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z615,Z4343,Z615,Z615⟩,⟨Z1408,Z5132,Z1408,Z1408⟩,⟨Z2239,(R (R Z6042 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨(R Z190 u84 84),Z3491,Z7776,(R Z190 u84 84)⟩,⟨Z957,Z4734,Z957,Z957⟩,⟨(R u93 Z1590 93),Z5278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6334 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z350 u103 103),Z3735,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1143,Z4844,Z1143,Z1143⟩,⟨Z1822,(R (R Z5456 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z4055,Z505,Z505⟩,⟨(R (R Z1253 u84 84) u120 120),Z4996,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u40 Z2048 40),Z5638,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u56 (R u40 Z2850 40) 56),Z7209,(R u56 (R u40 Z2850 40) 56),(R u56 (R u40 Z2850 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R (R Z7481 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z696,Z4471,Z696,Z696⟩,⟨(R u29 Z1470 29),(R (R Z5167 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2258 60),Z6122,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z256,Z3540,Z256,Z256⟩,⟨Z993,Z4756,Z993,Z993⟩,⟨(R Z1653 u80 80),(R Z5320 u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u40 Z2446 40),(R Z6398 u64 64),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z385,Z3823,Z385,Z385⟩,⟨Z1177,Z4906,Z1177,Z1177⟩,⟨Z1838,Z5489,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R Z6868 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,⟨(R Z1328 u28 28),(R (R Z5031 u39 39) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨(R u60 Z2949 60),(R Z7346 u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3357,Z7503,(R u1 Z101 1)⟩,⟨(R Z772 u80 80),Z4534,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),Z5210,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2294 u124 124),(R (R Z6234 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z285,Z3613,Z285,Z285⟩,⟨(R u93 Z1070 93),(R Z4784 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1733,(R Z5367 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6478,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1199,(R Z4940 u84 84),Z1199,Z1199⟩,⟨(R Z1870 u104 104),Z5535,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6953,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z555,Z4211,Z555,Z555⟩,⟨Z1352,(R Z5073 u84 84),Z1352,Z1352⟩,⟨Z2178,(R (R Z5762 u39 39) u103 103),Z2178,Z2178⟩,⟨(R u60 Z3008 60),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3125 29) 45),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u65 Z19 65)⟩,⟨Z593,(R (R (R Z4283 u39 39) u84 84) u103 103),Z593,Z593⟩,⟨Z1390,(R (R Z5107 u39 39) u103 103),Z1390,Z1390⟩,⟨Z2214,Z5982,Z2214,Z2214⟩⟩,⟨⟨Z164,Z3451,(R Z7582 u28 28),Z164⟩,⟨Z926,(R (R Z4625 u39 39) u103 103),Z926,Z926⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5249,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z6306 u16 16) u28 28) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z322 u39 39),Z3689,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1127,(R (R Z4818 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1799,Z5425,Z1799,Z1799⟩,⟨(R u49 Z2530 49),(R Z6651 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z491,Z4008,Z491,Z491⟩,⟨(R u56 Z1219 56),Z4972,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z1971 u104 104),Z5608,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2783 u120 120),Z7091,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3255 127),(R (R Z7459 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4381,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5141,Z1412,Z1412⟩,⟨Z2243,Z6054,Z2243,Z2243⟩⟩,⟨⟨Z194,Z3498,Z194,Z194⟩,⟨Z962,Z4739,Z962,Z962⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5286 u39 39) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6342 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z354,Z3758,Z354,Z354⟩,⟨Z1147,Z4854,Z1147,Z1147⟩,⟨Z1826,Z5464,Z1826,Z1826⟩,⟨(R u49 Z2579 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z509,Z4075,Z509,Z509⟩,⟨(R u29 Z1266 29),Z5005,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨(R u56 (R u40 Z2859 40) 56),(R (R Z7293 u16 16) u80 80),(R u56 (R u40 Z2859 40) 56),(R u56 (R u40 Z2859 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,(R (R Z7486 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z719 u80 80),Z4515,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5193 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z6142,Z2269,Z2269⟩⟩,⟨⟨Z264,Z3568,Z264,Z264⟩,⟨Z1001,Z4761,Z1001,Z1001⟩,⟨(R Z1658 u80 80),(R Z5330 u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6410,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z402 u104 104),Z3847,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1181,Z4912,Z1181,Z1181⟩,⟨Z1852,(R (R Z5513 u39 39) u103 103),Z1852,Z1852⟩,⟨Z2626,(R (R Z6934 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z539,Z4147,Z539,Z539⟩,⟨Z1335,(R Z5057 u84 84),Z1335,Z1335⟩,⟨Z2158,(R (R Z5717 u39 39) u103 103),Z2158,Z2158⟩,⟨(R Z2971 u62 62),(R (R Z7399 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,Z7510,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4557 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z6242,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z289,Z3617,Z289,Z289⟩,⟨(R u93 Z1083 93),(R Z4788 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,(R Z5375 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2511 113),(R Z6498 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z465,Z3978,Z465,Z465⟩,⟨Z1203,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1203,Z1203⟩,⟨(R u109 Z1906 109),(R (R Z5551 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6958 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z559,(R (R Z4222 u39 39) u103 103),Z559,Z559⟩,⟨Z1356,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1356,Z1356⟩,⟨Z2183,(R (R Z5789 u39 39) u103 103),Z2183,Z2183⟩,⟨(R u127 Z3038 127),(R (R Z7418 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3199 126),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u65 Z23 65)⟩,⟨Z601,(R Z4294 u84 84),Z601,Z601⟩,⟨Z1395,Z5118,Z1395,Z1395⟩,⟨Z2223,Z6002,Z2223,Z2223⟩⟩,⟨⟨Z172,Z3456,(R Z7622 u64 64),Z172⟩,⟨(R Z930 u84 84),(R (R Z4629 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1556 29),Z5258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z331,Z3710,Z331,Z331⟩,⟨Z1133,Z4829,Z1133,Z1133⟩,⟨(R Z1813 u103 103),Z5436,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z497,(R (R Z4019 u39 39) u103 103),Z497,Z497⟩,⟨Z1230,Z4982,Z1230,Z1230⟩,⟨Z1975,Z5618,Z1975,Z1975⟩,⟨(R u127 Z2828 127),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7470 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4392 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1451,(R (R Z5149 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u60 Z2248 60),Z6078,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z982,(R (R Z4743 u39 39) u103 103),Z982,Z982⟩,⟨(R (R Z1628 u28 28) u64 64),Z5298,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u40 Z360 40),Z3762,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1158,Z4863,Z1158,Z1158⟩,⟨(R u40 Z1830 40),(R (R Z5473 u39 39) u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2590 49),(R Z6807 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,(R (R Z4091 u39 39) u103 103),Z518,Z518⟩,⟨(R u93 Z1287 93),Z5015,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,(R (R Z7300 u16 16) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨Z87,Z3335,(R Z7490 u28 28),Z87⟩,⟨Z724,(R (R Z4521 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1483 29),(R Z5198 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2275,(R (R Z6174 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z273,Z3574,Z273,Z273⟩,⟨(R Z1011 u28 28),Z4771,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6434,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z406,Z3856,Z406,Z406⟩,⟨Z1186,Z4916,Z1186,Z1186⟩,⟨Z1859,Z5523,Z1859,Z1859⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z6940 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z544,Z4164,Z544,Z544⟩,⟨Z1342,Z5061,Z1342,Z1342⟩,⟨Z2164,(R (R Z5725 u39 39) u103 103),Z2164,Z2164⟩,⟨(R u126 Z2989 126),(R (R Z7404 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3403,(R Z7516 u28 28),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4567,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5226,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2307 45),Z6258,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z293,Z3632,Z293,Z293⟩,⟨Z1107,(R Z4792 u84 84),Z1107,Z1107⟩,⟨Z1753,(R Z5383 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,⟨Z1207,Z4954,Z1207,Z1207⟩,⟨Z1930,(R (R Z5560 u39 39) u103 103),Z1930,Z1930⟩,⟨(R Z2731 u125 125),(R (R Z7069 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z563,Z4231,Z563,Z563⟩,⟨Z1360,Z5088,Z1360,Z1360⟩,⟨Z2187,Z5797,Z2187,Z2187⟩,⟨Z3045,(R (R (R Z7423 u16 16) u28 28) u80 80),Z3045,Z3045⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3066 60),(R (R Z7429 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z574,(R Z4258 u84 84),Z574,Z574⟩,⟨(R Z1381 u28 28),(R (R Z5094 u39 39) u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2197,Z5838,Z2197,Z2197⟩⟩,⟨⟨Z139,Z3427,Z7527,Z139⟩,⟨Z896,Z4595,Z896,Z896⟩,⟨(R u93 Z1529 93),Z5237,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),Z6286,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z298,Z3641,Z298,Z298⟩,⟨Z1117,Z4802,Z1117,Z1117⟩,⟨Z1761,(R Z5397 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2521 113),(R Z6567 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z480,Z3994,Z480,Z480⟩,⟨Z1212,Z4960,Z1212,Z1212⟩,⟨Z1943,Z5589,Z1943,Z1943⟩,⟨(R u126 Z2768 126),(R (R Z7076 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R Z3208 u125 125) 126),(R (R Z7447 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z612 u80 80),Z4326,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1404,Z5129,Z1404,Z1404⟩,⟨Z2236,Z6030,Z2236,Z2236⟩⟩,⟨⟨Z182,Z3467,Z7654,Z182⟩,⟨Z941,Z4655,Z941,Z941⟩,⟨(R u93 Z1581 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6327 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z347,Z3722,Z347,Z347⟩,⟨Z1139,Z4840,Z1139,Z1139⟩,⟨(R u40 Z1819 40),Z5448,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2555 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z4028,Z502,Z502⟩,⟨(R (R Z1250 u84 84) u120 120),Z4993,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u40 Z2045 40),(R (R Z5627 u39 39) u103 103),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u56 Z2844 56),Z7203,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z3306 126),(R (R Z7475 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z693 u16 16),(R (R Z4439 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5160,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),(R (R Z6111 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z247,Z3530,Z247,Z247⟩,⟨Z988,Z4753,Z988,Z988⟩,⟨Z1637,(R Z5317 u84 84),Z1637,Z1637⟩,⟨(R u109 Z2421 109),Z6378,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u40 Z372 40),Z3774,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1170,(R (R Z4878 u39 39) u103 103),Z1170,Z1170⟩,⟨(R u40 Z1835 40),(R (R Z5482 u39 39) u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2605 113),Z6849,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z525,Z4099,Z525,Z525⟩,⟨Z1315,Z5024,Z1315,Z1315⟩,⟨Z2133,(R (R Z5681 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u113 Z2939 113),Z7336,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z7496,(R u1 Z92 1)⟩,⟨Z767,Z4529,Z767,Z767⟩,⟨(R u93 Z1489 93),(R Z5203 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2289 u124 124),Z6198,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z282,Z3591,Z282,Z282⟩,⟨(R u29 Z1050 29),(R (R Z4776 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,(R Z5364 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z6458,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1196,Z4930,Z1196,Z1196⟩,⟨(R Z1867 u104 104),Z5532,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6949,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z550,Z4198,Z550,Z550⟩,⟨Z1348,Z5066,Z1348,Z1348⟩,⟨Z2175,(R (R Z5753 u39 39) u103 103),Z2175,Z2175⟩,⟨Z2999,(R (R Z7409 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z588 u16 16) u28 28),(R Z4278 u84 84),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z5103,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2210,(R (R Z5970 u16 16) u80 80),Z2210,Z2210⟩⟩,⟨⟨Z161,Z3434,(R Z7556 u64 64),Z161⟩,⟨Z906,(R (R Z4621 u39 39) u103 103),Z906,Z906⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5242,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2322 109),(R (R Z6299 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z308,Z3647,Z308,Z308⟩,⟨Z1122,Z4808,Z1122,Z1122⟩,⟨(R Z1787 u39 39),Z5420,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),(R Z6599 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z486,Z4003,Z486,Z486⟩,⟨(R u56 Z1216 56),Z4969,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1967,Z5599,Z1967,Z1967⟩,⟨(R u126 Z2778 126),Z7083,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3244 127),(R (R Z7455 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z616 u80 80),Z4348,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,Z5133,Z1409,Z1409⟩,⟨Z2240,(R (R Z6043 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨(R Z191 u84 84),Z3493,(R Z7781 u64 64),(R Z191 u84 84)⟩,⟨Z958,(R Z4735 u84 84),Z958,Z958⟩,⟨(R u93 Z1591 93),Z5279,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z351 u103 103),Z3737,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1144,Z4850,Z1144,Z1144⟩,⟨(R u40 Z1823 40),Z5457,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2575,(R (R Z6786 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z506,(R Z4058 u84 84),Z506,Z506⟩,⟨Z1254,Z4997,Z1254,Z1254⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5653,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u56 (R u40 Z2852 40) 56),Z7232,(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3320,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z714,(R (R Z4482 u39 39) u103 103),Z714,Z714⟩,⟨(R u29 Z1471 29),Z5172,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2259 60),(R Z6126 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z261,Z3563,Z261,Z261⟩,⟨Z995,Z4757,Z995,Z995⟩,⟨(R Z1655 u80 80),(R Z5322 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6399 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨Z1178,Z4907,Z1178,Z1178⟩,⟨Z1846,Z5494,Z1846,Z1846⟩,⟨(R u113 Z2615 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z533,Z4132,Z533,Z533⟩,⟨(R Z1329 u28 28),Z5036,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2152,(R (R Z5709 u39 39) u103 103),Z2152,Z2152⟩,⟨(R u60 Z2950 60),(R Z7382 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,Z7505,(R u1 Z103 1)⟩,⟨(R Z773 u80 80),Z4553,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),Z5211,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),Z6237,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z286,Z3614,Z286,Z286⟩,⟨(R u93 Z1076 93),(R Z4785 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1734,(R Z5368 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6486,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,(R Z4941 u84 84),Z1200,Z1200⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6954,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,Z4216,Z556,Z556⟩,⟨Z1353,(R Z5074 u84 84),Z1353,Z1353⟩,⟨Z2180,(R (R Z5763 u39 39) u103 103),Z2180,Z2180⟩,⟨(R u60 Z3009 60),(R (R Z7414 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3195 126),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u65 Z20 65)⟩,⟨Z594,(R (R (R Z4284 u39 39) u84 84) u103 103),Z594,Z594⟩,⟨Z1391,Z5108,Z1391,Z1391⟩,⟨Z2218,(R Z5986 u28 28),Z2218,Z2218⟩⟩,⟨⟨Z165,Z3452,(R Z7586 u28 28),Z165⟩,⟨Z927,(R (R Z4626 u39 39) u103 103),Z927,Z927⟩,⟨Z1553,(R (R Z5250 u39 39) u103 103),Z1553,Z1553⟩,⟨Z2329,(R (R (R Z6307 u16 16) u28 28) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z323 u39 39),Z3691,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1128,Z4821,Z1128,Z1128⟩,⟨Z1800,Z5426,Z1800,Z1800⟩,⟨(R u49 Z2531 49),Z6658,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z492,Z4010,Z492,Z492⟩,⟨(R u56 Z1220 56),Z4973,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z1972 u104 104),(R (R Z5609 u39 39) u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,(R Z7117 u64 64),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 (R Z3258 u125 125) 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4382,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,Z5142,Z1440,Z1440⟩,⟨(R u60 Z2245 60),(R Z6058 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3500,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z979,Z4740,Z979,Z979⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5287 u39 39) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2382,(R (R Z6343 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z356,Z3759,Z356,Z356⟩,⟨Z1148,Z4859,Z1148,Z1148⟩,⟨Z1827,(R (R Z5465 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z511,Z4079,Z511,Z511⟩,⟨(R u29 Z1267 29),Z5007,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),Z5658,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7295 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3327,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R Z720 u80 80),Z4517,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5194 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2270,Z6146,Z2270,Z2270⟩⟩,⟨⟨Z265,Z3569,Z265,Z265⟩,⟨Z1002,(R Z4768 u84 84),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2484 u80 80),Z6414,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3850,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1182,(R (R Z4913 u39 39) u103 103),Z1182,Z1182⟩,⟨Z1853,Z5516,Z1853,Z1853⟩,⟨Z2628,(R (R (R Z6935 u16 16) u28 28) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z541,(R (R Z4158 u39 39) u103 103),Z541,Z541⟩,⟨Z1336,Z5058,Z1336,Z1336⟩,⟨Z2159,Z5718,Z2159,Z2159⟩,⟨(R u126 Z2978 126),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R Z7511 u64 64),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4558 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6246,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z290,Z3618,Z290,Z290⟩,⟨Z1091,(R Z4789 u84 84),Z1091,Z1091⟩,⟨Z1749,(R Z5376 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R Z6510 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3980,Z466,Z466⟩,⟨Z1204,(R Z4947 u84 84),Z1204,Z1204⟩,⟨(R Z1920 u103 103),Z5552,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),Z6994,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z560,(R (R Z4223 u39 39) u103 103),Z560,Z560⟩,⟨Z1357,(R Z5081 u84 84),Z1357,Z1357⟩,⟨Z2184,(R (R Z5790 u39 39) u103 103),Z2184,Z2184⟩,⟨(R u127 Z3042 127),(R (R Z7419 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3202 126),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u65 Z24 65)⟩,⟨Z605,Z4313,Z605,Z605⟩,⟨Z1396,(R (R Z5119 u39 39) u103 103),Z1396,Z1396⟩,⟨Z2224,Z6006,Z2224,Z2224⟩⟩,⟨⟨Z174,Z3458,(R Z7636 u28 28),Z174⟩,⟨(R Z931 u84 84),(R (R Z4630 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),(R (R Z6315 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z332,Z3715,Z332,Z332⟩,⟨Z1134,(R (R Z4830 u39 39) u103 103),Z1134,Z1134⟩,⟨(R Z1814 u103 103),Z5438,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z498,(R (R Z4020 u39 39) u103 103),Z498,Z498⟩,⟨Z1235,(R (R Z4983 u39 39) u103 103),Z1235,Z1235⟩,⟨(R Z1976 u104 104),Z5619,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2831 127),(R (R Z7193 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R Z3263 u125 125) 127),(R (R Z7471 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4402,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5151,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2249,Z6086,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z983 u84 84),Z4744,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5313 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2409 109),Z6354,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u40 Z363 40),Z3763,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1160,(R (R Z4868 u39 39) u103 103),Z1160,Z1160⟩,⟨(R u40 Z1831 40),Z5474,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2591 49),Z6811,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,(R (R Z4092 u39 39) u103 103),Z519,Z519⟩,⟨(R u93 Z1292 93),Z5016,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z5673,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z88,Z3337,Z7491,Z88⟩,⟨(R Z745 u16 16),(R (R Z4522 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5199 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2277,Z6178,Z2277,Z2277⟩⟩,⟨⟨Z275,Z3575,Z275,Z275⟩,⟨(R Z1014 u28 28),Z4772,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5352 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,Z4922,Z1187,Z1187⟩,⟨Z1860,(R (R Z5524 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z6944 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z545,Z4172,Z545,Z545⟩,⟨Z1343,Z5062,Z1343,Z1343⟩,⟨Z2165,(R (R Z5726 u39 39) u103 103),Z2165,Z2165⟩,⟨(R u126 Z2990 126),(R (R Z7405 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,Z7522,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4589 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z6266,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z294,Z3633,Z294,Z294⟩,⟨Z1108,(R Z4793 u84 84),Z1108,Z1108⟩,⟨Z1755,(R Z5384 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6542,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z475,(R Z3988 u84 84),Z475,Z475⟩,⟨(R u56 Z1208 56),Z4955,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u40 Z1935 40),(R (R Z5561 u39 39) u103 103),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2734,(R (R Z7070 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z564,Z4232,Z564,Z564⟩,⟨Z1374,Z5089,Z1374,Z1374⟩,⟨Z2188,Z5802,Z2188,Z2188⟩,⟨(R Z3049 u124 124),(R (R Z7424 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3073 60) u64 64),(R (R Z7430 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z580,(R Z4260 u84 84),Z580,Z580⟩,⟨(R Z1382 u28 28),Z5095,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2198,Z5954,Z2198,Z2198⟩⟩,⟨⟨Z141,Z3428,Z7532,Z141⟩,⟨Z898,Z4596,Z898,Z898⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5238,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2318 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z299,Z3642,Z299,Z299⟩,⟨Z1118,Z4804,Z1118,Z1118⟩,⟨Z1762,(R Z5398 u84 84),Z1762,Z1762⟩,⟨Z2522,Z6574,Z2522,Z2522⟩⟩,⟨⟨Z482,Z3996,Z482,Z482⟩,⟨Z1213,Z4961,Z1213,Z1213⟩,⟨Z1956,(R (R Z5590 u39 39) u103 103),Z1956,Z1956⟩,⟨(R u126 Z2769 126),(R (R Z7080 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R Z3209 u125 125) 126),(R (R Z7451 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z613 u80 80),Z4331,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1406,(R (R Z5130 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2237,Z6034,Z2237,Z2237⟩⟩,⟨⟨Z185,Z3488,Z7748,Z185⟩,⟨Z953,Z4656,Z953,Z953⟩,⟨(R u93 Z1582 93),Z5272,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z348 u103 103),Z3724,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1140,(R (R Z4841 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1820,Z5449,Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,⟨(R Z1251 u120 120),(R (R Z4994 u39 39) u103 103),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5632,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u56 (R u40 Z2846 40) 56),Z7205,(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R (R Z7477 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z694 u16 16),Z4450,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5165 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,Z6114,Z2255,Z2255⟩⟩,⟨⟨Z250,Z3531,Z250,Z250⟩,⟨Z990,Z4754,Z990,Z990⟩,⟨Z1639,(R Z5318 u84 84),Z1639,Z1639⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6386,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z380,Z3801,Z380,Z380⟩,⟨Z1172,Z4884,Z1172,Z1172⟩,⟨(R u40 Z1836 40),(R (R Z5483 u39 39) u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2612 113),(R Z6855 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,⟨Z1316,(R (R Z5029 u39 39) u103 103),Z1316,Z1316⟩,⟨Z2136,(R (R Z5682 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2942 u125 125),Z7338,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3353,Z7497,(R u1 Z99 1)⟩,⟨Z768,Z4531,Z768,Z768⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2291 u124 124),Z6210,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z283,Z3593,Z283,Z283⟩,⟨(R u29 Z1051 29),Z4777,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1729,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1729,Z1729⟩,⟨(R u49 Z2505 49),Z6466,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1197,Z4932,Z1197,Z1197⟩,⟨Z1868,Z5533,Z1868,Z1868⟩,⟨(R (R Z2678 u84 84) u124 124),Z6950,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z551,Z4200,Z551,Z551⟩,⟨Z1349,Z5067,Z1349,Z1349⟩,⟨Z2176,Z5754,Z2176,Z2176⟩,⟨(R u60 Z3003 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u1 Z16 1)⟩,⟨(R (R Z590 u16 16) u28 28),(R Z4280 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1388,Z5104,Z1388,Z1388⟩,⟨Z2211,Z5974,Z2211,Z2211⟩⟩,⟨⟨Z162,Z3437,(R Z7567 u28 28),Z162⟩,⟨Z907,(R (R Z4623 u39 39) u103 103),Z907,Z907⟩,⟨(R u93 Z1534 93),Z5247,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z314,Z3649,Z314,Z314⟩,⟨Z1124,Z4814,Z1124,Z1124⟩,⟨(R Z1788 u39 39),(R (R Z5423 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),Z6630,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z488,Z4006,Z488,Z488⟩,⟨(R u56 Z1217 56),Z4970,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1968,(R (R Z5600 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2779,Z7089,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3245 127),(R (R Z7456 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z617 u80 80),Z4350,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,Z5139,Z1410,Z1410⟩,⟨Z2241,Z6046,Z2241,Z2241⟩⟩,⟨⟨(R Z192 u84 84),Z3495,Z7818,(R Z192 u84 84)⟩,⟨Z959,Z4736,Z959,Z959⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5280,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6339 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z352 u103 103),Z3741,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1145,(R (R Z4851 u39 39) u103 103),Z1145,Z1145⟩,⟨(R u40 Z1824 40),Z5458,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2576 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z507,Z4064,Z507,Z507⟩,⟨(R u29 Z1255 29),Z5003,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5654,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u56 Z2853 56),(R (R Z7247 u28 28) u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,(R (R Z7484 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z715,(R (R Z4483 u39 39) u103 103),Z715,Z715⟩,⟨(R u29 Z1472 29),Z5173,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2261 60),Z6130,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z262,Z3564,Z262,Z262⟩,⟨Z996,Z4758,Z996,Z996⟩,⟨(R Z1656 u80 80),(R Z5328 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2467,Z6402,Z2467,Z2467⟩⟩,⟨⟨(R Z400 u80 80),Z3830,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1179,Z4909,Z1179,Z1179⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6903,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z534,Z4134,Z534,Z534⟩,⟨(R Z1330 u28 28),Z5037,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2156,Z5711,Z2156,Z2156⟩,⟨(R u60 Z2961 60),(R Z7394 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,Z7506,(R u1 Z104 1)⟩,⟨(R Z774 u80 80),Z4555,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),Z5213,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),Z6238,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z287,Z3615,Z287,Z287⟩,⟨(R u93 Z1077 93),(R Z4786 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,(R Z5373 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6487,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,⟨Z1201,(R Z4942 u84 84),Z1201,Z1201⟩,⟨(R u45 Z1879 45),Z5537,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2705,Z6955,Z2705,Z2705⟩⟩,⟨⟨Z557,Z4219,Z557,Z557⟩,⟨Z1354,(R Z5077 u84 84),Z1354,Z1354⟩,⟨Z2181,Z5769,Z2181,Z2181⟩,⟨(R Z3025 u63 63),(R (R Z7416 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3196 126),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z599,(R Z4286 u84 84),Z599,Z599⟩,⟨Z1393,Z5109,Z1393,Z1393⟩,⟨Z2219,Z5990,Z2219,Z2219⟩⟩,⟨⟨Z166,Z3454,Z7612,Z166⟩,⟨Z928,(R (R Z4627 u39 39) u103 103),Z928,Z928⟩,⟨(R u29 Z1554 29),Z5252,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z328,Z3707,Z328,Z328⟩,⟨Z1131,Z4827,Z1131,Z1131⟩,⟨Z1811,Z5434,Z1811,Z1811⟩,⟨(R u49 Z2532 49),Z6666,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z495,Z4012,Z495,Z495⟩,⟨(R u56 Z1221 56),Z4974,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1973 u104 104),Z5612,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2791 56),(R (R Z7188 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7468 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4386,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z5143,Z1442,Z1442⟩,⟨Z2246,Z6062,Z2246,Z2246⟩⟩,⟨⟨(R u65 Z221 65),Z3501,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z980,Z4741,Z980,Z980⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R u45 Z2383 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u40 Z357 40),Z3760,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1154,(R (R Z4860 u39 39) u103 103),Z1154,Z1154⟩,⟨Z1828,Z5466,Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z6795 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,⟨(R u93 Z1281 93),(R (R Z5013 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2089 45),(R (R Z5664 u39 39) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2895 49),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R Z721 u80 80),Z4519,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1476 29),(R Z5196 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2272,Z6154,Z2272,Z2272⟩⟩,⟨⟨Z267,Z3570,Z267,Z267⟩,⟨Z1005,Z4769,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5333 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6422,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3854,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1183,Z4914,Z1183,Z1183⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6937 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z542,(R (R Z4159 u39 39) u103 103),Z542,Z542⟩,⟨Z1337,Z5059,Z1337,Z1337⟩,⟨Z2160,Z5719,Z2160,Z2160⟩,⟨(R u126 Z2979 126),(R (R Z7401 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R Z7512 u28 28),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4559 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),Z5217,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2304 45),(R Z6250 u28 28),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z291,Z3619,Z291,Z291⟩,⟨Z1095,(R Z4790 u84 84),Z1095,Z1095⟩,⟨Z1750,(R Z5377 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2513 113),(R Z6518 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z470,Z3982,Z470,Z470⟩,⟨(R u56 Z1205 56),Z4952,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z7017,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z561,(R (R Z4224 u39 39) u103 103),Z561,Z561⟩,⟨Z1358,(R Z5082 u84 84),Z1358,Z1358⟩,⟨Z2185,(R (R Z5791 u39 39) u103 103),Z2185,Z2185⟩,⟨(R u127 Z3043 127),(R (R Z7421 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R Z3205 u125 125) 126),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z606,Z4314,Z606,Z606⟩,⟨Z1400,Z5120,Z1400,Z1400⟩,⟨Z2225,Z6014,Z2225,Z2225⟩⟩,⟨⟨Z176,Z3460,(R Z7637 u28 28),Z176⟩,⟨(R Z932 u84 84),(R (R Z4631 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z334,Z3716,Z334,Z334⟩,⟨Z1135,Z4831,Z1135,Z1135⟩,⟨Z1815,Z5443,Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z499,Z4022,Z499,Z499⟩,⟨Z1241,Z4985,Z1241,Z1241⟩,⟨(R u40 Z2041 40),Z5620,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7195 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u126 Z3293 126) 127),(R (R Z7472 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z671,Z4423,Z671,Z671⟩,⟨(R Z1462 u124 124),(R (R Z5157 u39 39) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2250 60),Z6094,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3508,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z984 u84 84),Z4745,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5314 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6358 u28 28),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z365,Z3764,Z365,Z365⟩,⟨Z1166,Z4869,Z1166,Z1166⟩,⟨Z1832,Z5475,Z1832,Z1832⟩,⟨(R u113 Z2602 113),(R Z6833 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z521,Z4094,Z521,Z521⟩,⟨(R u93 Z1293 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5674,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3339,Z7492,(R u1 Z89 1)⟩,⟨(R Z746 u16 16),(R (R Z4523 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z6182,Z2279,Z2279⟩⟩,⟨⟨Z276,Z3578,Z276,Z276⟩,⟨(R Z1015 u28 28),Z4773,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6446 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1190,Z4923,Z1190,Z1190⟩,⟨Z1864,Z5525,Z1864,Z1864⟩,⟨(R u60 Z2648 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z546,(R Z4190 u84 84),Z546,Z546⟩,⟨Z1344,Z5063,Z1344,Z1344⟩,⟨Z2166,(R (R Z5727 u39 39) u103 103),Z2166,Z2166⟩,⟨(R u126 Z2991 126),(R (R Z7406 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,Z7524,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4590 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5228,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),Z6270,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z295,Z3635,Z295,Z295⟩,⟨Z1111,(R Z4794 u84 84),Z1111,Z1111⟩,⟨Z1756,(R Z5385 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6546,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z476,Z3990,Z476,Z476⟩,⟨Z1209,Z4957,Z1209,Z1209⟩,⟨(R u40 Z1936 40),Z5566,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u56 Z2737 56),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨Z1375,Z5090,Z1375,Z1375⟩,⟨Z2189,(R (R Z5817 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u60 Z3054 60),(R (R Z7425 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7431 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z586 u16 16) u28 28),(R Z4274 u84 84),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),Z5096,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,Z5958,Z2199,Z2199⟩⟩,⟨⟨Z146,Z3432,Z7533,Z146⟩,⟨Z900,Z4599,Z900,Z900⟩,⟨(R u93 Z1531 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2319 109),(R (R Z6295 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z300,Z3644,Z300,Z300⟩,⟨Z1119,(R (R Z4805 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1763,(R Z5403 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6578,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z483,Z3998,Z483,Z483⟩,⟨(R u56 Z1214 56),Z4967,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1957,Z5591,Z1957,Z1957⟩,⟨Z2770,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3242 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R Z614 u80 80),(R (R Z4340 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1407,Z5131,Z1407,Z1407⟩,⟨Z2238,Z6038,Z2238,Z2238⟩⟩,⟨⟨(R Z188 u84 84),Z3489,Z7749,(R Z188 u84 84)⟩,⟨Z954,Z4733,Z954,Z954⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5277 u39 39) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2360 109),(R (R Z6331 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z349 u103 103),Z3733,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1142,Z4842,Z1142,Z1142⟩,⟨Z1821,Z5455,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z4031,Z504,Z504⟩,⟨(R (R Z1252 u84 84) u120 120),Z4995,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5633,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u56 Z2847 56),Z7208,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R Z695 u16 16),Z4469,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5166 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2256 60),Z6118,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z255,Z3536,Z255,Z255⟩,⟨Z992,Z4755,Z992,Z992⟩,⟨Z1650,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1650,Z1650⟩,⟨Z2435,Z6394,Z2435,Z2435⟩⟩,⟨⟨Z382,Z3813,Z382,Z382⟩,⟨Z1175,Z4904,Z1175,Z1175⟩,⟨(R u40 Z1837 40),Z5488,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z530,(R Z4126 u84 84),Z530,Z530⟩,⟨Z1327,(R (R Z5030 u39 39) u103 103),Z1327,Z1327⟩,⟨Z2150,Z5688,Z2150,Z2150⟩,⟨Z2946,(R Z7342 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3355,(R Z7501 u28 28),(R u1 Z100 1)⟩,⟨(R Z771 u80 80),Z4533,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),Z6218,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z284,Z3594,Z284,Z284⟩,⟨(R u29 Z1057 29),Z4779,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1730,(R Z5366 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z6470,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1198,(R Z4938 u84 84),Z1198,Z1198⟩,⟨(R Z1869 u104 104),(R (R Z5534 u39 39) u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6952,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z554,Z4203,Z554,Z554⟩,⟨Z1350,Z5068,Z1350,Z1350⟩,⟨Z2177,(R (R Z5761 u39 39) u103 103),Z2177,Z2177⟩,⟨(R u60 Z3007 60),(R (R Z7411 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 (R u29 Z3124 29) 45),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1389,Z5106,Z1389,Z1389⟩,⟨Z2212,Z5978,Z2212,Z2212⟩⟩,⟨⟨Z163,Z3439,(R Z7581 u28 28),Z163⟩,⟨Z908,(R (R Z4624 u39 39) u103 103),Z908,Z908⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5248,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2326 109),(R (R Z6303 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z317,Z3651,Z317,Z317⟩,⟨Z1125,Z4815,Z1125,Z1125⟩,⟨Z1789,Z5424,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6638,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z489,Z4007,Z489,Z489⟩,⟨Z1218,(R (R Z4971 u39 39) u103 103),Z1218,Z1218⟩,⟨Z1969,Z5603,Z1969,Z1969⟩,⟨(R u126 Z2780 126),Z7090,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3246 127),(R (R Z7457 u16 16) u80 80),Z35⟩,⟨(R u45 (R u29 Z628 29) 45),Z4352,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,(R (R Z5140 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2242,Z6050,Z2242,Z2242⟩⟩,⟨⟨(R Z193 u84 84),Z3496,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z960,Z4738,Z960,Z960⟩,⟨(R u93 Z1593 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨Z1146,Z4852,Z1146,Z1146⟩,⟨(R u40 Z1825 40),Z5459,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2578 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z508,Z4071,Z508,Z508⟩,⟨(R u29 Z1260 29),(R (R Z5004 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 (R Z2052 u39 39) 40),(R (R Z5655 u39 39) u103 103),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨(R u56 (R u40 Z2856 40) 56),(R Z7277 u64 64),(R u56 (R u40 Z2856 40) 56),(R u56 (R u40 Z2856 40) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨(R Z718 u80 80),Z4494,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),Z5178,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2262 60),Z6134,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z263,Z3566,Z263,Z263⟩,⟨Z999,(R (R Z4760 u39 39) u103 103),Z999,Z999⟩,⟨(R Z1657 u80 80),(R Z5329 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2473,(R Z6406 u28 28),Z2473,Z2473⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3835,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1180,Z4910,Z1180,Z1180⟩,⟨Z1848,Z5512,Z1848,Z1848⟩,⟨(R u113 Z2617 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z536,Z4144,Z536,Z536⟩,⟨(R Z1333 u28 28),Z5042,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2157,Z5712,Z2157,Z2157⟩,⟨(R u60 Z2962 60),(R (R Z7398 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,Z7508,(R u65 Z115 65)⟩,⟨Z776,Z4556,Z776,Z776⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5214 u39 39) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2300 45),Z6239,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z288,Z3616,Z288,Z288⟩,⟨(R u93 Z1082 93),(R Z4787 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2510 113),(R Z6494 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,⟨Z1202,(R Z4943 u84 84),Z1202,Z1202⟩,⟨(R u109 Z1905 109),Z5546,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6956,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z558,Z4220,Z558,Z558⟩,⟨Z1355,(R Z5079 u84 84),Z1355,Z1355⟩,⟨Z2182,Z5774,Z2182,Z2182⟩,⟨(R u127 Z3037 127),(R (R Z7417 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 Z3198 126),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z600,(R Z4290 u84 84),Z600,Z600⟩,⟨Z1394,Z5110,Z1394,Z1394⟩,⟨Z2222,Z5994,Z2222,Z2222⟩⟩,⟨⟨Z167,Z3455,(R Z7617 u64 64),Z167⟩,⟨Z929,(R (R Z4628 u39 39) u103 103),Z929,Z929⟩,⟨(R u29 Z1555 29),Z5253,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R (R Z6311 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z329,Z3708,Z329,Z329⟩,⟨Z1132,Z4828,Z1132,Z1132⟩,⟨(R Z1812 u103 103),(R (R Z5435 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6690,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,⟨Z1229,Z4980,Z1229,Z1229⟩,⟨(R Z1974 u104 104),(R (R Z5617 u39 39) u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2794 56),(R (R Z7190 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7469 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4390 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,Z5148,Z1445,Z1445⟩,⟨Z2247,Z6066,Z2247,Z2247⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z981,Z4742,Z981,Z981⟩,⟨(R (R Z1627 u16 16) u28 28),Z5293,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2386 45),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z359,Z3761,Z359,Z359⟩,⟨Z1155,Z4862,Z1155,Z1155⟩,⟨(R u40 Z1829 40),Z5468,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2589 49),Z6799,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z516,(R (R Z4090 u39 39) u103 103),Z516,Z516⟩,⟨(R u93 Z1286 93),Z5014,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2095 45),Z5667,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2902 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,Z7489,(R u65 Z71 65)⟩,⟨Z722,Z4520,Z722,Z722⟩,⟨(R u29 Z1477 29),(R Z5197 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z6170,Z2273,Z2273⟩⟩,⟨⟨Z270,Z3572,Z270,Z270⟩,⟨Z1008,Z4770,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5335 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6426,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3855,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1184,Z4915,Z1184,Z1184⟩,⟨Z1858,Z5522,Z1858,Z1858⟩,⟨(R u60 Z2637 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z543,(R (R Z4160 u39 39) u103 103),Z543,Z543⟩,⟨Z1341,Z5060,Z1341,Z1341⟩,⟨Z2162,Z5720,Z2162,Z2162⟩,⟨Z2982,(R (R Z7402 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,(R Z7515 u28 28),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4560 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5224,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2305 45),Z6254,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z292,Z3620,Z292,Z292⟩,⟨Z1101,(R (R (R Z4791 u39 39) u84 84) u103 103),Z1101,Z1101⟩,⟨Z1751,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2514 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3983,Z471,Z471⟩,⟨Z1206,Z4953,Z1206,Z1206⟩,⟨(R u40 Z1925 40),(R (R Z5559 u39 39) u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2720 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z562,Z4227,Z562,Z562⟩,⟨Z1359,(R Z5083 u84 84),Z1359,Z1359⟩,⟨Z2186,Z5796,Z2186,Z2186⟩,⟨(R u127 Z3044 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R Z3206 u125 125) 126),(R (R Z7444 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z607,Z4317,Z607,Z607⟩,⟨Z1401,Z5122,Z1401,Z1401⟩,⟨Z2230,Z6018,Z2230,Z2230⟩⟩,⟨⟨Z178,Z3462,Z7643,Z178⟩,⟨(R Z933 u84 84),(R (R Z4632 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1567 29),Z5261,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),(R (R Z6323 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z340,Z3718,Z340,Z340⟩,⟨Z1136,Z4833,Z1136,Z1136⟩,⟨(R Z1817 u103 103),Z5445,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z500,Z4023,Z500,Z500⟩,⟨(R Z1248 u84 84),Z4986,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R (R Z5625 u39 39) u103 103),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u56 Z2841 56),(R (R Z7196 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R u126 Z3294 126) 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z688,Z4427,Z688,Z688⟩,⟨(R (R Z1463 u84 84) u124 124),Z5158,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),Z6106,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3512,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z985 u84 84),Z4751,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5315 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2412 109),Z6362,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u40 Z366 40),Z3765,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1167,(R (R Z4876 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1833,Z5476,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6841,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,Z4095,Z522,Z522⟩,⟨Z1304,Z5022,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5675,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3341,Z7494,(R u1 Z90 1)⟩,⟨(R Z747 u16 16),(R (R Z4524 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5201 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2283,Z6186,Z2283,Z2283⟩⟩,⟨⟨Z277,Z3579,Z277,Z277⟩,⟨Z1042,Z4774,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5356 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6450 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1193,Z4926,Z1193,Z1193⟩,⟨(R Z1865 u104 104),Z5526,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6946,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z547,(R Z4192 u84 84),Z547,Z547⟩,⟨Z1346,Z5064,Z1346,Z1346⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨Z2992,(R (R Z7407 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,Z7525,(R u65 Z129 65)⟩,⟨Z883,(R (R Z4591 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1527 93),Z5229,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),Z6278,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z296,Z3637,Z296,Z296⟩,⟨Z1114,Z4799,Z1114,Z1114⟩,⟨Z1759,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6554,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z477,Z3991,Z477,Z477⟩,⟨(R u56 Z1210 56),(R (R Z4958 u39 39) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u40 Z1937 40),Z5567,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u56 Z2750 56),(R (R Z7073 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z567,(R Z4254 u84 84),Z567,Z567⟩,⟨Z1376,Z5091,Z1376,Z1376⟩,⟨Z2191,(R (R Z5818 u39 39) u103 103),Z2191,Z2191⟩,⟨(R u60 Z3055 60),(R (R Z7427 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35490 ok35490)
