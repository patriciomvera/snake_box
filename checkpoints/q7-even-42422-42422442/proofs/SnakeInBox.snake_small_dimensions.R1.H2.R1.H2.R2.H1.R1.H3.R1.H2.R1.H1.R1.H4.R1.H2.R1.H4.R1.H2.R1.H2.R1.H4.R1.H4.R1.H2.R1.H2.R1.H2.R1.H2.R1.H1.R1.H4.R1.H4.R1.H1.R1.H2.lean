import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s29635 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 878307490923020316) (lf 9002983999846767853648) (lf 155653)) (node (lf 131403519221927) (lf 9371729710346070769708) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 1130512367516958732) (lf 130306155323533) (lf 130306155323533)) (node (lf 1990771) (lf 9076861010750892507148) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 1008913530995081268) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855638) (lf 7527136368864564609070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1130534360165761072) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 1153035863883120662) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14429642899) (lf 1008918479804039244) (lf 14429642899) (lf 14429642899)) (node (lf 12953559221) (lf 1008905280094470196) (lf 12953559221) (lf 12953559221)) (node (lf 1135030266232406172) (lf 828739301008310280) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3309863) (lf 7674674293757002055728) (lf 3309863) (lf 3309863))) (node (node (lf 12282290311) (lf 9297942725255005323292) (lf 12282290311) (lf 12282290311)) (node (lf 14430052551) (lf 9371954901322555981888) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 972891874627551240) (lf 15638257863) (lf 15638257863)) (node (lf 3391835) (lf 1153035866164822072) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 85769423708188) (lf 1153056758496673872) (lf 7158066364012550996100)) (node (lf 62126769446959) (lf 7527136367765052981292) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040681615) (lf 1130493676355878932) (lf 16040681615) (lf 16040681615)) (node (lf 139104664576181) (lf 1153018271159943182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1006739465) (lf 1008913531129298998) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 9298077843139431333934) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 891820483057057819) (lf 5973401673) (lf 5973401673)) (node (lf 141304358953199) (lf 9076590807967389319204) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 138546787287107) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 7896107283534492270646) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 936831191234035720) (lf 827427) (lf 827427)) (node (lf 3522869) (lf 8560181059691454447664) (lf 3522869) (lf 3522869))) (node (node (lf 127555698294950) (lf 8264961085922410414108) (lf 127555698294950) (lf 127555698294950)) (node (lf 57729796874309) (lf 1008918473160163404) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1099008059235991560) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 9002902928456405270596) (lf 3309929) (lf 3309929)))) (node (node (node (lf 882795696851353733) (lf 1008900880973979692) (lf 9076870070726705397868) (lf 882795696851353733)) (node (lf 16308953267) (lf 963864884029325356) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 1130537656955863062) (lf 15101206733) (lf 15101206733)) (node (lf 1144050111280365782) (lf 1153052356020912142) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1543675923) (lf 1008911880586788928) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 7084369478396991160372) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 1130537660177088582) (lf 1007711) (lf 1007711)) (node (lf 141304157438144) (lf 1153035864822644772) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1556622) (lf 1135030264486920288) (lf 1556622) (lf 1556622)) (node (lf 141300197744817) (lf 9298122883533751631926) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 891809487940616200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 9002983982254581809200) (lf 3522881) (lf 3522881))) (node (node (lf 59926403915789) (lf 9298059818845317169180) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 123152819290196) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307497500845) (lf 6789194529629104635916) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424633) (lf 9003056050843736145988) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13356032135) (lf 1135002774548742190) (lf 13356032135) (lf 13356032135)) (node (lf 134702322458773) (lf 810743596075876398) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1130504672680280102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693418338862825560) (lf 9076861015148939018260) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12147925139) (lf 963880284506996808) (lf 12147925139) (lf 12147925139)) (node (lf 2056383) (lf 900818887158333492) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 140751984877656) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 9002839861568947552294) (lf 3277079) (lf 3277079))) (node (node (lf 12148121765) (lf 7527046286976412385308) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 7896125303430559924288) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 140749836845064) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 7969876246530466807864) (lf 3457357) (lf 3457357))) (node (node (lf 8707709976289488486564) (lf 9371909845535072895004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162629) (lf 137999849668616) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 7674737324360576057356) (lf 17114718439) (lf 17114718439)) (node (lf 3473791) (lf 8707836089169320017990) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 918820090991370268) (lf 8781695128555888640080) (lf 1204357)) (node (lf 131403384938639) (lf 7896017206044386557996) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 1130534357749841932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 1153055654421626892) (lf 16443662515) (lf 16443662515))) (node (node (lf 774704907278172292) (lf 1135014320561684532) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669491) (lf 864786793483468846) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 140749300523056) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653533) (lf 6494001601647080685604) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118209782145159) (lf 1135019267223158860) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 1144013269855240244) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1098955282677071880) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 9076626843361478115376) (lf 3440941) (lf 3440941))) (node (node (lf 12416508069) (lf 7527082315773431414812) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 1008916274136907848) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1098992666072973320) (lf 16040911015) (lf 16040911015)) (node (lf 3375457) (lf 9003074058645175894072) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 1135014318951071772) (lf 1153051261475323992) (lf 2483101701)) (node (lf 7583703085) (lf 864785693971841068) (lf 7583703085) (lf 7583703085)) (node (lf 130855844003982) (lf 1130537656821645332) (lf 130855844003982) (lf 130855844003982)) (node (lf 138554908754100) (lf 9002893891570336563214) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 401423) (lf 1144021519950659638) (lf 401423) (lf 401423)) (node (lf 4362543157) (lf 1135002771931168814) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 972885277557686299) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153061709118619838) (lf 1153022670682914852) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 85837127663780156267462668) (lf 1008923977362178134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 9371846809433940754486) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 891802890870751240) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 9076689893756261417008) (lf 3506487) (lf 3506487))) (node (node (lf 3154468875) (lf 7379562406379015110684) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 8265105227498765598796) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 140753863868424) (lf 16040943787) (lf 16040943787)) (node (lf 3244399) (lf 8560226106682844512324) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2617319431) (lf 107213927350316) (lf 9076897093423981297774) (lf 2617319431)) (node (lf 31339638579221) (lf 8265105209906579554348) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 1144050110474928310) (lf 7674584206371291693076) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12013723795) (lf 105560633008192) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 8264961099116549947444) (lf 516147) (lf 516147)) (node (lf 679963) (lf 1130531063778312272) (lf 679963) (lf 679963)) (node (lf 3482023) (lf 1153055656032239652) (lf 3482023) (lf 3482023))) (node (node (lf 794689) (lf 138549404860528) (lf 794689) (lf 794689)) (node (lf 9445602264933595545776) (lf 9371954895824997842998) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258181) (lf 1062946276330831880) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 8781695110963702595632) (lf 3342661) (lf 3342661))) (node (node (lf 90673421238059478307651596) (lf 8265060165114212745244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 1144052852273938516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1067481769849749676) (lf 8707655913298387664908) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3219847) (lf 1153051260133146692) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 864790088998453300) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 9297969756748374245422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1130531060959739942) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 7674584207470803320854) (lf 1024123) (lf 1024123))) (node (node (lf 12147925125) (lf 109964249923656) (lf 12147925125) (lf 12147925125)) (node (lf 1126004373065187498) (lf 7896125296833490157620) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 7674737338654227218470) (lf 3473693) (lf 3473693))) (node (node (lf 15369412773) (lf 774704905331245084) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 9371864829330008408128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1044942872669356040) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 9076680890955053170744) (lf 3391829) (lf 3391829))) (node (node (lf 26941189349415) (lf 1134992876326748188) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947140) (lf 138001997414408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 7969930265536739541004) (lf 62129856946257) (lf 62129856946257)) (node (lf 774704902311346204) (lf 8707908146763358076998) (lf 774704902311346204) (lf 774704902311346204))))) (node (node (node (node (lf 1204359) (lf 107212853379100) (lf 8781713142954398154832) (lf 1204359)) (node (lf 8781505959783715651726) (lf 7084369473998944649260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1130493675953225742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 7674584203072756809742) (lf 2007157) (lf 2007157))) (node (node (lf 918828892453707908) (lf 878307492667850806) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135801968418983) (lf 8265042160611307880494) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068054) (lf 1130517868027969592) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445872513899808129212) (lf 7231916400593078714404) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14564139157) (lf 117653516222531) (lf 14564139157) (lf 14564139157)) (node (lf 16980091053) (lf 864791189650931766) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474257) (lf 828740400519954440) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 7969876242132420296752) (lf 3359023) (lf 3359023))) (node (node (lf 15637880999) (lf 810733702350274588) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 963880278936961096) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1062968266563715080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490145) (lf 1153052358839484472) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 783720897659125804) (lf 1153055659521900632) (lf 4630683653)) (node (lf 12953460911) (lf 8265042159511796252716) (lf 12953460911) (lf 12953460911)) (node (lf 5436448841) (lf 792716001010737174) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 9002947934765865107470) (lf 2023543) (lf 2023543))) (node (node (lf 5435924489) (lf 918839882200670272) (lf 5435924489) (lf 5435924489)) (node (lf 12416639157) (lf 9298122879135705120814) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687688) (lf 1130537660042870852) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304359002305) (lf 8707755005684329529380) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 120956816359564) (lf 1135024762163740739) (lf 120956816359564) (lf 120956816359564)) (node (lf 17114325175) (lf 918834387058524214) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 140748494503944) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 8707800048277673082928) (lf 3391803) (lf 3391803))) (node (node (lf 15772000427) (lf 8265006121918684200988) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 1008918474234003532) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722662957) (lf 9076464693983683182604) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408241) (lf 9076734940747651481668) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617434119) (lf 819750800632234030) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864341) (lf 1008900882047959084) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1130517866685792292) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913337) (lf 9076680871163843870740) (lf 7986913337) (lf 7986913337))) (node (node (lf 1220629) (lf 1144019869408149568) (lf 1220629) (lf 1220629)) (node (lf 417819) (lf 7379562419573154644020) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 1107999865461932059) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 7305703377987562766374) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 139646433361987) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901296) (lf 7527172407557188288576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 140749299908616) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 1153051258790969392) (lf 3293511) (lf 3293511))) (node (node (lf 130303739125901) (lf 963856087936303132) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874766045382) (lf 1135024762163953750) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1957999) (lf 7969822179145682452492) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 7969930297422576746566) (lf 3441021) (lf 3441021)))) (node (node (node (lf 909820592747806859) (lf 918833290969448500) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339772796967) (lf 7527091332868290822190) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 1130538757541249062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072827) (lf 7674638250666331865110) (lf 2072827) (lf 2072827))) (node (node (lf 1252047976952643590) (lf 1144024267454660680) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362575901) (lf 963869282075836468) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 140754334613612) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 9076734924254977064998) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 6715398554930970476572) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1135012667535818816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 140750642249736) (lf 7047274535) (lf 7047274535)) (node (lf 3359063) (lf 9002902921859335503928) (lf 3359063) (lf 3359063))) (node (node (lf 61026049810471) (lf 6715398563727063498796) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939107644646129676) (lf 138004547862536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856716849) (lf 9076734909961325903884) (lf 62129856716849) (lf 62129856716849)) (node (lf 878297595318222876) (lf 9076861042636729712710) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 9003083079038570184784) (lf 1335435)) (node (lf 35737416622125) (lf 8264961094718503436332) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730823) (lf 1130517865209397262) (lf 16040730823) (lf 16040730823)) (node (lf 8389566517) (lf 7231916388498450808846) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745222791) (lf 100061195821110) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 918829987132964910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1130534360702631992) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 8560081973902582349860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14497022102) (lf 123158389325908) (lf 14497022102) (lf 14497022102)) (node (lf 4362592311) (lf 9298023804341949300790) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652184) (lf 1107963581577674760) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506479) (lf 9076680886557006659632) (lf 3506479) (lf 3506479))) (node (node (lf 15637881009) (lf 7379517370382741323804) (lf 15637881009) (lf 15637881009)) (node (lf 57730333745223) (lf 1135017065582559304) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 1062977062656868360) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309923) (lf 7674737355146901635140) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221601413) (lf 900814488306475052) (lf 9076861061328427384936) (lf 13221601413)) (node (lf 3691421747) (lf 918828887621337132) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1130512368188047382) (lf 6510223433) (lf 6510223433)) (node (lf 7986667575) (lf 9002983963562884136974) (lf 7986667575) (lf 7986667575))) (node (node (lf 663561) (lf 107215269298240) (lf 663561) (lf 663561)) (node (lf 12953526453) (lf 9371954891426951331886) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 1130522267014070342) (lf 1007709) (lf 1007709)) (node (lf 141304291885248) (lf 8707800041680603316260) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 12819030159) (lf 123152819290179) (lf 12819030159) (lf 12819030159)) (node (lf 1581121) (lf 100063075008566) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 936839987327189000) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 1153035865627951152) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131685) (lf 900805693018800156) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 1144026463994773580) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 7969732107153134878732) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506545) (lf 9002983993249698086980) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11208351879) (lf 1008901984982138926) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 1144008871808729132) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1130537657895387172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852597337) (lf 9002947938064399990804) (lf 7852597337) (lf 7852597337))) (node (node (lf 46732801187861) (lf 918844288233209928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 8265006135112823734324) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130531064315183192) (lf 2056403) (lf 2056403)) (node (lf 3391755) (lf 9002803832771928522790) (lf 3391755) (lf 3391755))) (node (node (lf 10773132750418740527108) (lf 6641602571436743295004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 900825486107148352) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 972878680487821320) (lf 16443580645) (lf 16443580645)) (node (lf 3457353) (lf 1153055656837546032) (lf 3457353) (lf 3457353))) (node (node (lf 130304812916909) (lf 1144000075715477532) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925323) (lf 1144037459111051360) (lf 1925323) (lf 1925323)) (node (lf 13503584177088541573222) (lf 7674728317161321299980) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3359103) (lf 9002947965552190685254) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5167751181) (lf 107214463991860) (lf 5167751181) (lf 5167751181)) (node (lf 65424633258023) (lf 819750797209681966) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038389123694614) (lf 1130512369932877872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 7674728322658879438870) (lf 2072701) (lf 2072701))) (node (node (lf 1499287) (lf 112155823800387) (lf 1499287) (lf 1499287)) (node (lf 8389107765) (lf 1144013269855010868) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1130538762775740532) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 1153052357631524902) (lf 3162407) (lf 3162407))) (node (node (lf 10847144912193109418018) (lf 783712102706954268) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027664485213765386246) (lf 9298122889031309770816) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 1062958370958917640) (lf 7986798631) (lf 7986798631)) (node (lf 3539287) (lf 8707800052675719594040) (lf 3539287) (lf 3539287))) (node (node (lf 91277957880799342247591950) (lf 7895990184446622285868) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 17181925384) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129454063665) (lf 9002983962463372509196) (lf 62129454063665) (lf 62129454063665)) (node (lf 819740898585133084) (lf 1153056757825585222) (lf 819740898585133084) (lf 819740898585133084)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213452828) (lf 9076770976141740277840) (lf 77978150488493595035746308)) (node (lf 131404458762415) (lf 7084360466799689891884) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 1130522263121756172) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 1153051256375050252) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479093893) (lf 98966986162228) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104703966975552176150) (lf 864786791604420654) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 1130537658700693552) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 9002983967960930648086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159239) (lf 112161125695564) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 9298167918430513791028) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 936825693675814920) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 7969822198936891752496) (lf 3326247) (lf 3326247))) (node (node (lf 15503515783) (lf 9371729701549977747484) (lf 15503515783) (lf 15503515783)) (node (lf 118210990497927) (lf 1135012667536048192) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1044949469739221000) (lf 15638257831) (lf 15638257831)) (node (lf 3440987) (lf 8707836081472738623544) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 107212853608476) (lf 8707908156658962727000) (lf 1089541)) (node (lf 7583703087) (lf 864785692092792876) (lf 7583703087) (lf 7583703087)) (node (lf 16040648847) (lf 1130494775867523092) (lf 16040648847) (lf 16040648847)) (node (lf 139104664461493) (lf 7231952417295469838350) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 122893) (lf 100066497790006) (lf 122893) (lf 122893)) (node (lf 35737953558581) (lf 963865983540953134) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288981) (lf 1130512371275055172) (lf 6510288981) (lf 6510288981)) (node (lf 141304358953151) (lf 1153018272636338212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1946329101) (lf 138551552344148) (lf 1946329101) (lf 1946329101)) (node (lf 8523341871) (lf 8265042165009354391606) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 792723697592205320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 8707755012281399296048) (lf 3359031) (lf 3359031))) (node (node (lf 127555698294948) (lf 819740901605031964) (lf 127555698294948) (lf 127555698294948)) (node (lf 44535120437257) (lf 112157702914124) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1108015258624950280) (lf 16040960235) (lf 16040960235)) (node (lf 3342697) (lf 9076689904751377694788) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 1008913530458210348) (lf 1153052362329145452) (lf 1105927)) (node (lf 8929043885775664726162) (lf 1008900880974118956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 1130538756467507222) (lf 15101206729) (lf 15101206729)) (node (lf 1144050111280365750) (lf 1153055654555844622) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10134659219) (lf 1008911876090257472) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 7379517383576880857140) (lf 499763) (lf 499763)) (node (lf 778267) (lf 1130538759688732742) (lf 778267) (lf 778267)) (node (lf 3187075) (lf 9076861023945032040484) (lf 3187075) (lf 3187075))) (node (node (lf 12751913102) (lf 1144037461594194016) (lf 12751913102) (lf 12751913102)) (node (lf 141300197728433) (lf 9371909859828724056118) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 936845484885409800) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 9076770958549554233392) (lf 3547567) (lf 3547567))) (node (node (lf 90671650296583557193433100) (lf 9371846795140289593372) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035269) (lf 1135030259721961556) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 7305703363693911605260) (lf 139104127393965) (lf 139104127393965)) (node (lf 3449251) (lf 9076843027138708570180) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989884648439812) (lf 1135002771931029550) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 7896017207143898185774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1130511269750145062) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862825528) (lf 9076897043945958047764) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 99516339626131) (lf 1008916280780783688) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 8265042163909842763828) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 140754334449752) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 1153022670817132582) (lf 3375389) (lf 3375389))) (node (node (lf 11611185285) (lf 774704903452196892) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 8265060184905422045248) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 891820483057057800) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 8560172056890246201400) (lf 3490125) (lf 3490125))) (node (node (lf 8707709976289488486540) (lf 1008892085954936860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 138000520839176) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 8707754992490189996044) (lf 17114718383) (lf 17114718383)) (node (lf 3506559) (lf 9002983994349209714758) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 918841536836894748) (lf 9003056057440805912656) (lf 1335429)) (node (lf 7010555477762724118670) (lf 8264952087519248678956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1130537656284774412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 1153003977508569102) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095354028164) (lf 1144013269854871604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107859607) (lf 9298023799943902789678) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 140754334122032) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131228) (lf 7674593222366639472676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416376981) (lf 1135019264605519939) (lf 12416376981) (lf 12416376981)) (node (lf 12685058205) (lf 9372080995515052818484) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 1107962482066030600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 1153022671488221232) (lf 3457325) (lf 3457325))) (node (node (lf 15637733541) (lf 810733700471226396) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453701) (lf 109958679658568) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 1107999865461932040) (lf 16577781959) (lf 16577781959)) (node (lf 3408225) (lf 9076861034940148318264) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 1144003926019784732) (lf 9003083083436616695896) (lf 4630585349)) (node (lf 7583834161) (lf 9298023798844391161900) (lf 7583834161) (lf 7583834161)) (node (lf 130855441318030) (lf 1130538756333289492) (lf 130855441318030) (lf 130855441318030)) (node (lf 134706416615604) (lf 1153029266276384782) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 663567) (lf 900825483422752832) (lf 663567) (lf 663567)) (node (lf 1405158271937331252) (lf 1144009971320127534) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272279) (lf 1130522266879852612) (lf 15101272279) (lf 15101272279)) (node (lf 1153061709118554302) (lf 7674728330355460833316) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 103914386137229) (lf 117658683834454) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 918834385179476022) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 936838887815544840) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 1153030368069730352) (lf 3522871) (lf 3522871))) (node (node (lf 7181033515) (lf 7527136358968959959068) (lf 7181033515) (lf 7181033515)) (node (lf 57730333810761) (lf 963882477960216652) (lf 57730333810761) (lf 57730333810761)) (node (lf 15772246187) (lf 140753998102536) (lf 15772246187) (lf 15772246187)) (node (lf 3285391) (lf 8707800059272789360708) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 1135001675037114412) (lf 1153055660998295662) (lf 4764803079)) (node (lf 64324987412501) (lf 963864885774172204) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 1130504672546062372) (lf 16309215443) (lf 16309215443)) (node (lf 9372058511608756486326) (lf 7674638249566820237332) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14161207443) (lf 1135012670153392192) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 819754095744565300) (lf 516139) (lf 516139)) (node (lf 1007691) (lf 1130533262801600592) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 1153056755543883812) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 138546787516483) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1135007169977909302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 1071953475719790600) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 8781713125362212110384) (lf 3162439) (lf 3162439))) (node (node (lf 90673421238059478307602444) (lf 918820093407363100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 972891882211819716) (lf 1008923971792142422) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1135037413930401964) (lf 9002803818478277361676) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3375485) (lf 1153052359644790852) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624254603) (lf 878307492533633076) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 9371756733043346669614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1130534359494672422) (lf 65426915254295) (lf 65426915254295)) (node (lf 1040507) (lf 6494001593950499291158) (lf 1040507) (lf 1040507))) (node (node (lf 99516339626117) (lf 1135017068199903304) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1130538761970434152) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 1153030367398641702) (lf 3490077) (lf 3490077))) (node (node (lf 99517413499013) (lf 9297933718055750565916) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 963875879145603136) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1062957271447273480) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1153029269094957112) (lf 3424597) (lf 3424597))) (node (node (lf 26941189316623) (lf 1144000075715706908) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 138002668584968) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946225) (lf 8707800028486463782924) (lf 62129856946225) (lf 62129856946225)) (node (lf 878296495806578716) (lf 9003056051943247773766) (lf 878296495806578716) (lf 878296495806578716))))) (node (node (node (node (lf 1335431) (lf 963859940924637212) (lf 9003074071839315427408) (lf 1335431)) (node (lf 8781505959783715618958) (lf 7527091331768779194412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 1130504671069667342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566579) (lf 7969732108252646506510) (lf 8389566579) (lf 8389566579))) (node (node (lf 1171471) (lf 900819991971561526) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 900815590502498350) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108004270018969750) (lf 1130522266074546232) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9335178535360133824700) (lf 7305703376888051138596) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12349259924) (lf 117660831105108) (lf 12349259924) (lf 12349259924)) (node (lf 16980091037) (lf 7896071254737473241142) (lf 16980091037) (lf 16980091037)) (node (lf 141302345441489) (lf 972855590743293960) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408175) (lf 8707746005082144538672) (lf 3408175) (lf 3408175))) (node (node (lf 12416589989) (lf 9297969746852769595420) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852103) (lf 9371909869724328706120) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 1098997064119549960) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 9076897063737167347768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 810742501865848876) (lf 1153056759033544792) (lf 4630814725)) (node (lf 12953460909) (lf 900814490990870572) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 792716006044074006) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896951) (lf 9076734911060837531662) (lf 7986896951) (lf 7986896951))) (node (node (lf 401421) (lf 918841539252813888) (lf 401421) (lf 401421)) (node (lf 12953526455) (lf 9371909855430677545006) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 1130538759554515012) (lf 778333) (lf 778333)) (node (lf 141304358772929) (lf 1153030367264423972) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 120958896808084) (lf 1144031961552699459) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564847) (lf 9298077847537477845046) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 792724797103849480) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 8781587024572645507120) (lf 3473723) (lf 3473723))) (node (node (lf 11745452171) (lf 864776897878818844) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 9298167931624653324364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930637) (lf 6493992581253686394892) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441009) (lf 1153035866970128452) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4764917767) (lf 864786796906020910) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 9298167914032467279916) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 1130522264732368932) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815065) (lf 7674737328758622568468) (lf 7986815065) (lf 7986815065))) (node (node (lf 46731190509587) (lf 1144019866924638272) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124558540946620442) (lf 7527136372163099492404) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 1107999865797787728) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 7674638259462424887334) (lf 3260681) (lf 3260681))) (node (node (lf 1400995) (lf 1144052854756982908) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 900825484228100160) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 882806686598234120) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 9076870037741356564528) (lf 3342663) (lf 3342663))) (node (node (lf 97318390243469) (lf 1008892084881096732) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874766045380) (lf 1144031961552912470) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 62129856929839) (lf 8707691942095406694412) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473789) (lf 8560226107782356140102) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1155085) (lf 918833285130903604) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 819750795330633774) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 140754334040102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 9076590800270807924758) (lf 2089211) (lf 2089211))) (node (node (lf 10256777044238822162438) (lf 1144024264971190339) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389140541) (lf 1008905279020630068) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1130537662861443182) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 1153035864956862502) (lf 3227941) (lf 3227941))) (node (node (lf 30239724199943) (lf 7084333436405832597532) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026930679425286276) (lf 1144019866924777536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 936857579513495560) (lf 7449927751) (lf 7449927751)) (node (lf 3408215) (lf 1153030368606601272) (lf 3408215) (lf 3408215))) (node (node (lf 61026049777679) (lf 7084333445201925619756) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 138004682096648) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 1153035863212032012) (lf 62129722695761) (lf 62129722695761)) (node (lf 810737553593761820) (lf 1153051260267364422) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1597579) (lf 1008892084880957468) (lf 9076870055333542608976) (lf 1597579)) (node (lf 3288719405) (lf 819749697698054188) (lf 3288719405) (lf 3288719405)) (node (lf 14027382927) (lf 1130522263255973902) (lf 14027382927) (lf 14027382927)) (node (lf 7852564533) (lf 7969786151448175050766) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171591) (lf 963877534855512118) (lf 1171591) (lf 1171591)) (node (lf 9076653869361651925158) (lf 7896125293534955274286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1130537659237564472) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902398014) (lf 8707655926492527198244) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14497022100) (lf 10939662420) (lf 14497022100) (lf 14497022100)) (node (lf 4362592303) (lf 9371810780636921724982) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 140747017928712) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375413) (lf 1153029268558086192) (lf 3375413) (lf 3375413))) (node (node (lf 101166882275492) (lf 7527091322972686172188) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964745) (lf 1144024264971518024) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 1099005860212703240) (lf 15638257865) (lf 15638257865)) (node (lf 3342691) (lf 7969885260326791331908) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11074183301) (lf 918828892922937388) (lf 1153051262549065832) (lf 11074183301)) (node (lf 12282405043) (lf 7896125292435443646508) (lf 12282405043) (lf 12282405043)) (node (lf 7583965257) (lf 1130522263792844822) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 1153040261392826382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5436219401) (lf 963875884313002048) (lf 5436219401) (lf 5436219401)) (node (lf 12953526453) (lf 1135002771931398190) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 1130531063107223622) (lf 761883) (lf 761883)) (node (lf 1157564759124213952) (lf 8781587017975575740452) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12751913102) (lf 123158389456992) (lf 12751913102) (lf 12751913102)) (node (lf 4362543153) (lf 1135007169977679926) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 140748628738056) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 8560262124484747264048) (lf 3408193) (lf 3408193))) (node (node (lf 26941055082509) (lf 7896107269240841109532) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013063) (lf 9372081008709192351820) (lf 119311039013063) (lf 119311039013063)) (node (lf 110016824868412175078228012) (lf 8781388846397831544844) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3252619) (lf 9076770969544670511172) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 1008901980485607470) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 9372080991117006307372) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 1130538757407031332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597305) (lf 1153035863748902932) (lf 7852597305) (lf 7852597305))) (node (node (lf 10182981059645083369476) (lf 109956800512067) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 864790092018352180) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1130533263338471512) (lf 2056395) (lf 2056395)) (node (lf 3457297) (lf 9076590809066900946982) (lf 3457297) (lf 3457297))) (node (node (lf 10773348927599370608674) (lf 6715389547731715719196) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 9298059838636526469184) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1044936275599491080) (lf 15638241477) (lf 15638241477)) (node (lf 3375437) (lf 1153056756349190192) (lf 3375437) (lf 3375437))) (node (node (lf 130304007577741) (lf 8265105201110486532124) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663115) (lf 9372081019704308629600) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 7969876222341210996748) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3383707) (lf 9076734941847163109446) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293049483) (lf 963869282075697204) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633159703) (lf 9297978763947629002798) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 1130517867491098672) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347548) (lf 7674737329858134196246) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1761431) (lf 963882476215304259) (lf 1761431) (lf 1761431)) (node (lf 4094009373) (lf 8265105214304626065460) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 140754334679156) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 1153055656166457382) (lf 3211559) (lf 3211559))) (node (node (lf 10847144907794593103878) (lf 7895990175650529263644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 9371909865326282195008) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1098987168514752520) (lf 6912794663) (lf 6912794663)) (node (lf 3178841) (lf 8781587028970692018232) (lf 3178841) (lf 3178841))) (node (node (lf 91277957943850287122169870) (lf 8264925065921484406828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 1130494775330652172) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 9076770938758344933388) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 878301993364799516) (lf 8560262142076933308496) (lf 878301993364799516) (lf 878301993364799516)))))) (node (node (node (node (node (lf 1106053) (lf 900827138327379996) (lf 1153040265822011472) (lf 1106053)) (node (lf 131403519221903) (lf 7379508371979579588652) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 1130531059214909452) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 9076870017950147264524) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 98963563241524) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407757334) (lf 7896071250339426730030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1130538758212337712) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 1153052356557783062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 112157702848579) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 9371954894725486215220) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 972854491231649800) (lf 8523620447) (lf 8523620447)) (node (lf 3375405) (lf 8707691961886615994416) (lf 3375405) (lf 3375405))) (node (node (lf 8486322024707295297670) (lf 7084360458003596869660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 1144019866925006912) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 1062963868517138440) (lf 16577847527) (lf 16577847527)) (node (lf 3490139) (lf 1153040264211398712) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 1134996726765027356) (lf 9003056061838852423768) (lf 872488965)) (node (lf 4362477613) (lf 7896071249239915102252) (lf 4362477613) (lf 4362477613)) (node (lf 130855844004038) (lf 1130504671472320532) (lf 130855844004038) (lf 130855844004038)) (node (lf 138554908754148) (lf 7969822180245194080270) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 122889) (lf 1135007172595253302) (lf 122889) (lf 122889)) (node (lf 3825655861) (lf 1008901980485746734) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 936856480001851419) (lf 5973385289) (lf 5973385289)) (node (lf 141304358887615) (lf 7674674287159932289060) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6241361941) (lf 139646433132611) (lf 6241361941) (lf 6241361941)) (node (lf 12953575607) (lf 900819988549009462) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 828752495148040200) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 8781541988576371720240) (lf 3408183) (lf 3408183))) (node (node (lf 1400875) (lf 9297978754052024352796) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 1135019264605585484) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 140753326931976) (lf 15906726091) (lf 15906726091)) (node (lf 3244397) (lf 1153030369411907652) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1006706695) (lf 94568939651116) (lf 1153055660864077932) (lf 1006706695)) (node (lf 1482805) (lf 94565516869676) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 140747555692566) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144050111280234678) (lf 1153056754067488782) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 7527091336166825705524) (lf 499755) (lf 499755)) (node (lf 680011) (lf 140754334302278) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 1153051257985663012) (lf 3293443) (lf 3293443))) (node (node (lf 532509) (lf 1144037459110920259) (lf 532509) (lf 532509)) (node (lf 141300197695665) (lf 1008906379606097974) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315726437) (lf 972874282441244680) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 1153040263674527792) (lf 3195205) (lf 3195205))) (node (node (lf 90673421238059478307651620) (lf 918820091528314908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906181) (lf 1144037459110920276) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135037413930598604) (lf 7674638245168773726220) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3506553) (lf 1153049061109858372) (lf 3506553) (lf 3506553)))) (node (node (node (lf 80396297311661228071944203) (lf 819754099167117364) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130512369261789222) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 1153055654958497812) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10537312389) (lf 109962102440008) (lf 10537312389) (lf 10537312389)) (node (lf 2056371) (lf 9298059832039456702516) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 1130533264412213352) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 7674728331454972461094) (lf 3391773) (lf 3391773))) (node (node (lf 15369347237) (lf 7895981168451274506268) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 918839884616663104) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 936856480001851400) (lf 16443547845) (lf 16443547845)) (node (lf 3539277) (lf 8707746009480191049784) (lf 3539277) (lf 3539277))) (node (node (lf 8707709974640019669132) (lf 9298167905236374257692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 138001057775624) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 9076689873965052117004) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539327) (lf 9076770970644182138950) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 89620667334684) (lf 9076843033735778336848) (lf 1597573)) (node (lf 8781505959783715651750) (lf 810742498443296812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1130538755796418572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 6493992582353198022670) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 864791194952532022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669479) (lf 9371810776238875213870) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004270019068102) (lf 1130511270958104632) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445872513900345131196) (lf 1153012775078117412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563860629) (lf 1135019269370642508) (lf 14563860629) (lf 14563860629)) (node (lf 16980091061) (lf 7379562420672666271798) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 140746883694600) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506477) (lf 7305793455477668479024) (lf 3506477) (lf 3506477))) (node (node (lf 12416589991) (lf 7896017197248293535772) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 1135017065582329928) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 140751447654408) (lf 16577781927) (lf 16577781927)) (node (lf 3440993) (lf 1153051259327840312) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 1144000075715338268) (lf 1153052360986968152) (lf 2483134469)) (node (lf 11879702701) (lf 9371810775139363586092) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 140754333892628) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980596) (lf 1153030365788028942) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 106505) (lf 900827140743299136) (lf 106505) (lf 106505)) (node (lf 106115288719541) (lf 8265105211006091182126) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384969) (lf 1130531062973005892) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443678910) (lf 1153029267752779812) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 121506572181645) (lf 117655261069379) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 7896125297933001785398) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 972867685371379720) (lf 1876131) (lf 1876131)) (node (lf 3277113) (lf 7969930285327948841008) (lf 3277113) (lf 3277113))) (node (node (lf 11745468587) (lf 864776895999770652) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 9298122895628379537484) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 8707502790911056789516) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 8781587035567761784900) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2617368583) (lf 1135001672419401772) (lf 1153056760509939822) (lf 2617368583)) (node (lf 31339638464533) (lf 9298122878036193493036) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1130511269615927332) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 9002803822876323872788) (lf 7986913385) (lf 7986913385))) (node (node (lf 14161436819) (lf 1135012667535679552) (lf 14161436819) (lf 14161436819)) (node (lf 516123) (lf 9297978767246163886132) (lf 516123) (lf 516123)) (node (lf 614427) (lf 1130534362313244752) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 6789194543922755797030) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 138551552344176) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 1144014369366868022) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 1098975073886666760) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 9003074054247129382960) (lf 3211591) (lf 3211591))) (node (node (lf 97318390292645) (lf 9298077833243826683932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 9298167937122211463254) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298226494919463764140) (lf 7231952416195958210572) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391869) (lf 1153055658179723332) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476787339) (lf 900818886352986164) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 7084369475098456277038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1130537658029604902) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 7305658333195195957270) (lf 1007731) (lf 1007731))) (node (node (lf 810733704834072708) (lf 1135017065582231619) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575925) (lf 918833287546896436) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 140754334580840) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 8707800042780114944038) (lf 3522845) (lf 3522845))) (node (node (lf 125906229502117) (lf 9371720694350722990108) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 1008911876090396736) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449944167) (lf 1098986069003108360) (lf 7449944167) (lf 7449944167)) (node (lf 3473749) (lf 7674737348549831868472) (lf 3473749) (lf 3473749))) (node (node (lf 61026184060967) (lf 9372080982320913285148) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 138003205521416) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856913489) (lf 8781587004781436207116) (lf 62129856913489) (lf 62129856913489)) (node (lf 783715955829489692) (lf 9076843028238220197958) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1597575) (lf 963856087936163868) (lf 9076861048134287851600) (lf 1597575)) (node (lf 8781505959233624260750) (lf 819749695819005996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415751) (lf 1130511268139532302) (lf 14027415751) (lf 14027415751)) (node (lf 7852679221) (lf 1153011674090078222) (lf 7852679221) (lf 7852679221))) (node (node (lf 1171595) (lf 900819985864613942) (lf 1171595) (lf 1171595)) (node (lf 135802505322663) (lf 9298059828740921819182) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 1130531062167699512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 7674638258362913259556) (lf 2089087) (lf 2089087))) (node (node (lf 14496743572) (lf 123156241842260) (lf 14496743572) (lf 14496743572)) (node (lf 9298023808193998979228) (lf 8265006136212335362102) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214430691536) (lf 1062927584632881160) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3440943) (lf 8781532981377116962864) (lf 3440943) (lf 3440943))) (node (node (lf 15637815461) (lf 9371756723147742019612) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874311) (lf 9298167929425630068808) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 1108004263508508680) (lf 7047258185) (lf 7047258185)) (node (lf 3162467) (lf 1153055657374416952) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000375941) (lf 864785697394393132) (lf 8781713156148537688168) (lf 10000375941)) (node (lf 105564995961004) (lf 9298059827641410191404) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 1130500273559961622) (lf 6510223437) (lf 6510223437)) (node (lf 8523800663) (lf 1153035863346249742) (lf 8523800663) (lf 8523800663))) (node (node (lf 663565) (lf 105564055699520) (lf 663565) (lf 663565)) (node (lf 12953526455) (lf 1008901981559586862) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 140754334285892) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 7969930278730879074340) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 120958896808076) (lf 1144031966183538774) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 828753594659684360) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 9002947953457562779696) (lf 3522875) (lf 3522875))) (node (node (lf 8633859947400709554314) (lf 9298023790048298139676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 9371954907919625748556) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 7305649320498383061004) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457393) (lf 8560262135479863541828) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4765048839) (lf 864786790463569966) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 9371954890327439704108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1130531060825522212) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986815033) (lf 1153030366190682132) (lf 7986815033) (lf 7986815033))) (node (node (lf 46732801122323) (lf 1144021520621748288) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564861) (lf 864790090139303988) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130538760359821392) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 7969786164642314584102) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 1144052852273938499) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 7896107289032050409536) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 891813885987192840) (lf 6778560549) (lf 6778560549)) (node (lf 3408201) (lf 1153052358302613552) (lf 3408201) (lf 3408201))) (node (node (lf 130304007577765) (lf 85769423847452) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9372081014206750490710) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 8781478918390379118604) (lf 62129856897071) (lf 62129856897071)) (node (lf 3506557) (lf 8707800060372300988486) (lf 3506557) (lf 3506557)))) (node (node (node (lf 3020136461) (lf 98966985932852) (lf 3020136461) (lf 3020136461)) (node (lf 65424767508519) (lf 7896026214343152943150) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511405016791359471638) (lf 1130504673351368752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056435) (lf 7674674279463350894614) (lf 2056435) (lf 2056435))) (node (node (lf 1237139) (lf 1144024269602144328) (lf 1237139) (lf 1237139)) (node (lf 4094074925) (lf 98963563380788) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1130538762373087342) (lf 15101305037) (lf 15101305037)) (node (lf 3260709) (lf 9076861025044543668262) (lf 3260709) (lf 3260709))) (node (node (lf 56628540203047) (lf 7379481341585722294300) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 8265105220901695832128) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 972886377069330440) (lf 7449927719) (lf 7449927719)) (node (lf 3424599) (lf 7969930289725995352120) (lf 3424599) (lf 3424599))) (node (node (lf 91276186993368266130636814) (lf 7527055302971760164908) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 138005084798984) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695729) (lf 8560262104693537964044) (lf 62129722695729) (lf 62129722695729)) (node (lf 810733699330375708) (lf 1153052359779008582) (lf 810733699330375708) (lf 810733699330375708))))) (node (node (node (node (lf 1335443) (lf 1008913529384468508) (lf 9076897076931306881104) (lf 1335443)) (node (lf 62125695688749) (lf 9297978762848117375020) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730767) (lf 1130531059349127182) (lf 16040730767) (lf 16040730767)) (node (lf 7852433461) (lf 9002803819577788989454) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 8265060175009817395246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 1130538758749208632) (lf 5973401685) (lf 5973401685)) (node (lf 14093884496544365527102) (lf 8781442902787499622436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 237595) (lf 7516880963) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 7527172402059630149686) (lf 8523358271) (lf 8523358271)) (node (lf 140752589619408) (lf 747680004065902600) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391797) (lf 7674737344151785357360) (lf 3391797) (lf 3391797))) (node (node (lf 127555161342116) (lf 819740899725983772) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729259986953) (lf 9372081006510169096264) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 1108013059601661960) (lf 15638241481) (lf 15638241481)) (node (lf 3178857) (lf 8560181070686570725444) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221666949) (lf 918841537910636588) (lf 1153055660595642472) (lf 13221666949)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 7584096337) (lf 1130531059885998102) (lf 7584096337) (lf 7584096337)) (node (lf 140204310421687) (lf 9076861011850404134926) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 663601) (lf 963875879145463872) (lf 663601) (lf 663601)) (node (lf 1515701) (lf 1144009971320356910) (lf 1515701) (lf 1515701)) (node (lf 778323) (lf 1130533262130511942) (lf 778323) (lf 778323)) (node (lf 1157564759124213952) (lf 9002947946860493013028) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1228942) (lf 1135030262339436640) (lf 1228942) (lf 1228942)) (node (lf 11806208975238779568176) (lf 8265105215404137693238) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 828759092217905160) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 8707836077074692112432) (lf 3440961) (lf 3440961))) (node (node (lf 59926672416805) (lf 8265042150715703230492) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035271) (lf 1008923970718318676) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 9002749775282748817420) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375481) (lf 1153040265016705092) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208417415) (lf 1008913530592428078) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 6715425586424339398702) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 140754334023716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852466233) (lf 9076770943156391444500) (lf 7852466233) (lf 7852466233))) (node (node (lf 10182981059645553156100) (lf 109964249694280) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564851) (lf 9298023803242437673012) (lf 1564851) (lf 1564851)) (node (lf 137453719142602) (lf 1130537661385048152) (lf 137453719142602) (lf 137453719142602)) (node (lf 3277077) (lf 1153018272770555942) (lf 3277077) (lf 3277077))) (node (node (lf 10773348923200854310916) (lf 7084324429206577840156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1071957873766367240) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 7305793459875714990136) (lf 3391821) (lf 3391821))) (node (node (lf 130303739076749) (lf 963856089681149980) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1144052852273938544) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 9002893890470824935436) (lf 17114718443) (lf 17114718443)) (node (lf 3408255) (lf 1153035867104346182) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112710479093899) (lf 1008905283517022260) (lf 112710479093899) (lf 112710479093899)) (node (lf 93694038668630720082395158) (lf 9371765740242601426990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 1130522265537675312) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 1153030366324899862) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429905047) (lf 1008918477656555596) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 963869283820683316) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 140754334695542) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7231952435987167510576) (lf 3227943) (lf 3227943))) (node (node (lf 10847144912192639614982) (lf 8264925057125391384604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 1008911877164236864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1107994367903711240) (lf 16040927463) (lf 16040927463)) (node (lf 3211609) (lf 9002947957855609290808) (lf 3211609) (lf 3211609))) (node (node (lf 91277957943850287122137102) (lf 783720900679024684) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960662733) (lf 792710508485935116) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488242360368) (lf 8781713105571002810380) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 864780749122306076) (lf 8707836094666878156880) (lf 864780749122306076) (lf 864780749122306076)))))) (node (node (node (node (node (lf 1138821) (lf 918823944650850332) (lf 8707908152260916215888) (lf 1138821)) (node (lf 131403384971407) (lf 7527082324569524437036) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 1130533258238197772) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 9076897039547911536652) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552966797) (lf 1135006073083625524) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730988573316399126) (lf 8265006131814288850990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 140749299908635) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 1153055655092715542) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 112163273179212) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 1135006070466281524) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 1062926485121237000) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 9002839867066505691184) (lf 3391789) (lf 3391789))) (node (node (lf 11879637157) (lf 7379508363183486566428) (lf 11879637157) (lf 11879637157)) (node (lf 8486466154191170060422) (lf 9372081002112122585152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1071971067906097160) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 1153049060304551992) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 1134992876326379548) (lf 9003074076237361938520) (lf 1409359877)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 114362766901390) (lf 1130512368053829652) (lf 114362766901390) (lf 114362766901390)) (node (lf 1135041812513980596) (lf 1153022669206519822) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3288457225) (lf 1135007169977540662) (lf 3288457225) (lf 3288457225)) (node (lf 4362543159) (lf 95665028497454) (lf 4362543159) (lf 4362543159)) (node (lf 12691792317210438565960) (lf 1130517868833275972) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153061709118619886) (lf 7969822192339821985828) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 6241361933) (lf 1008923970718318659) (lf 6241361933) (lf 6241361933)) (node (lf 12953575599) (lf 9298059833138968330294) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 882795691481792520) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 9002902917461288992816) (lf 3424567) (lf 3424567))) (node (node (lf 3154485291) (lf 9371765730346996776988) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 1144026463994544204) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 140753461166088) (lf 15906726059) (lf 15906726059)) (node (lf 3162479) (lf 7969930296323065118788) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1543577607) (lf 94565516730412) (lf 1153056760375722092) (lf 1543577607)) (node (lf 31339638579237) (lf 1144008871808499756) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159329734856) (lf 140754333909014) (lf 123159329734856) (lf 123159329734856)) (node (lf 1112522164304265398) (lf 6493992585651732906004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161191059) (lf 105564055928896) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 819754093865517108) (lf 499739) (lf 499739)) (node (lf 1007699) (lf 1130522267685158992) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 1153052357497307172) (lf 3449251) (lf 3449251))) (node (node (lf 794653) (lf 1144037463741677664) (lf 794653) (lf 794653)) (node (lf 869299194305118384) (lf 9298167919530025418806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 1044931877552914440) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 8707908134668730171440) (lf 3293509) (lf 3293509))) (node (node (lf 90673421184014633310388236) (lf 7896125283639350624284) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668971721) (lf 138546787516500) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930598572) (lf 7969786150348663422988) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3187075) (lf 9076861041537218084932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597722763) (lf 864790095440904244) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 810743597954924590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1130522264866586662) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 6493992586751244533782) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 12147990677) (lf 109958679560259) (lf 12147990677) (lf 12147990677)) (node (lf 2056363) (lf 9371846808334429126708) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 1153029267886997542) (lf 3440925) (lf 3440925))) (node (node (lf 12148056197) (lf 8264916049926136627228) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 9298077853035035983936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 972885277557686280) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 9002893914660080746552) (lf 3375445) (lf 3375445))) (node (node (lf 1433647) (lf 9371954881531346681884) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 138001863180296) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 1153030365653811212) (lf 62129856946281) (lf 62129856946281)) (node (lf 774708756574732316) (lf 1153040265150922822) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1138823) (lf 85767544659996) (lf 1153049061915164752) (lf 1138823)) (node (lf 8781442908838841073806) (lf 9297969755648862617644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 140754333827084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 7231862345302922264590) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828892453707914) (lf 864791188510081078) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135802102669463) (lf 900815588623450158) (lf 135802102669463) (lf 135802102669463)) (node (lf 972895731106496662) (lf 1130512370469748792) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513900345000124) (lf 6789194542823244169252) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14564139159) (lf 1144026463994478659) (lf 14564139159) (lf 14564139159)) (node (lf 12684992669) (lf 7527136373262611120182) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 792711602964119560) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522861) (lf 7674728336952530599984) (lf 3522861) (lf 3522861))) (node (node (lf 15637815463) (lf 8264952078723155656732) (lf 15637815463) (lf 15637815463)) (node (lf 57729259987013) (lf 8265105225299742343240) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1044953867785797640) (lf 15503777959) (lf 15503777959)) (node (lf 3473761) (lf 9003083065844430651448) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483200005) (lf 1144021518205829148) (lf 9076897081329353392216) (lf 2483200005)) (node (lf 106114751783085) (lf 900814489111822380) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418185) (lf 1130494776001740822) (lf 62127843418185) (lf 62127843418185)) (node (lf 138554908639412) (lf 8707800029585975410702) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3288440841) (lf 918839888039215168) (lf 3288440841) (lf 3288440841)) (node (lf 12416639157) (lf 963865985285799982) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 1130533261996294212) (lf 15101272265) (lf 15101272265)) (node (lf 141304359002337) (lf 7674737337554715590692) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 103364630315148) (lf 1135024764781297750) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564855) (lf 8265060179407863906358) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 1098968476816801800) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 8560226095687728234544) (lf 3359035) (lf 3359035))) (node (node (lf 11611234443) (lf 7896071240443822080028) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 9371909871923351961676) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930661) (lf 8707529812508821061644) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375473) (lf 9002947964452679057476) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4764852231) (lf 1135014320024813612) (lf 1153056760912593012) (lf 4764852231)) (node (lf 64325255864357) (lf 9371909854331165917228) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 1130512369127571492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913369) (lf 7674674278363839266836) (lf 7986913369) (lf 7986913369))) (node (node (lf 945853788350218387) (lf 1135014321366990912) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 417835) (lf 9371765743541136310324) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1130537660848177232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 7231916401692590342182) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 139648916504688) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 9372080996614564446262) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693605) (lf 1107982273275625480) (lf 7315693605) (lf 7315693605)) (node (lf 3260743) (lf 9076861030542101807152) (lf 3260743) (lf 3260743))) (node (node (lf 97318390292621) (lf 9371864809538799108124) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296258756) (lf 9371954913417183887446) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1135037413527748780) (lf 7674674273965792755724) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3416479) (lf 1153056757691367492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624270987) (lf 900827139937992756) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 7379517380278345973806) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1107976776053604390) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007723) (lf 6789194535126662774806) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 1135017070347386952) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 9298077846437966217268) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1130537662727225452) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 9002947947960004640806) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 6641611578635998052380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 105560633147456) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 1107993268392067080) (lf 7047274567) (lf 7047274567)) (node (lf 3539285) (lf 8560181064089500958776) (lf 3539285) (lf 3539285))) (node (node (lf 61026184060943) (lf 6641611587432091074604) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 138004279394312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 9002947933666353479692) (lf 62129856913457) (lf 62129856913457)) (node (lf 783712101566103580) (lf 1153049061244076102) (lf 783712101566103580) (lf 783712101566103580))))) (node (node (node (node (lf 1204363) (lf 963877533110681628) (lf 1153051260938453072) (lf 1204363)) (node (lf 1450033) (lf 7896026213243641315372) (lf 1450033) (lf 1450033)) (node (lf 14027415695) (lf 1130512367651176462) (lf 14027415695) (lf 14027415695)) (node (lf 8389566549) (lf 1153012773601722382) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745222795) (lf 900827140072210486) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 9371846805035894243374) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1130533261190987832) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 7969786163542802956324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118759605059732) (lf 123151745450051) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564735) (lf 864791191529979958) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 1098956382188716040) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457327) (lf 9002893910262034235440) (lf 3457327) (lf 3457327))) (node (node (lf 15637880997) (lf 7084369465202851627036) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 9371954905720602493000) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 140751984590856) (lf 7584161865) (lf 7584161865)) (node (lf 3195235) (lf 1153056756886061112) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074117765) (lf 864785690951942188) (lf 9003074085033454960744) (lf 11074117765)) (node (lf 1466419) (lf 9371846803936382615596) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 1130504671606538262) (lf 7583965261) (lf 7583965261)) (node (lf 8523800631) (lf 8707836058382994440206) (lf 8523800631) (lf 8523800631))) (node (node (lf 401417) (lf 105558753960000) (lf 401417) (lf 401417)) (node (lf 1515703) (lf 9298167915131978907694) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 1130517868967493702) (lf 761931) (lf 761931)) (node (lf 141304291885280) (lf 8560226089090658467876) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 990895282651824268) (lf 123156241973344) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 2089151) (lf 1008906378532257846) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 891803990382395400) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 9076734929752535203888) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 9371810766343270563868) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 1135019264605814860) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 7674584201973245181964) (lf 62129722466349) (lf 62129722466349)) (node (lf 3482023) (lf 8707836088069808390212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 900815587818102830) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 1135001672419770412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1130534359360454692) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986683961) (lf 7969930269934786052116) (lf 7986683961) (lf 7986683961))) (node (node (lf 46731190509573) (lf 918844280247222339) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548467) (lf 7896071253637961613364) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 140754334384208) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 8707655927592038826022) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 6420241642551826022428) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8265042170506912530496) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 936849882931986440) (lf 15906709733) (lf 15906709733)) (node (lf 3424585) (lf 9076897059339120836656) (lf 3424585) (lf 3424585))) (node (node (lf 103915728511117) (lf 1134992876326518812) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679563) (lf 1135030259722092640) (lf 1679563) (lf 1679563)) (node (lf 69826572574767) (lf 9076626823570268815372) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539325) (lf 8781587036667273412678) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5167620109) (lf 98961684193332) (lf 5167620109) (lf 5167620109)) (node (lf 65424767508503) (lf 8264961095818015064110) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 1130511270421233712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 9002839852772854530070) (lf 2056427) (lf 2056427))) (node (node (lf 1237127) (lf 112161125466188) (lf 1237127) (lf 1237127)) (node (lf 4094074909) (lf 1135006070466052148) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 140754334629998) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 1153051258119880742) (lf 3309861) (lf 3309861))) (node (node (lf 10846928735012479320070) (lf 7527055294175667142684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 963875880890449984) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1044943972181000200) (lf 7986798663) (lf 7986798663)) (node (lf 3490135) (lf 8560226100085774745656) (lf 3490135) (lf 3490135))) (node (node (lf 91277957943850287122169894) (lf 783720898799976492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 138005219033096) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722499121) (lf 8707836057283482812428) (lf 62129722499121) (lf 62129722499121)) (node (lf 819744752848519196) (lf 1153055658313941062) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 1597587) (lf 89620667564060) (lf 1153055658985029712) (lf 1597587)) (node (lf 4362477615) (lf 7379562415175108132908) (lf 4362477615) (lf 4362477615)) (node (lf 13624729743) (lf 140754333843470) (lf 13624729743) (lf 13624729743)) (node (lf 68727329169461) (lf 9076590795872761413646) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1433743) (lf 1008906378532118582) (lf 1433743) (lf 1433743)) (node (lf 9076653868811560468630) (lf 918829989012013102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 140754334187576) (lf 6510288983) (lf 6510288983)) (node (lf 115457101795695841518534718) (lf 9002803831672416895012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 221195) (lf 138549404860500) (lf 221195) (lf 221195)) (node (lf 4228309039) (lf 900819986669961270) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 891795194289242120) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 7969885249331675054128) (lf 3424565) (lf 3424565))) (node (node (lf 127555698213028) (lf 7896026204447548293148) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933703852101) (lf 963882476215369804) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 140753058463752) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211625) (lf 8707755023276515573828) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221798021) (lf 1008900885470511148) (lf 1153056760107286632) (lf 13221798021)) (node (lf 16308936883) (lf 9371864818334892130348) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 1130534358420930582) (lf 14027432137) (lf 14027432137)) (node (lf 140204310323383) (lf 1153051256509267982) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10035389090457404407816) (lf 963877535526600768) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1581241) (lf 9372080992216517935150) (lf 1581241) (lf 1581241)) (node (lf 778315) (lf 1130534361642156102) (lf 778315) (lf 778315)) (node (lf 141304291655872) (lf 9076734923155465437220) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1556630) (lf 1135030259721961539) (lf 1556630) (lf 1556630)) (node (lf 141300197744825) (lf 963870383332311094) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 882802288551657480) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 8781623053369664536624) (lf 3473729) (lf 3473729))) (node (node (lf 59926672416781) (lf 900805694897848348) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906183) (lf 1135024762163740756) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590573) (lf 7674593209172499939340) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408249) (lf 8707908145663846449220) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13355901063) (lf 95665028358190) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 7084360467899201519662) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 1130500274633703462) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7047159865) (lf 9003074038853966594068) (lf 7047159865) (lf 7047159865))) (node (node (lf 10537312403) (lf 963880277192015939) (lf 10537312403) (lf 10537312403)) (node (lf 1564843) (lf 9371810779537410097204) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130538760896692312) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7674674288259443916838) (lf 3162391) (lf 3162391))) (node (node (lf 10773348927598900822020) (lf 7379472334386467536924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 918839882737614912) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1107986671322202120) (lf 16443613413) (lf 16443613413)) (node (lf 3440973) (lf 7674728341350577111096) (lf 3440973) (lf 3440973))) (node (node (lf 6936768500368374268044) (lf 9298122869240100470812) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710789) (lf 137998775795720) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773485231) (lf 9076680866765797359628) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441023) (lf 8560262136579375169606) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112711552835723) (lf 1008905279020490804) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 7379562416274619760686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1130531061630828592) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675216444) (lf 8707800033984021921814) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12282159251) (lf 1008918473160097859) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 9298122882434240004148) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 792710503452475400) (lf 16980353181) (lf 16980353181)) (node (lf 3260711) (lf 7305739412282139934768) (lf 3260711) (lf 3260711))) (node (node (lf 12282355879) (lf 783712104586002460) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504384708614) (lf 9298167925027583557696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 140750776483848) (lf 16577798375) (lf 16577798375)) (node (lf 3359067) (lf 9076734934150581715000) (lf 3359067) (lf 3359067))) (node (node (lf 97318524477583) (lf 9297942734051098345516) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 1130504670935449612) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312604388730732592) (lf 9003074034455920082956) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 864776894858919964) (lf 8781623070961850581072) (lf 864776894858919964) (lf 864776894858919964)))))))
set_option maxRecDepth 524288 in
private def p29635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x438c75e51c5a1921d328d6d1ad0e05470e32286470b0a44128e0c7870e0146fe0a6817d234205ec1378ebf03ce1614350914d237b14dc2f2436783b602341ee84071d5600ac1b351bb800a003c2a28eb90a92076c7558407011904e6889879c8257009c72480c300563aac1ad919d0046314405b80a51d2a3844033802102aa054c095813905d104ae0eb812b22ed46e60f6817aa36f05342b88522a36b1a148d9c5c7236314dc31251af86a615442288368a35b1cdc3a9837aa3570d543a78378a35318142b28540a34f114c1b451a586b641c28d1c04701e6000403151a184f6463a8cfc65f0cb23a9412f8ebca33b00a40128db6a33715dc236837ca333018c8cbc7870da9463e0a6918ea32b14f4298919389020e1a8c8d13500c5463e2b8805102f9463607986ff04db1eac370426984da0b5c134518b870212328c4c0fb0921434619a90d0a30f0f0c8c2c55b0b3d460e3178add05fa280a317c2f305da0bbc507462987ae109a2e7c62f0a5218a22e5c5cf0a4e172a8c0c66909de01e425b85b9039245fe3e9870b8f6e1c2a8bec6190c3a2dc2387c7430e1d1f3630c867d0f9a1f4c3e787b70f621c2c2fd80b5039145ee0d381faa2f315a40b7517780ce02228bac6050c4d45ce16a8140830b0cbc1998184a2e30d6c2b4816f01c6008403e8374a2df149429385e4a2db0ca40a0506983f619ac834516b80f227228b4c6c30f3905762b785711dd100b60a5802d038205728b3c60522994596033808c9e674274174860d04851926302862a8c8b191429886489e5f3cc479985e71e5d446e169911b0f95458e2c68184a2c3145c8afc4d3084945761ad84f506e9456e061813ea2b308cc181915786520d328aac2330699454e27c8516a2a31f9439ac2d30e861cd28a7c2810fbe1c9e3e18726a29b16143508642a127424c26e50d38666434a8a5c6430c820a5c2475149864e17928a3c0670115451621084dc835f054c0d780208d4b1a9419f86bea28709d40be46c38d8645063a5837aa27f004c2a0513d8af60dee1aa837aa2770d6c1b6420384061a942f25139817237c289bc35500aa0df289ad06d0d9d11f6065847d089d44ce36786c30e960dea378c6f122631f24368512f8b3205ec836879c8fb31f643ed8766a25b1934642512b8c9a3352894c3af072a2fa2614cc9b049a30a2893c459224b1f443b5c7c30ed54176334905c8137026c04a8020a247043c09f51218a8219d430584dca23f0f142cf511d8c12189288dc7db0e5d446618d833c8f831f4433286c78d8e1f0288bc4e50cf544561a98366a2271f1c3a551118296057233ec6690cf9443e05680b9016e371233dc6690cf5443633482f90cf9442633a9108a2171a142af8624a213181c26e4091866e1aaa047c08f000e0242839c32f20e51a4633586350d2d12de17e85b90d010fce339832b0d661aa42c2830709ee1a442d1835087db0fb425b83f2a20f13bc2d9905ca20b19cc359910386561aaa880c4fb0d210d46338868f0d2218142af8540869f0d4416a834ea1ff00f41b750fd889a106c24750fba0ae1e22851c22f214543c624590f0a1f30cd435650f78ab60db287ac54b02b943861ae90e0a1e711fc1c350f1852e438a877c58b0c0a0a3c323424184820ba2876c23b053543ae186831102dd1ab633986ac8e5b1eac39650e986b60dd421f83728f4f1f1c3d350e78ad200fc1b847478f0e1d1a872c7c90de1438e3028646a1c312041dd8386a1bf13d41eb84410815084620d84190421437633981850b12163435650db82a2061286cc4450a2d1bae27c86eaa1af14dc31350d5857e0c0c1198346a1a7027c0a050d18ce6178c35550cf82a2163c0c250cd860e0d322a6c5490a9a17fa36ec7ab0db91e963dd87a48e43181431246cd8d9a1c82865c6710d2143263e487448ee31f6c3b847078f9e1c1a863c7710fb61f2a3bbc7930eed43163638774a18713f4860c305026942fe3a387870ded42f627d84108efb1d143e4877c810f13f404346e78e3e1f0c37350b989fe42e285dc7450f921e7a85cc313026942de30c82f90cfd42d62d185c6a16708c485047b58f6a17ea858c71f0f861f42857c57f0b3d412631b9048a15b149432150ab8b0a190a854c5fd0f6b1f643ed87ae8d931b243da508385f6420a853d0570f9542963ee90592131428e1818346a1330bdc84c50a1857e0d1a84fc083026942760a9815505d128ce11582251465426e33883110b861a4a83ac66920e9426633484f30c3219fa83cc31920f11b963e786e4a12f41f419e509582c20c240ef4a3585e60bbc51a5093819604fa848c73b0e3b1f3c38e508f86be0d8426e508d8472095a845c49d08921172844c44908e5421e042816b03c9416e82d85fea10b16d40e4508389e616d4340508185e60bc44e0507f8cd20aa430c833d0cfa41f682c873aa0f70c2c07381329b8337040568d3ca0f308e41405077856e046283ac4f30cfd41ce07c813ea0e315941b9506f8dde41b63e386f8a0d71f9419e87418d9a1d023cac6c30f2a148a834d0650d39419e0fd90658fc21c5e3db8716a0c707ec3d787118fb61c42830c0c30041417e0b3819ea0bb17ec340905b8f6241663e787cca0af1f6c3ec505585720c041a34087810e1bae18781348d971b2c37550538a6e14bc09f80fb01f2191a828c3d90849) (q (ReplayFast.packedGroup 6 0x4ac00086d50f0e1c04885921b0b16000414a836704de0a5c75d8e8b0ada05f60a6817ca21704ac8858e68a36b05342b89208a2171b543c387010dae1cdc3d1835d0002196c32a8ebd1d7e3b042c58605052a0d9c1378ebb231e15b47458061070e0edc75585490b32179c8858eb8a2c748540c68e948e9f06347454551829a47ec0f991cc82573abc912812b1a56012c0318027022239221b3c0010cb63af4760860505231a84320412b9d4a34ac02580010ade0d542c9819f052211941be874b0f8e1b3c1b38e6900ba04aa1b3c0010ade0d54695804b06fa1d3c3d586e10e961f1c36787510f0e1e843a687c90e8a054490a8e9500c6468c011802b233a09bc13b8eab06ce3afc8b1822d0402196c75d85511d7a3b042f38565236a3ae2095c04b0255314602e8151052e458a148c0010b26067c7528d2b00964894031802b233a3aac90d92151d2a1634148829486cf485474a8d2b0002003c8dd836702b90a56000865b238d0a462c68c5102fe0a5414881cf0002196c75e8ec10c0a159432086250d6208d2912cd2b00961b5c39b8753000215bc1bd5221a44200028fcc04724061b4c8fc4097812e0082095c12b00c5488e234837ca443197c75251b9829a46e290fc46f0eeb133c3ba87c30f0548761db8eaaa437195475f52198a9215b42f78598a42f015c0a0520f8c0a47b62b291ec8aa300042cc865b0a86151475e85511d81480e0138062a3ff1a142e2436d800231443268ec11d7a143c2b284dd07ae0db287cc5e321f144c68988062a3ef13d43dd4001800234aa75bc05f23fd000675b91f70001478e1ae805f09160e1a000cd2b23c6480c7528d2b1d6e478c00092171d7a194475f90f3241e3ad290bd1e300020e2475b858123b1483e1d3920e8f770f5c26e47a98f761ea290ac0b71a55463602580c104f611b48c686d8a3c7478c69552138bb61eb638187370f59474e2ad91d2a3c73abc75b800107223aac2ad838923c648461ad803906e548361c4859ea3ab160c2cf472f8fb61cbc16946d38dc21eac3694001800248348ea520fa3ca3aaa906cd2b2407016c90151e58b0247928eaceb723aa00028e8c14d23a1475669591f723a9482e3028640a3ef06648fb437986aa0de28ead1d500ae34ac901c0a51c214756757811900863a947348d2b23aa018c36a87870e0248149018e8aa40b09cc36c520380b204f2000c0011a5547a61959054a28301548a086d8a3cf0154902519180aa450c8a0d1410e051b7e1ad83728aa3477475c4521860a04ba28fc64301fa1902202c7c70dbd000675b8551000210148f385210a3e0644745804923d2018a2a8cea5080a00048f380b71d2a480c0c780631d161b543c387012416450c7348ebf23ce16041ae85210a3e122c1c383b91d56154475e86050c8e09bc14b8e8b00924642905c5210a3e4826139817ca40f135c246518586b600e48c2400180023aba902c5772382450a901c049031e3a2a8a1c14d2285480630682e8a3fb119432251f9818203ca202c405009247e474551e3815a36da202d1fd1d5e479c2028ebf23f23a2c2bc814d23c6018a8c8d19102f947fe2c0835d23fd479e1ae91e6a3ff0efc8c951fd8096101475f91f91d16466c734812b009647e474591bfa37e018a8cdc35504f6466c36c91c1a3821d428f0c04900c546162038370880b47e4745804900023abc8798eb5080a4784752918500c510161ae857f18a2008c015919d1d56156c1dc838706e212141fbc40507ee13728f0d0f31d6a01248f08062a3cb156c8f251ab890a1372000d1f91d16012405b8e9503323a948df91fd1d6a018c00091ab025639a28d5c04904e611a407986e10f5646aa8fed1f91d1601248df91d500c547268e4874aa1e70d742bf83bf21e547ee2b9837aa3f3063c8fbc0b71d2947d60258576a3c71b543c3870123c547ce148829505d1478e0be817b04ea478c75251f18f921e5c29151ef9c9247b612f862aa3d31b543c3870123d147ae0a68049228715e48a151e58772167a8e9c35b23a5477630286850c49461636a87870e021b443e4874523ca46141dc8eab06a600ac1b4845323ba392475f827b021639a28c2c049029a16048c28ebf0af247a60bd91e3a3c63aec0cc81ed1d2946168ee91851d5547761a991dca3cf008c0158eab0772156c1b951e58092053436a87870e0205f40bb857523c63aea8eec02b06d246bc22991dd1d7a097c72451e3884638440f581991d29478636887c90e8a1b543c387010092195c32e8ec11d7e3af4302855923c609bc13991e1091639a28f1c14d0b0205f42ba8ebb0d42167c1c08640a3c316041ae83870c8e0ee43028eab23be3af2898d1310e89477e01591aea3bb00ac8d78ebd0ab219222ecc5eb0bb1476e0a6857904f605f28ecc5590b3d474e01e91d28db305342bd817c80cb1b6403251d78d423b028eac02300563aac1ad855b23a70f141b951d183d605ea8e7c26f08ca191a8e6c751238205ea8dfc6d722831cdc3a9913c8aef0d542bb846706f905760ae8d2b014a0e74708805b1d5d05766958eb900860294708805900b6015c745815d1d5e39a48a087c70f3a16642f38ebb1d8246b48df51cb866e04fa838c005002a41c28e4c7c70d9e018a0ebc57100c63b0436b86d50e6e1e1c3d187010b32179c8df8eba839f075c0e782e8a38f) (ReplayFast.packedGroup 6 0x4e41bd50bba22a42ec2cc51cd806209340af51c788ca0dfa8e0c05104e605f28ddc0550af646e28dbce950ddd46d680a8fc70ab61d3a8d9c41b202946b62be859ea35343940af51a781de04f28cfc6dd0de94676073830b233713f4099519587f60dba209c0492405103620684d30825464e2bd805503da426a104c2090b12436a07fc0ff0041461615a834680d3169c03451818e160b4a8bcc23b04c545c629785c4a2d316a4034c0690369458e32c8e9ea2970cc4174513d89ee1a2a899c05123693a768838e9ca25f0dec2f681389d2b444c74a511f8a8a17cc2cc51078c0a0a42881c17d23820df2880c305026543fe2bf920aa1ef13f409850f58ac20dca877c55b0dbd43ae32390e7865e050a870cc4f09b943762b8817aa19f15242cc50b78b0e0e1a84fd1c10db1013e027909ea137426c74a50a389f204c284fce950af607ac84dc7530b2a05ea842c3370281420e1978140a0f30f6c21450758b1e0e1a828c581070d1be684786f89d8316348a54ebf829e45c275ec669220d0db62b8836c86cf16141b345518ae6154275dc2fd23011f6e0a890dc8f9f19dc26e47c385fa42123a7c35b0e9d1ede1ad91a88f3701548cd479980aa48123c9c14b21e912de33484b687e70fcc88246918a0e1a423c8c55b223d1e1e27e909e8d0719a4341415b8296056a0acc14b02b1057e0a5815e82530474094436b86a60daa3c2c2a320f105de0a6817686fb0d541be417b829a05ea0bcc14d02f11a6633586988d3f19ac34f469b8cd61a6a34bc66b0d2d1e0e33490828e8719a485b467f8cd219fa1bfc35506fd1a0633486808d3b19ac34e4703874a1c0a395c7430e551bb63a186ec8e671e4c39947638f261e4239bc7930ec51b5e39b86d680071e1c00147518f0e1d423b0c7b70ec11d663db87588db71edc36d47578f861d5a38fc7c30e3d1cc63e787308d8b1f3c36240658f9e01923aec7cf0eb91dfe3ed877e8e471f6c39145238f36148a3c0c7990a45133e3c184ce8eff1dfc26747338f0a133a398c781099d0b4e39982d28d8b1cc416940038d8a000a75cc6850abe46ca75ac5370b8d3abe02f91948db3015436c4eab873647d20c2c15103093a960a79178805b153c016447d86c211f274ac05522793a2e33891009cd30d6c87f4e49864e428a708c673220536de0a790ea9a570d6c87b47c980be43820dac15303691a9e33986a68d5319cc35446ab8ce61aaa0b7c14f02dd0dbe1ad836e86eb0d6c1ba468f8ce21a3a346c6710d191a2e338868a870f0d741c3424382aa090a227c361089d1a4e33886928f8f0bfc83a437186b60dc23d5c58b23c5024633980908f470184867479786b6439a3b4c4fb21351d3e1fd83708e9703d40104745891643ba381c0310f8d1b862b091848b2b1cdc381437387ae103a148c58505210db60a681ed0bde44ba14ac5a320a1075e2b791ac82bb15bc8b4413982721662095c3d708490006695800102560e241d4839d07623aac7578eb506b605740218049008e3a2c734858f23250576695800102560ec475a81d70222075c695800102560ec475a810f1a5639240eb800102560ec475a839d1d5e485474a8e6901820574232847f1d7e0a5407986e10f561bfc8c7874e82bb34ac095800107523aac1ad83b11d6a0e7475783890b2a057475f864d1d7a159483884b106e60e1c0048531089e0db20aec35b0002162c1c3805b1c2205740508561230a36da0ebc12b071234ac00083a91d560e7475783b11d6a075c75246d58f9e1da20ebc35b0002196c32a8ebd1d7e41c423f858b070d04ae69587a31d1601243d18e8b0e961e5c36a812b1d6a34ac23280010ca6196475f8ebd1d82122c3028e690e8a39248cf920f1d56152401581d71d72157c34286268f47458c3cb47458c0a0004013920323f21b4436b826f0f921cdc8a687450f463aec2b687c71d5644cc75c85450bce1662899c56523b91f1e1a98549234d1d2e3cb86d508ca04ac75a8d2b00023abc1aa856f00960df43a587c70d9e196475e92031c9200043298ebf241e3aac871c02b00c51b563cb812b1d6a34ac00086530cb23afc75e910b1d1615c402486d51cd20a3c871858b1d5e0d540858e492266480a36ac0010ca63afc32c8ebd22163a2c02486d52406018c724802b241e3aaa36ac00122163a2c2b886d70daa1cdc3c387530e02463c13790e30b163abc1aa9222a217163414690e28f2f04ac9108eb48df3442426e80cb089d0d9e8de8640852b09ec3a7412b800234ac14a8465025611fc75f84811cd2195475292151d2a063474591a104f61be437f87c70f561b3c37091a2852b485474a8d2b052a0d9c024874e8c0305340f9817a86cf0d9c734810f05290da61a9836886cf1e5c75f8d2b052a1804000864d1d7a018c1b380270a6214948f747978c0204ac2c583668c0304ac1ae80010da21b5c36a87c90e6e1e1c3cb87a30e02442c745814d0ae246840bd918f1d7e09bc2c590e30c8a191c75e86010a8e16648eb8ebb03e6174c70891b700b60d4c90e8386a217458c14ac0011d4a486c90a8e951a560a540248047008a3a2c7348e1103fe314214ac12b0b160a541b3c12b06ba485474a8d2b0002018c0158027233a3aac72483b721fe0e1c20391bb02b90a5690a8e951a56000414a8049008e01147458e691c2207fc628921a852b))) (q (q (ReplayFast.packedGroup 6 0x101c1ba51158a9244523cbc3b507f21e5a999c1db0802023a998c5612275036e2a9825301b54c8e2b29322a65f41bc888532d87220dea995c1d301114ca62a28598a64f13cc17f86808e7f1c2c39f532586ba1092991c3c122754c862ab85c90a5e167a130c03b04c14c762b0931ca63f012c1be531d87f244ea98dc56107820fe41b853198096018a98bc557078e167a98ac3e707524452989c57d230d1b0e1c486c2a623069c33581c91f8e1c1482b87110d3e09e40fb530f8e4e1cf2105c15302a2082a986d0b9006a4b7a082c101020a0082130c26125c54c2e31086230a814c261978107027d4c1e281850516f54c1629885250c554c0e07d813ca60303ec09f52ff862604cc85c803501be22d445c8b5f00fa00820e5c565234a1b7c0418136838f072c16281c6a5fb0ca419b86bea5f7051c3fe52f99f52360c1c88fd2a5ef0e2c1d18d54884f3e2c21352f586261a3a8d9c4ef23664a7a94ec4ff25394b7e27f92dea5e7039c13452f185de086497850d78abe435c2e352e38ace05ba109c4ff25c5083e10982df041d4b0e18592c2896f138c92084b6a5e3069c0e452ef85520a9c56152ed8b9e3d6292bc55d02dd489634d92250552495a975c5930cc14ba631a9296a5cf1dcc82c922aa5cb13e483d52e381ce4b7a970c4f70d5e146a96fc31302654b7618990b908023a2a96dc32b0d664b1a960c4f725814b66039812ea5af13943a1524d8c32493296ac1a704363aea969c44d019d4b4611b82e8a1670c9c85952cfa54207ec3888704a59b110428b52cb860e432a964c4f9060a04cc19586b324de0d2a963c30105760d2a949d2930fa14b1619586b106954b0e073812ea47b10cc91e50158abe40542e452c18d6a432a8dec53123794afe2778680a57b069c7e352bb8cd618dc11c91510d354ae6305844ea56f087492452b58f821f1a959c665244a1a6a958c6b30a354abe335866917394ab66b080a51c4d4aae18280d1025d4aa62eb869884ab08e41528254a54f1c343658128a54b1384251850aa547159c2b18692a543069c10e81c8a53f16e42778682a53b0c4c865529b89de12da94ac3d708111c76177871d0e760cf416582c90392095c38f87088e3b1c1c38e9294a533127430b8664a52f112424e8472a52b07241678256a5271dac22e52918c720a023c0c0ef08e5000e0018780a4cf141c933528f860642828c2c325230948ee91e85fb097e48ec3d8528d8ec61f12945c5d71d794a260b0823d04c54a1e28292148fb3112424e863508ba1f6434d5285861208ec941c16104c54a062eb869ca4ff158436f527d8e4649ee31c8784a4f3425c33f476f84ae1b36366876ea4ef187c9315275867a41f43405273a36a0fa28fcc4f923f149c63578518a3f31bac099803500f647e2937c1110a3149b611c926385f2498a935c6370d36489433152698dda1dba933c6350d3549963e58742a4c7095c38f87d10cfd498682d867aa4bf42e427f81db219549760b0925924b71a140f0525982c2099292bc61d0cc949560b081e0a4a718dc590525189561462927c2bf069d493630e8b8ca49712ac28b52498bae48f2923c4371d79491630b861915c107a60f4827ea487107479c52418faa1d8c285523f89d61d0a91ec7b50d3948ee3ae83eea44319ac31d8239244148e6884862aa16342c412b52378fba41643a1523584d648ce17181e0a4630d1c917c2df03c148b627586170cfd48ae30b87c6a45316e44f452278cca489636387de8e671ccc3f152238ed61162910d1510d3d487627c9100a43718ec34d5215864218dc34d520f84721cba905c0d902514826853869aa3c71b1c3e851dd8ec21ba28e6c7770fc546d639b87d4a3671f4c3b083eea183374c6fb865d1bfd41860bf820a9cdb13e48604d3789f204d268fc325056a0d2a68ece6d1a3e01540298d1c9a3f39b469b80511a3d39b60238049009639b2096c03501da04b426e4e3d80ae4182700c57b02f5082602c82089b47368c71e8e01083a478a8cac239063e44c60fd871705a5440e0159047a26246ba820c46504de440a81cc56907821d3a80ac5370c553fc613982aa9f8f1cbc38281c881bb115c12880dc8c1318241214ef580720dba71ecef51c7939862b4803f0dbd380673091dd1c013e2e23d84dc9cc346d481c8da31cc20e241d783a9202a3f1c7a7c0392329036e06d815e9cc339847f88ef51c7a48248d94ef5814a368a761c1f321b93afe75f80889cc3368c0259041236a40e42b6920b004600e401b80351f8e3b0c73085490272368c0259199236a40e482090470bde3d3c2a487010dee47343c98f8b036e0d1411a818d03ce437477a520ba082368c02591b5207215b41bd9209202a368c02587530dae018c6d1802900563b0c7e3856907f60dd2904c0b91b4544be2b6912ea36b368c8da80b71e9d48162ad83c30e9d469601e91a48e9f00e43a751fb883e13728dcc575237147e606f8020a3df093c8f751b59b4646d40568e00a3eb155488a51ef8aa6057a8cfc23b0539036e8cf80daa36b41040c78ef50aea368c02481951d8600a48f791f502f607cc71e841b1fe246d48df51f59b4600a4380919700c646d48fa8ff0a36b368c8da839100723f1a8facda30836029471e51ef9b46478e05c9014a3bb02b46d151b59b460e241cb83912369475e19290548273) (ReplayFast.packedGroup 6 0x289a86bc205046916a610385a89e0f434c55b46e9863e175c28392208dc71b8c374872f0e16512a782cf0721ae3c12a25c2cf048e070aa24c3210c76453c90d41fd8bae3e420fcc1fd059607e2a23d099288b429c933527789e6036493b54438ab2189a373c6e704ad51062799262a51710dc945543f8032002c045543d806e00d413153dfa8764f7c5a4543b8c6e18e45e75439944e01d44d854378c6e489aa1ac54b02bd50ce17781c8a863003c002808ca85f006c0068088a743059c9d053d3871247d22f1c5b9176110a604f934d07ae178c87c842927a610fc3d5542d8aba15641345365a6ca289c1148b7ca85714dc2978646a85316d434154278d7a3c2aa12c58d0c8d508e17e82290b6a1f0c8bf867ca843158c2e3469f8c761a7a081c52f0b8d03fe08180fea6db19d49b6541f806a00dc134541d934218dc4f3516ba2d6259c03b8a3ca83713fc94e93a70b4602428b5c07522d5506630290ad0c49505e8e6846ea767423c9d9541580f216dca09c4e92475504630b8682a81f23f44808020a81b4314239540ba11e13f448054098f9648b29d2c2630ace099a9bcc5d726f245bc7aa53798b6a175c7a890b51ea91a0e17e81c922fe1a0a9acc23b26b107169bc93a5150d069613282e902ae06940e2540785fa48b2a02c073218501a603482e88e1b085c1a744cd83923f1c38684cd0e6e0fba9d2c21f0436289a13cc4f100ee48ea0bac3230e2209e20b9c0e92749000e0ba817300054e669cc81c284ff0c7c82b872304fe1cba9ccc0d12731500e01c9176a0cf175c19190672501500619193ff8bae07ea9fec64726c14fee2cb85fea7f30ca49ad527185fa49c48bf9340a7ef162c32153f5863e0c8c5a453f38b1a190a9f8ca5300ea27929f7c9e700ea29529e8c57d27a14fb60d6822d03c148ee21b82230646175c91d53eb81ee04f20edc4ff2172076c34953a78ce24d2c0488585274d48be9178348a7d30c7c95453e786520d2a9f2c5890bc94f8e4f185d712f94f8604d813ca7bf18d459e53dd871e35ca9edc43707dd485e90b813e81d70c240758081025d4f663e593d7a0ae486a9eac09b02754f4e1eb842aa7a315fc35653cf870210929e6c57f0c854f2e22784dca7930c8c93353c78f8e196c2fe53bb8bae16cc21b8ebd0bf60b143d781410e224eea9d6c13f275a05029e2c585237a190a919c727050505b60b69232a78708cc82a53c1865241529dfc50725014ef6077813e8fb70cdc3ed53bb812607ea9dcc2f30cfd4ede261869aa76b0b7411e93b381360502954c637255109fe13f8698822f03ec08b53b18b0a192a9aac30926aa098a9d7c5b717654eb607a809aa7570e041e553a985d2100c2d4c5a900d91e063188780a74f423c1a853a582ce09a22e9c63121f106ae0d585d303f54e8e339867117b54e860748262a73f17443189360a73b10c41b283eca737134426b8410a733055c134539781f64d329cac3e71ebd4e4e16e8262836319dc0d8427984f207da3a5c0f70e954e462da81a703890a1e279868084ff0b3c0f8827e813307d41678286812f026404b538f82d603a4134538d8c4a09929c5c62504cd4e2607180eb00414e1e2b38624a70b4c7c5d047db8fb64e0e02c8140a703087c1158ab4836306c4174537f85c60b64132537d926e24ec2a0537b8b6a28f231fc23d004118f631f863ca6e704cc9b98134a6f3087c11289faa6ef00dc8bb536f86364dba9bad059263d4dce01a808ca6e304d4099803522c94dbe18c8a76a6db08fc174536b8a521494323532586be4c929b4d06f02bd4d9e39d9363a0b24d8a036c06d03694d96115822514a14d8e179922d17814d8619b86aca6bf13ac2da86808c7b18f42a053418b724d029aec43f06e54d6e0498140a6b30cbc17453578b6610dc82d92bf8b664afa9aac2e303c94d0603c81c8a67b05840d152b786464ada935c32124d53afe01f8ebea65b4d4c9aa4285871e0a12994c39526794c662b8932881bb0e6c98c403180620372897c395225d072e2b281caa5030c8c94050f587ae43d2830c50320c14b162a99340a4bf012c99652598622497a8e8c30924b1104e1d884129d870124761411f809a4742032c11f00c9486e190921a881f13d420751f5806647d2700c0551c014a7e18392c4a3bf0e9c8ef527185fa4a7a83fc4f724e10966179907e818b096406253498aca4d22960c30725814bd627f92f4a0eb018483a4ea5807e3a929aac091269641cc2c28646a6a70ca49805351826a4c34046521b8a0e486a9a7c3d7088210a20e5d13b09fa072a9a6c333013e050a242c58b090a0e1a87ad0f5081547e618791f89807300c26e50e7820e439a34ec4f50882145213cd0570d3a1a6426182790e5d42261109118a0c31264844432d865a41829a5c3370d51495607c832f05310b5e17182d724a948ce184923304c94c7e179922c881f0f5c220840e8c13170c7454403866e050a1b4c3f508061372142c02b0a9215bc03186d10d9e43248898369093a4c7a141c28505920a0a0c2c185027d03160628608a1bb012486e5349807a0dd29a3c0330aaa0da29a2c47f0c894d0e28986b6a683094c0af533f848a173a99ec055225d4cee1fc85c4a6730afc0cd509b80aa426a2a8c0550aa14cde0198555222144fe00a913ea333466437b509b8af6426a99ac5610072)) (q (ReplayFast.packedGroup 6 0x26c403b9073162a0c8421b8a8728c6175c95486370fba1f8437287170d9217f45b685930e0a2b6415e8161033e05c40fc8093014a4c0c0fe470585ee2e822f1c6e316fa056c513870506261f3c8398b150bc6434c5434e8ba5be037ca4590829767434c11a4705a1a61c125d0c4ed24151c163718a2713620bec08e943926ca2df40ad8a87289e41cc58a87050f9e0b549808b75061a1ba456c4705834e175c98892a10a0e1c145ba87112606024c9ff47cf8b5a16dc7458b628bc7069c11185d70642178a371c27902b5178e9f487e10e2e1b240fd80ab0bf509e615f830727cd056e371815b04f22f5c5bf822b21a62dfc18e82b705420af4581945b05da41aa13cd0d30dc6056c13c82a10bc6051418e82f304560cf439c873b20ae416495f8ba10f9e021c9c247cf846a41cc150831d05e60cf439d90590e72415c15e87cf291e52344fd4ba1a7c61a64839941c8bc71b8c0ad8279150e518ca2793791742021c5b184ef27760cbc2f14ba18dc6056c4d884f320e6178e5438b1505420af456c85afa902499213ccb7d063a09e4199930128964d8c3ee427985e60c74150938126ce0cf20add0d302b61b8c5bf814513ca4a2c1158ab70bae09e45bf9073028a27940438bb3086e0c3c115893d12820a1ca2a928316050a1e7c88f81083a4ab213ccab70bae2dfc11a94271eaa51848398f51168e4ebc151919d1605056e869815a83fb19146d5415ba516056c11582f3028a41cc9fa85e303fa3c1c13c830f050e491c95f85d70f961f5c82b874124360cf455694892602039c0b09392850f0c3c47e8901153a2e8483e928315d509e64e493e3248d07f60ad814520e6178c04389a103fa02e41538d6083fb4a2c0ad81450bc6021c83989a112fa0a9c0fe415ba5161b8c54394630bae056c5b184ef0b66491c91d827905f201cc4d892c315b1056e37185e3010e26c49458a8728c641cc58a93f502b613cc17f85d7050e41743e580ab0172415c388869903f209d46b0415ba5161b8c54385d728c641cc58a85e3036e16bc9da824502c24f1c21d80ab0172369c68d8d31084608240ad8d7f236e34ea9e3c1fd0bae4fa43ee87e120b21b249e341fd83fa4ab29dad28b0dc641cc9da80b9230235829dacb1515b208e454393b5260604f45ba80ef230251229dad18103fb07f420e8f80826313f407281308bc7434c2f15221a0d6486a2f1c6e326ca4a2c9bc8235028a0bcca139073276a178c7a885cb28c246747aa85d72911178e2da85e32442467450553b592ce2684a4f897ca5171b8c5be814513c641cc5a2928b21a62f041878bd7127624dc5be9381156a41f4580928381ce03ac9da9282a0fb0bcc151923f20fa4462945d0d314a24d945eb8b7d046a2ad4a1381a7276e3aec8ce8bb08dc7456437150a58e2e1f849f44f0794ee4a2c59746e3857e41cc19492c726a61b8c1a582eb060a42945298b0313ca2d1c5e6811d1e0e1ba60d386e8a14b0ca41a5830520e64b1c9a986e3214a2b2457d8a0b2942263a852c6e3069e085c194834b060a0bac83993530462526c4b389fb149242949df549ba936527c4be8aad29434f643c1549b8b6a4fd433589a114ee01d427981a70492526aa4fc5d70cd616d40d381750e0a1ebc95080b50bf5527686180732845526e0fe94611f191b8e8ac8bd714a21b8ca2bc305057e4f9a371c2fd0cd6278c194811d057e4d4c963834f160208c455a8323034e41cc5a2823922a2515a124c11d0dc609240945499a1a62ae2a4bc329027d1a7e190869ea92b49540ff90828f6b16d43da549383e63b72a48c2ed04ad523e53292a9159152362da8258a75f178c9d78a528263020c098548ba61a025aa44ca65054629daa43c2f3248d515617682a3168e491c59753b7a8aa2c023e7c5d71eaa18bca308f51276e16d43e78a0aa76f19ac5a38a53034e05d23e7c5b5247e290a1ecc3d90f9d09fe82b866b276e09faa42c5532221520e01c9164a9030be4a2fd05728be130c90a4d479a8a351c1cc8d40a8ff026c9f58020a243162c890547d834e0bd43625157860a455a3dac6190cf90d365be8a8728c6175c3da93e880d34a7497a83130ce20ca49f390b925be0d3415980c5046208cc034547b89761a02a30d0b50b4651829bcca2716fe2df45c08a87046a4de29bdc5e31766294c2db8bd68bc7178c2d9937a8bc7178c5285479a13a13f43c383d721264eca304c3110c1151de17682f1131d51d618882e8a8e710743555471a702518c543546f883a42129d3c3310c7a177435646658c72127433245bd866e19cc84e85bd2195455618191548b7b16f49d3520f863e483aa36c61d178551ae30b8af28c7b150431e85e10d594606a35918115b151ae15482a5162951a6980864484170ccc04f820aa8cf005c004808a8d3f141c34f545f8472517aa32c1630345518e9c0822316f95176a0e89e712fa278c9f1822328b91b9e06c86e6a8c314942f250a186524282a2fc66b0c6e09faa2ecf55278a3d6aa2dcbdb156e2d1c9f48bd6a8b316b42fd545797b2486c5e5545585462d12102c091040a421230dc7dd24cd185630286428a47185430d8522a8a7036430e8256a8a316042a05181854e2b22124c24d049246040e146e385ea1b8aa27c31b06462e02a26c605260a190a9fad3f514ee0c8455c544ba4ce2f2a910ca190546) (ReplayFast.packedGroup 6 0xcdc3e7813e830b163462881848f9f0cdc9b0930120e6482c3e7525984760cc414c5243886a2d4291ad361066e1eac09f520b8a7e14d4323520789ca139c27089d6a36f4e547bc51b39fa23fec1ce8d80a32b0c2491a516ba40e10928acc0e90081452e339823b2295455e9b58720a2ab051c4cb513581d2038404d50dd893e128c5b550b5870e14c4227508d81f612b4247506b886a26aa799c21b15093c1e27284e316cd18fe185909d0c7e0ba2745c5310a4a18926e0c14f02aa14fc296938c9b6f0e1c2124d0d89ca138c2708ba49913135c2154ba184ce18145c0d3a527152456281846e91fb16e417e91b2899b069c26647cf81f64eb429e85330c8d1f36008800501d91c7621793fa8e130c7483592668dc714f4295862a8bbf0b5435444b98c325102149c6110d1d0a1e11c947c840f0cac96341fda1ba44d420940c98ace189a062c0c528da2c0a062c61928d501a60348337027e4214062828703fa455c048934b0ce60a4ca3893650bbe081c1878087213a0ba407f80c901d60b5c04d852b0b890a4e034908503fa02446a880b924850a1e19b867306264274a0d41fd850e085c03480910ba20cdc062867303fa421409f9259061e0a4c84e84b90136178e04080e5025d12e6a0589411276521c4624293861e032406181cf025d03fe14980fe850f01a4062830527ce0ae49a5830527ce0cdc09f828f210a024433980ff05d208cc2d440c58bc60a1c18a828900d20cdc09f80f520e60244842820926024d2c2c280c50c8e026c294816303360674891859f083a108c1e5803909711a0e8878d030166350a2f1c069066e4c04839934b0122161484280c50ce6191c306841d039e12e625c8d8d016a343225cc0b9015a37ca1a6c34d016a02e4680434d9b9e02b46ab4315903205144604289903a05144624287818a01a419591548277186495a40c580d203140fe9085012241cc19b813f01ea4c049a5858526ca191c29e853f013604ec01b841d221e354209dc0c500d242149a58091066e04fc07a858520e64c04323853d0a7e026c09d9365041207f429486730b521834174830d23020a1c891860b033a167c210841d084613741e584fb007245ac8878cfe850f066c6db80371b8107f6102823483670afc94f40c580d20cac09d83070ce64d2c048929f210a04fc06285a905d24b1c07fc0c90385031607f80c4827704ec03486732696024419b908520e604fc07a85a903fa0af4143828903660b4e4f2814516fd0a26513814512cd0a1e19b813f01ea41cc0489085041208141388287028a207440c8096850f2314460809684e30af40b3819a836709e42da82fd0cd201a404890850412024c2e89365046a06cc4d8897d13424dbc0d38c871e163b7413891308367051403a8b1503662a1a13ccb7d028a278a0fec3151e65070e3068242827701a419592c702762c045058b03131e08a42da82fd0122421403a85d120e6024c15f8ac9069e08c453281b3834e0c7c967413b80d20cac09d8bd713ca294c9f882292696024484286310ba241cc09f8093168e03bc0ad8ab7040a493a0adc23905ee04740d3831f03f644c4389871509721b9438387270252070c1268280827701a415f813b269641cc50c932d0c0a18641528f948277056c2da82bf069e08c403480910ba241cc9968529216a04ec1528f8c827704ec53b415b857e0d3c118821705f219a403489e3156a04740489085034e17448398093232a2d1209dc1a70b6a08a417e87cc81ff19cc144828f05d2081c20140c58ce60a2414793a880d303fc4a389430276056c98692df217201a403d80df28fd01a609d815b25be4c3497a83130ce203fc4a1894717b2295411480df00d203145c08a5504262c1417a92df25ea098485c807301a24a742d6861117b22ae411a944f034e4a8438582f50e3a32246438ea3048e0b4a034c13b00d2056e09d80ff13ce051413c8b80827703fc5ec8bdb02762e040a2822b13ce056ca4c82f3010e2ed495f87d70e822f141878943128e44641509073169241f49418b0482b703fc09d8b81028a279c5ec822b21a62f6c5ec8a550b6a2e0455c8235289e3d442e5919d04b22c1209dc13b02b608cc8ab415ba1a604ec19480ff17b229541148bdb1572069c9638b051d761864a4e8bb48277456407f89e706524b1c5828bdb17b229549f7822921a62f6452a85b509e62ae40d386190d0503fe0ad867103fa13fc94e930d25be42e42d680df00e603fc304807b0276434c847947f10b223f4a098914827742e403d92df01be4c3449b893b28fd03fe0ad81fd21724b7c06f80d1253a16b497a855f0c22084c98684ff01fe1b8c33893650276434c11a80730b5a41cc84781b31eaa175c4fd8a6529121c720d9c5a30b92179420085350b0e026c314413ba17201cc96f80df01a21844109930d062619c449b893b14a20a1c55a80c59d160ccca4580c502760ba40d9874a850f2c0417692f10e121c7c8398b45276e42320fed0d301fe05144f1815b03fa18244e4843704560c749f1897d20e6268415393e90fca1d0419e9477057a0a1a0fed0d301fe0514371823520e6517207fc5e302b607f494e90b903a201ec2d692df25ea1b8c5be860916c610dc18888c1118a19c407f8b15018a0ba4199834c81ff4c3419780ff027d07f686986e302b62df42f1860916c6)))) (q (q (q (ReplayFast.packedGroup 6 0x158e33a86710c9a032464d42ab80a606540b28c9518c230dc8d086fb21922f940ea81d3192e2ffc0128c8d17f615146308c37234241b43ce86310ae21e6c2cc8c2304db179c64c4025804a151498a416580a6065433b8675029e09b43188c0d185631a402491eb0df61c048cb8c35195a0d4c0158063290e0e8c1ae8cc90556091437f856302ca16442a045638af20534971816f19d2150c2b1860319ca47c42d0841919cd1bfe01b8c050142106c60e42aba3d61bfc39682750ce219cc15583390d7233b261ac1950cea19c42b48c2f8ca218946744591832a074c60280a101623074664841b083a1642615c65504d90df633b867106f9308e2c3949f295d30360ca865517dd23d633b86710bce2fc41bec1d5284109b6029819505ca0b8414c86750ce609b41be93f717ed0df61ae867709b619d426a8673029e0df46348c2f18e2011c2c59121293e192c2b38c6308fe31b45a18c6711ea1b421bec04906fa162c6758c4322661c048cb8b43196630345fdc3891cc12d0e1d490e286fb01241ae86770cea19cc0a7949f0a82159c1be94b50c9611fc33a867309b2190c248437d86fa19d43398ceb195a33a4325802b00c611fc3688cd911eb43248ef437d8cea19cc1be8ceb195a192c1d3847f19b10df633a867307620ea46598cab08fe192a136c053032a0b94170829906fa527c136948711ea0e741d48ca291eb23d45f4426d9a3a19d4339826d0c862fda136cbfb04da2d0a5fdc6750ce6190c621426d84e609b43cc9133197509b633a86730dfe1c0413691972346018c232802b0c9632ca5a1c6750ce652a21becd1d00a6065417282e1053219cc2b58b4318d22f846328c71073a2fec367911323fa0df25fdc39d015a018c5fd802703a6308c130949a968734740298195168616146758bf71886330c1ce91330e02465c606c0ad00c6196c606802719f2074c1308c2a96873474029819505ca0b8414c8591168609cc61e85250cea19c432d862518812d0e2b5819502fa1bfc380826d232e1d44a568465168632ec61c8be923460e241d48e6119452d0e1be838911ea0e74730948691eb0e245f7838f1cc22f9a029c2e505c20a6426c81a1279a23d42b5857d0b02125402994bb19f9014e68e82e105ca0a64a59805305ce0b84106867318f2319465f827503da52fa029c2e705c208343398053185e31ac13b846d297e2d0c2eb8b3e80a719cc8a182750e021d440298c3f297e07b461a54bf94ea18d453e54b385ce0b8410682e5053231d46308c37191e326413d846d296552f665a839117f123d60a782e505c20a640d0855d279a19dc33a949f0a8213641ae849505ca0b8414c94bd11ea52fca608bf719860e4465954c18ce6226c13a827b186d52fe5f08c650722318aa5ec35d05ca0b8414c83890f3652ec63984d906ba12543398cfd04ea226e4548635113552ee16d82e10ce219cc1a386b88f37318461b8c8f0f36327247ac4d906ba125417282e1053219cc44b88e111ea18ec64e8c7104e6310aa5cd4b717da32e41c88caaa96f52dc5f3839b194552de1c683a717d14f3633a86732799522ea458c9d296b196c67c548b8caa522aa59c1ed14e952c664f865519f95226a479488a95f10646535489a912324aa56c6730c8952ae170813ea953190c63854a78caa330aa52cc8f00aa3182a51c6550ca6324aa50c5ed18f2161c640549f8cee19d40a7835b0ad21502a4ec5670ca233a2a4dc65b18d952662c285e4a91f197c3298c9ca917193464d54898caa337aa43ccbb195a0e445f754818a92151c658411f8af6047c8379336a8970c1ca25547d8a1a3e2aa3bd2c701d9014e029846d06fd51c6126824f1cc944de2bd9136a8db00cc8f7546b8ae61e52a31d11306fd517669f838d1a81291652285b91745516e7fe901308a23eaa814d02920895156000901f049e3e02917c303245d40a681484511f91513e18093a506951a36183868ca8971ad434754418886145a9dcc7c1277150e6251861709de19a42248503254a1e243c586d520b2116433f867b058e0f7c3bf542784660c0c8c2541d844e0cf23e2c2a306791dde3bb87c4a8370aa438451518cd6069c8a89280a52748fc30f929288ef18d423b41db8622076a142c04b0509037601480dc82e70af40b95413860a4f9a962c02f2589502e0148000a5ff13fc97f47d98a0e1f6295dc32125754976184925ca44b0c7491253ff864229b20b6c55902d94fd624093c6a7e30c7418d831914f94fbe6b383a11b1d4f8e17e867e9a33204430b8828815702e40558d189c67362c0528e32a78f017c1c353bb801e001404453b78b1e15029dac03906e14d9e9b28d6726ce363a9d7c525070d4ea61868692a74b0b7416a8264a72b005c004808ca6f3053c9bc539389fe1a4a9c6c3a91f4d4e2e1b0853d0a66190c2465389a71204ca9c2c3610a7a14cc3218494a6cb4d947da83911fbd4de60a981e0a6df4d946b39367871e35d29b2c39d07523e6a9b1c4e309c22d7a988d41f22c91b4e2b2911c81e31b4c07852cfa59e257410f8956a59f089410d8972a55b06f40dd8deaa36313fc85c806726a117362af91b10b994aa62ac855d04c94a2e15c86baa507139c27184e11389443e31b899e8d071a0c88780b5017a33fa932c4fb081108f611e82e5047e4f2a905c4fd0811314688e82688f9f) (ReplayFast.packedGroup 6 0x16642fc94a086db19dc26d84d5196e333c890912a84c3014c0b480c920da1e7437d90c9009e064ca40826103a7074c1d783a9194d074e2b8859903a631dc2fc8ca683a715c42cc80490056445421b8c7b196e0db405381d319990986029816901921c048cb8049009e2d0c3388673194632c43268cb51966144c9a282b30d75097633b84db09aa33cc65f91210c9a33d20f1c67709b6135463c8c83224244b2061c0c31d49074e2118c18818700fc17382db018503260298193009e02dc2b8804902fa09bc33a867302d2320c3268659190a31f43219345019231e20b4c6750ce202c2064c6710ce6151c3268659190a31f42c28c8b19021adc897851318f502ee2fa931881630974064404f83a6014c0cb8bef18d2064c63f804f01763322027c04f02d232ea027d193009e02c467341d380a6065c5f7819318fe2fec6569487074633240b4c41b014e3072061d0392636078a058c41d1839014e13080b10186014c33b86750ce6053c0b481d306ba15042b38ce90a3e122c320451f8ca233aa0e9c261016205a4a4f8c69018632eca43829119d6527428f416982d202c41308c690342014c29985250a3e162c2c281d3015a30120e9cce7197600dc0e9816f0b2230742a88389072e521c3a78cc88b23074c01b82db09aa053c02b8067271245da28fc0b104c2030c67586750ce230ba130c0c300a60b6c17082e509b2053c0ca855d02ba09842bf859b0536147c2c8848d29760d242b1867505b619c4172810d1701164616d82e10ce652ec1a4859116522c84301c63519f9164633982a716ba18dc67e4563a5de2c341528ad08a3f053c2ae815d1cc252eca5e8cc484c3053c2ae815d032a05a406180530cee19d4a4f854104c2328c015920d0cea19cc28f8c651986104e8f58701232e4782130c4130722158c13082e505c20a6c3398591297631ca2c8c275115218d42a44261990a31c4130919319e9158e33a86730a3d152684f9136882752ec65a41698162030c029814f17de06542ae815d17d2104ca4f816888272f842bd805517c60b9c170867305ca15fc2be829b17ee08345f9914304ea07b438094bf0ea2471a0b4c15d17d22f8433a867302d22fdc14894b906fb120c32042918af6015433a86730c824104321416997d22f8413a920d2281057633b867506ba5142058c0c300a6164c0d080b105222f840ae8be682cb00dc0e9916482bb05745f4865f17da12040b486750ce605920aec571071e19545fb815d0cbe433c32d8bed11ea2fd45fc8483220e2fca0aec38f00aa0572148c0b10186014c33a86710cbe195432d93870cea19c4339948119ba33e467d8c6d09060a44024864119e6162c660912f2686333a058c0c30162152409cc65f0cb63372058c569018619d433880b10cb6189463640b186fa04e4a4f8569018619d433884130b0a18942b4803f06ea39841e080b10cb6333a058c39d1d2a1e7432d8cf30bda02c498c8c0b080e33ba209c13906fa030c20994b50a9315a433a86710c49104e1ce919086fb15a406186750ce20aae312826d8cb62fd209cc56906b6030c33b84db09aa053c09c8be9224205a632a8bf68273164c0d0813902d20df465e41698272030c2c981a10ad20d6c33b84db09aa053c890837d0caa368a09cc0c302720aac2b4814f06b6135433b84db22421954a478cde8273030c2c981a10272527c2b5805318ca012432a8cc30b0a32fc0b4879d0f4241b48cb817d1d8609bc60b805704da32e420980ad184e30040e980671d7d09b633984830c8905a65fd93188273527c1be8139197a179c65f8585294d04e6a4f856906b619dc26d84d5029e44842c3865519ea179c6d140c380a62f946308139191a527c0b48c8f0b02161c0d08c951932158ca4f85871932160464a805f007e0d6c0a7826d0f3a1e8483691971d86304c1558c9308263094061802100ce02b45ff42ab876e3982136d49f0b0232545fd826c82d305a464a8195050b52ec64f416982723234a4f8be518c201242c9839d034205a40ae826da6320aaa0b4c37d192e179c2f98c99193e32442c28c9d0ce219cc9a194a2827331840b48c8f04da068464a854917ca0e442bd804902722f941428c930ce219cc1be8c970be6327c9a18c9084db2f940b48c8f072231840ca8c750b2215f4136459198ea3184130826da3263262130c6770ce617940f3909a82d319dc33a814f06ba05a464a855d28a105a6630805317ca098464e857906ba164c1d481a102d2161c64c826d219e158e2f382ab86fa325a136c79d20da3b0c60980b9083632420b4c6770cea053c2a081690ac5098633a8673091605962c5864080a70b84172829900a606540b28be518c232540248571055632742c88261191a180c33a8673219e0df4855826d192d180e3d09197168509865f28195192a1644024867709b613540a7835b0ad24484647815d293e161464c814f06b6135433b84db0ad24484647803f17ca065464a85910cea19c43018c9b04c2058406446038ae2151c32c93290b32324c64885e72636325a130cea505b619c41728261174116461d4839d191a323c2c5949e855705945f28c61009230dc0298195192a46843809197055616441c483a91cc232322c8c64d193609849018c248557014c0ca8165192a318461b91a120da1e742b88be503aa0aac64b83af223d)) (q (ReplayFast.packedGroup 6 0x14ac29e88810c4e18641528f92920f0c1c3388913103a03444a682b5230a241c29c801b110208ec1319359292a07340da494d92262074450891901b222049e0806906821ac44a38637064222b424b891926a624a422492670a0e1f7c86293bd08e5244e06892df060a04cc27e89010a7214ac2e289411232148429e86250c2e3684006801b011a02dc486c2331e99238e179927891c30be484b923e915b0344295853d11c6238445688c50576189c486891891c7034448c88e31102036496f881c91c70af447048ad8542034448c894106ba0d8437f88e3211a24a4295853d0c2e4c7c31287d10d8e22b424e929901f23f8c2368e82921b0ad49a988ac920f036448c48e181a2046a456c8a10a6614f41ad89290c8e127431c902f1cba115c7dd48798ce213fc84742d785ae4742301c6171231114630b845084d709ac84744518c3221e2135c2e505b600fc228826b0c0600fc62e835b196a244c616460385c2043409f426b84d6044413245918c82180a228c35b196a338c2288ce30ce6097448c835d06c216449c580fd091d225e1af836119f61372437d0fb0a15217e0a2882e84bb0974299852b0b3e110c427c35d06b60f2a28ac4f70d5e1452424c849015a02dc6e448499a9202cc68340a381460294683483d9a2a02b46d64829883a14721fec4f90ae1097612e83c989ee19c4847425d8dfe0f2412e88ad028a201427c857107f90f261ae835b08860f2234ec5b328b50ff637f852b06ba0d7c29e8361115a23bc0a2880520e64e2c97284f9112e1914470886f0c4e137431c861919f1097615f852b003e003429e825d0a3a1a748b683292826451c28c834b09ee0ff4181830128ee18b441e894d121a20a442780770b6e430241ec52b001a05bc41e835b20523b147c6947110f11a7634e825d84ba1e6e27a92cc84bb1ad415f86ff0a7214ac1ae853d06b6171412e83c911d223bc46c85b30c4a237430b8f89206e197c813425d8f361ad415f844304b920f641e89070b72212241ec5b30b6a20f212ec5390a56171437f88e911de23642d98cdb04ba33921fec5390a560ff442f4bfb9e463a4c0e08dc297e70c0c9184beba0e622425f1c4f90a312f860de9336823f06f408f4bdfa0e6436a454cf1107223c7a37fc35b06ba22a437f8b81a6ca0e6c1d883a71f39248e1c683991ad12226491861d1111240629c85330a5614f49be89010b662502489c45704a621e2454c52b0a660e24454835b06ba4dbc2cf8d8e915314ac299838906ba244c1c688a892270d6c1ae83890a6614ac6b18d670732167c6b448f5874a35da454c3a50b3e35da42fc4f70b892046a1b92148f6f19cc84780ef103a1edc07c87fa8f6f208c4148817093e140c26f8639102234648308773218a1dc482c878d0f7a445c28585f30cc11e76295853d0c491e6e1af83610a2213723cbd06f23dd1bfe1c485330a56167a370c3a927b9184e2799273264d1666287908e8b23127c48945718ce6423a2b4c5250a5e17222a8c0470aa1159e2a585988aa300a40314547848a189a2a2c545016e02a468945459c3602946a2451f85fa16d42728680891b41cca34442b8abe1a148ba436d869e0d1c18386b6855713dca25428d8b161eda142c469188d09b664f865f19d9098626c848d17c22fdc5f48bed04ea119c590425d8cbe325a12dc57f0521078e889856f24bd075e33a86730b1a0a3432141d38cee19cc10093e48327193c6d1418ba226497a0c3c513027105a60b48be9196e0eb465c416982d22fac1c98bec82d30e5c1cd8cc6827319c433986b6819344a45f5839d196d030e26d842a817704e464d8659192502be33b867506ba4eda01fc0af007e062c5f7818917ca19d433882ab007e062c0578bef03122f942b3826c8163195c66c40af815e00fc0c3818b016e31fa057c0af007e06240c380b1297633ea058c6750ce24e1a057c03f0312061c05740538cea19cc02940af8cb60a12029c58d0c8100fe01f80530326317c05b8be0809f19d433993f6807f02bc3ce906d00a6064c01f8be3009e05a45fa864d0cb22fdc5f680b104de0a3c8c78bde816319d4339934521562fa48dd8bf2815f014c0c9803f17c6013c2b8867709b613543388673029e02bc5f3835b0ad202c40b48bf50a8e193432c859917ee2fb45fc912122522fac289928b018502c633b86710bf217d45f5933b17e102be0298193007e2f8c02780af17ea19645f686750ce619345fb8bf901620e3c5f4858b08fe1902058c6750ce219cc90c8bf30d720acc85540af82d2014a01fc04f019200fc1ce804903ad00fe064906d0f3a1c048cb86fb2192013c2b88053032619d4338803f015e02ec058949f0ad20d6c33b84db09aa053c1b6854719823374890865319f102ee05781692902074a057c0af02d201245a18cb10cb232aa057c6750ce202c405d8e61015e0ed463c40bb8f2e330432c8cb8815f39841c483b5017632f201fc0c920da1e7437d804f0ae2014c0c982a105b613540a7849702d209841ad803f0ad2527c057836d01864c6c81c82af04b604dc0f1851f04ba10642c28cc10c9a330a12ec5f50ae2053417382e10ce219cc106825d03da168442f8abd12fe2aec53c91f10c6e184c95a451f8cee136c26a8cef197a44843268da2815f15142a38c83198233bc05783b70dc2302a1b6c36d075e) (ReplayFast.packedGroup 6 0x746006825d095641cc1e48497048e217c0a288170ff634642838654802b1dac3af400d801a091c46a801504ba04b428281d11172302c27088bf0932142c3c490570a55005634a8c0b20e6003444888bf0a0e486c3ee87e320b21d8c24b8571001a0054301812d03a2142c27284e309c24bfc46741d1801a07441ae842d086a04ac4594603801a4b941e4886b117248fc4674571801a200412388d5028e04b412e84ab20e60f2445f85390ae2233c45c922b0a0e4822295d21b17d5114630b84eb0fb1102e35f86088803088c191924886bf0ab4876435b8a0a4a021a4c32b069109ae71094931ea900361358233001909ae194928f001906ce4379286803f1ac4708401b85764bca006c247003e003415f826b0d6e504a006c3050f9e003400d90b909fe084c04684010dc61a4a00fc01f285e434c3e7842d04d604b41af835b03664d4c41784510c06051c3f58823256e16b485e840a867f0c8c8a841b38366007e00f824783a2091a00fc26b0f9e0afc00f800d0d6e0ca49a9833f28ee046a19fc6b70a6614ac29e864109620f1c312833e905f14142818934903b1d0c24f924090171394402d2410a3d1fc60e081bb1e611f3e0e893248f6f0b84891426b83a20d741af825d04d6144c212426b83a209741ae835f04d61434212479d872a0ebc6b1426b879209aa37fd0a7253509ae295853d0c4a09ac44b46679f020cec79c4655854e2042301c1470fe1166618290a08ae30c74190889088a3051c417440d8d62433219fc33f081a40fc3288f86881b193432d8f96867f3e548278655207908be228888883a3103411781d1081a0cfc2b8850f025a180c0a481471001074620681d10ccd102e41185b7101507462cc840d0d6219cc0e886b30dfe51bc20546ff8a02423a333c53d26590746206867303a21664006801b011a1034182832b067e04fc086812e8b331034333832b0b320cfc891823306c11a7674a86ef17c1199e206859907fa180c1174599881a0cfc2cc840d025a051c333869d065604fc9a987b68d3b14f4358932c8ccf04b40a488008b3319cc2cc822e8a73226c31b86391269103629c85330819180e43c86c086930c1c3588348867f14cc29c833f081b434c2f2440b8a7214ac1af835b285e102c20684fb0b8d0cfe842833f083a213a1b0c305068d0cfe12e812d0dfe4214301833f083a0d8437f88d911d214e4295835b10f21e7447785c50d3a2372301c6ff04ba04b433981d106c3051c402433f887a10e44744289873a3592124c7610f1d091e00687ce845f4d2c8398c0483a313f4847412d80d20924462822f103a246445685390a56007c00a800d06be0d8400d8247281e07444a0879d0d6e171448086171cbe19cc073812d1bfe02cc05682891a91074612488c5045e207448c83050a66007c29e801b0ce213fc85c821326a21ac444086e303b6251c30e8693230a07444508643048618dc15282e9067e3e4a123c249118a08bc40e824710f22502123c93b04922314117881d010e210c1148919233a220430e86e3218601cc29c852b0cf216d4a1185c71e9a069c123428984922314119823110864b5442e40f9865e03e48cf42498672092443c82888493250417982490ae2137c301867f0fa21dac19b813f115a246484586668493180c4a68881067222b4295853d1252250435d8249103a18940738e648493251c18e86030f8e1f2c6059057049124a648c8947063a180c4a68881115a084c605881d125213b43ec4603929a220419c86031282084c1444c0b86ba03ec9849384929b24644a689410c3e13ac45682a9263e498c3e882390ed6228484593091251253643c894c981313b430e908a929b0914456801f001a41cc4508c0512321b8c076861d1cc618e4605866781f624a215cc5930ccd09269338928848f08c442e422f857e3024119822f10ba14f429585330a724df44a6894100d21ac44a385d7064619ac2f28c09042e0ae444082f702420474006884302de069ca1780751baa36ec124824709664542604c94d12820c1c850494d8572220427982f7115a1d0c3ea86cb02520ca44a68347060601d4421494d80ea08cc421422f8572220417b88ad129a251c03486b1128213cc84c87d50d9604a430c852b0a7a189c193813f00ea02cc4218e49045e042c726494d8d2a302415c88a104621a5419385330a7a190c31b82bf068e0c1c4a64c0984620c9c159836c85730ae41808121023a14e4299852b0a7a006c859832921424d4c42e8217046624a49be8843285e06d417d8075034e3024339929f22960ba44a088a1046e19a42da831f1f8d302629e852b0a6614e49be885d128e17942eb83230a0e30249689150981b0c4c09b4c058a6614f4323864317ff0cdc9804907a57e16cc3e9876107d922b648388ad01a22ffc602810f0542231424b828925be250430c8c0b277213ac48c4c0b8c620d741b0813f20e6125419b943b1141301615e888097ff241c068852b001a14f400d8bff11020a2496f919d25861894046816104d12ffe48380d1118a0aa412285330a5614f414492df1282189c30c8f950d760cdc98090731252228432386391299244e35f8068920f01a4489881d0a7a14ac29988ad01a2003400d890712821adc195812326a624a483991231142191c31c894d20aa2464312861704d24cac703494d9282))) (q (q (ReplayFast.packedGroup 6 0x13c0c7803f0162314c0b4817b01ba31620b4c03f1892312c17382e105ca0eb41d3839b00023134627841b0832156c0eb815d1822085462b829b18b607cc13a885081bb00fc62480491896136c26a84d9220631342ad80dd21c2479c12d8c5a81bb00fc6248c4b05c20b940eb815d0536316c13a88928163017c0ac804f031e00a40b4817b01ba075c0f080b1193a060463840b1805203740eb81e105ca0b8414d803f05b609940588c9318ce093c13a8ac28163160432b80b083c3326c636841319f1075e17082e50f560a649e640b18052326c630804901621b4403140b1801a154c33b86750ce2432487291af222232340db855b0162150464b88e50b6a23aa06ec02901ba324c66e8cb923de012c8cc40dd805203746478c61294a46fa06ec02901ba33046328181a3de1bc48f040dd8052012c06e86d10d9e439488991ef0aee31b412d8cf882f714e402f416980be05eca5c8169240a136c26a84d9030202b46014181873602b4600417b80be010c26a86710ce61adc8f28517083605ec1d380a5182905ee0528c1a82b3010c02794ba819300fc0648c4b18b2094461040c99852093c1298c248163155c2e3405f807e013c021819f05c204fc64a805f0f5641d424080b119d5017e01f8c5517de00a464a86711976012c06480630da243948f78ce902b232b42aa805e82b300fc33a82db0ce20b948d2856504c6189a064ccbb17de0e6c064818719b1050e240813e819303246648bef072e32ea084d3f5027d017e99f815e809f010c3398671057e1ae2021c05f19da013c662804309b205ec0c081d7279a050c639828f0af6123c0278cc500aa042402f8ced008600fc62e819917f252f46458029072e156c8e98cd70e9e30b460781bb02b2060ea3186ee82b300fc62e86750ce24b140ac854719f5060667e810900be33b40278cc500860604623818319c606446398bf9231a044461641818212013c662818119c6060e1cd8bf88303043c021417b80be33b40278cc5008611940a18cfd08ce11b4671810f188d050e33a86730afe1902084c05f19da010c0a1800d0086013c662805f19da042433b86750ce605ec67b857d0332322c0c0854111e2119433a86730b21060601f8c5d0ab6155c65a869d19e105ee02f8ced009e331402181992326322a084c05f19da013c6628043021233dc0bd87530b2a0644639805523720664645417ba26e050e0c88c728213017c676804f198a010c2be86770ce60644639857b00aa44dc3a9859502f6079c2f2405f80be338c0a1804f198a017c6718399008619cc0eb8c7305221494084864504de0a3c14285488213013c662818119ee017c6718399007e31742b78465226e04240148bf88303013c662805f19c619d433984d9030231cc760805f0286338a0c0c14307320ff2084c03f18ba19dc338874d0ea243943d087930ace06dc2f385c719e101862b280ae809f013c671805f8f6e010a027c04f19fa0b8417284d9092e042465a805f188e1244235907518e60a7c13d80611641017e0848cb500be01861d38bf880bf003402f804f19fa194c67690510b0219dc33a818100c215020c0c5590c9e33ea0a1c65319f904260278cfd23ca194c67640618ce623c431b80fd1125013e3d594aa8087010c64f804f279a33f4328853919f5013e64f86710ce633b432d94b1283233ea021c04f00c2331483a804319da09b4a58847f19c5010e027815100c23314057858f0086327c01f8c5d17f200a417082e50ab2156c67d8cb523de1bdc3a391df19c643cc9fa829c80c300340278151193e00fc62e867705ce19d416d82e500c233b42c185410ab2156c2ab92a9031e33eca5e8cf11916078412781bd1409018664f803f18ba2fe4014839d0a96018462385510da24394299815e80c3013c14b94b0809f09bc64f803f18ba2fe401482e10ce60b94639829b05321eac66286d90df61c04872919723de037467d8ce30a66120c0af90ff0a9633b2021cc9f007e31745fc802905c219cc172804304de013c0308c730532042402f8cc50db21bec87291ef19f643fc299943519d901860c08042809f0b84172829b00ba0a72021cc9f17f219dc33a84d90086018402e8cc5188e013c67e849504ee11b45908183297a0e7489f855b19d9013e33a867327e5010e0218cfd0286013c6624143808633f46398c9f0cee19cc2bd81430e0238048e081e7188e015c60f81f3293233da0a1cc730af6010c67e8c9f007e31745fc80290cea19cc8cb80dd19c6050c67d91ef0dde41b470091c1188e015c2418c1f0c9607cc2c28cf6828719c43399418808731cc0218c9f007e31745fc802904ea450c37d90e523de33ec0a1805f198a14f48a04143993e00fc62e8bf9005231cc02191430df643948f78cfb0e02465c62385510a7a050c662453da0e252f20a1c2e100b6050a1bec67505c219cc172829b053215fc1be45398cea19c42ac86248a6700fc62e8671048a093c2e78cfa8a57149432043fd8b0a0a421e4d24d248a2b921aec0c721260b54099425d85c60b64131422f9ef2194480941d183a208bc6f483e11bb508be1f283e71f4d07467fe8df707c63eda006c5330a7a0744006825d09560ff427c92e50dc6190483983c90a72423c1178cf8825b18d4912400d801a04b2123c617208900360a4800c83a300340e881490259) (ReplayFast.packedGroup 6 0x110493286df0952113c1fb47ed8fda207c2eb882a905f13dc28b481985763702406c2a9054e21923fbc07500ee20ea3d0c14504f51a8e257838685cf1ae428c427ba0e61fdc412852d02a214fc15382e70f421a8c40c880d0c4a185c770827b01f639da351c2e720e61fdc1538825063214d4296815102a614fc321880d0c4a13ac30b8ee11f2a238c351914d042e3e3c10681ed0fd9206617390730fee0a9c412852d0a7e2034312882e8f4341cc41982e7904a41cc3fb82a705ce204c31c880d0dc713ac30b849d27710b9e07d882520e61fdc371881909ca0af43f987a1092e0b9c9808637066e20aa371c825095620fc27786e2907f12ac15e87a1a0e61fdc15388250fe61e8411c9263107b034408a48338fee204c40688250a6a14b429f86250c8e0a9c31c882f8c2e3e4a411c1450fed06e644685350a7e053c46886430c6e4aec7ad81b91d9505d633581a70bae05d240bc6af25e9201e2cf819c900319cc19b909c8cb713fc606428f8cb6231c114883484ef200413b828f1cdd09de13d82771d99200678482771ce507be2e8826b03de07b470b47fb834e446a3f5c5b310751f9e296853f0c5519560a386548fb31f644a485b712111f662dc85b512051f3e3e781c1037e3a7a3e7cdbd037a372a3dbc151029e4ce23d0c61910491e7e49e85b5107d1e4e441861912911d461948307213914e627a85388e9f14ec2968153029e50fc2e281e48e9b1f4c3eb870b0e8250cc165833c8e970c3c0464729a60204fc45d870181de5122378d27711691b8e3cd88068d3b14ec2968087061e17149bc465b844a08ac4224655904a16d43f340a3814620f231fc7e700f2201a31ec67106264272304c44522a5180e00580190112466c04645dd8d7e432a2c8c5dd0b22221a2eec6190bb9177e41986191095177630e891e8b4721c430f88f68b23185c43a457182c6066a04bc097210915b603c807712d9159e2b38f830c9e3e222b3c6510cae409a2a9c7630e5112464918d6287e70fcc5a2849102922c5a2a5c337210a026c1eb90928a8f0ccc1be43f389222c5c9728acb05da0fcc5a6854709f2228c15485190d724b7c986828501be0ccc53c821f0e122cfc07d818a87e7151c5f192e515960fcc59c45478a8e2d2c2488b1711460a1419b8333169a29e410f92e509562b2c59f854985da506a2a3cb3909222c5c98f87d10ed6185c275849709f24b942558acb167e0b9c84586310c6a03445a6813307e6177a10cc2192231150630e87d88a7b0c9c11890548213042435445398882146a248c8a30a6612445a24533860a13e469b84d902651246194830511464d4c59c8b3f09c2126428184910f16142c21a8b310f0e0612248d0590daa2ce49a98b3f0932138419488a309222d2c91f8acb233a4b0c5988141027e4a6c0338a1b01d60782248cb3926a62cfc224821325be2b2c068861d08b90406226810109211366a4b828d22d911b6194947888d70e042474413883a02421fec6b306561aa21f9c8a30d5e1acc5a58b1705e613ac30f923f05521f443e9876b0e160cdc09f8141242e4c0407a8b3f2116034406c89a30302428c50d80670042089409888e316620b2c9a0437d8282003409f435189ee1aa408486aa85cf186415493b8853f17842ee80f0853300a4024932f02f90a462bf860d01e109de13b82731db50a3e73982751cd50a360338035001904d60a082d502690a1627b8313026634dc9868141027e019c00641098b0a432c2d18108815702ac719426d8c8e452c320426180724cd41ba825b8aca1a4a006c00d1c79094e0069134842b003431f4201801a51fa0f0c00d0e95075e006863c835f00349d3418b801a4f820c3c00d27a9061600693ac8137003404d4097801a025a0c0c00d23f10416006810482f700349854169801a06ba0acc00d07e50426006835081e300342a04021801a008206ec35528d5030e02380c101e21542057c6b700d101860c586ce809f00fc64e8c5b049e33e2021c0dd00c2013c01f82db05c219c4172804304ca3a2c9c18bde8087013c02180610ce2173c1709217030a522a030c061015e056205dd445263d02be057820103fe030a058c4eb252502be2c782e102110186021804f0cee03740a88061291202ec146817a80c3018406e81510086013c01f816918a632ac0bd80af01621b44a4487ab187615445f640b1807e314c019854b0ce2432487291f5266e057c058855f19b616dc2dc8b9882d30374021804f02d205ee33a867309b23b04a4441698086013c01f81690cbe312a0b4c0dd00c2010c027815902a202bc32f8c8d006605a42a186711732074c64c856d0cb2433c85d8c9b0f3e157c8728c970b724cda0b4c1d31932179c32c8c970abe326a030c04f008603740308611017501860b4815107620e741d48cdd19720184655416982a22fb45fa8399074a2fa40308be681bb010c2c9804f007e067a058cc93049e337202fc05f0162281c2d98a0c816316e42da8aec80bf2bbc50785b7160d010e02f8159009e010c0588bed17ca00fc33a82db05c219c4172818f01ba2fd4a2191d904c615fc2c091a5053652dc13040dd97da19745f240b197ca14e40c78bf506fa4f343288bf68087017c0218159009e063c058818706fa14e49e680dd0172333a06ec0dd0172335206ec65101723242058c05f02b2)) (q (ReplayFast.packedGroup 6 0x45e19190688113082c00e81cf022e073c27c804f0a6a14b40a8814f03361fdc099808905aa448c3048806822f080c027853b0a5a1a742e381170d823d42116c61910cd07661fb868a839f00740e781d90407013c3db41d983b205440a7804f03350766839888d0ffa0af4433823911960af443382a10de1073e00e87a082ab069ca0041178f3e24da058c4e5248248fa044c4f900160064099874b2145013e00e8217009e252404488c70292051449b881f25ca41cc44188a3101a0c64470891a8113007402789490a7e02c449b8089103e525c83980fb114624ac8e183fd129e486c3ee90590f8e1e4c18088188113013c00e8949016224dc044921d01a24b9448d888309d6186491687d10ed6422c9a9892a8163051c40f830526a60ca4495891b213a126422484d5220241ec06880b11105022600e804f12920bf41198844809f007408b804f119602240a288248113013c044867302aa0cd484e830f210a2ffc83990d7048d05560448117003a013c46582350f420c3c4004089822e0074027853b0a6a254c86988610bca175c465852d0a7e052449e87a125ca18b435c85912095013e00e8117011224f411983290a6a14b40a8853f02aa051c412830511020afc9a99255107642743168887125e192c45289530c76013a044c329003a045c11888610466212c0d3852d0a76171c10b800b0032073c4a986b310760c1429c80890c7e1f6470141cf90c20c8c2eb815102aa45b404994010e2e1f849f48699114a18c4159829a822f045c26d843f003a073c0a2827b061e200435c41cf89b610fc00e853b0a5a08b442981cf061e021c2e288af10f216cc27780732476200446841cf887e08b4429811709b6007418a87fd05fe073c0ec87fd09e641cc3a788af05aa16cc03b923b2602091c46841d98a6a004c27a84410f3604ac92586a2839f085c29d853502aa17442f28203248e19cc40088af039e0764207422d845a136a123c5350a7e4ff208bc43f003a085c12383150f421ff417f90d3022e174416441178122045c164d2470a7222ba123c01d087e136c29d852d061e021c2e2824700d2052403488af0b6633c43f9909c848f14b429d85c525ca091c27c81330a5a14fc31382c90b6621c42d182a924de3e52164c52d0a7e0b22123c8af0b6614b429f88b50c4a091a164c6270b22411212cc2a905e6096488682c92161136e5d9843f803a10fc1a190d309b614fc99644db8606002c00c830501120c04296853b0b8e177c26d80688bbf14b429f85390c4e18fc7048e030b6a177a26dc53b0a6a179429685c70caa410c0a387ec887f007429d85350a5a0ca4118883b213a179402182330b8e136c26a800b028204fc21f916526e218fc60385b50fd510fe0a8800b029e00649ae843f0112180c212920b0772042c0cf4889895e5102440c30b01ce180c961482b861620aa43ec2a911c521e60a9814f061e0792419c333106521d627d869290d712a428b45c98a6e172206dc0c101b5219627286190f821d0a42fc3132725217615a864490b300ac1d3904690a3034409447f18fe2371223bc50708ed1a7600e869c909f036460448138736248a370c3a10dc118f610e88128523055414842858c7a0a121afc32506bd05361f989a2800705340014099863e0262374c2f50dd11ed617a87b4907f089ca4641d78662075a409c2fd272105b62ab816c8b7b0c442de4729857a4e82084c6b10212007a1a8c6af06a1082e00e820a851f0a94409420b8e520a3c10b869d109e4284105883e909f085c34e8303107e085c105483f8f42214a394c28f107e079c10f8729118d210e1529290907f0c0c10b90a083df085c0f78e4103d63be241dc15302aa19cc19582e8906719c4a3a482b857a3702147c2170f6e0a3a409c23928911f9e19591488ea312bc28e427f854e1c2200ec01d0fce084c409401d902613fc18986930b5a00743a8827f118218f43f9c8c7087a0ccc19b87f284ff204c31e8317003a0524199832f066e084c43e8859113a250c176821f054608e488c87390c6e09fa411c2a304725242409c01d0ea20c5618a814925f51fce4688853118e100628284008e5308ac111885283b712a4a20401d8fe60ce400e863d09ee05440a7872925be0ccc0ed819b0fef14d42968151029e04440ce85170886167a0edc1db04691fce00e863d10661ad435792e50e52219c45a861d11a214ec29a853f20e60ccc44686430bca045c82447298a5a14fc972862a8c7f1fdc31f43f7861a18aa0efc07925e1045e46388530bae234200ec8330d5e1ad41fb81df09ee14d429f90d320e6190c00e82a10e520af408b47298956492c07d93030836124a08bc53b0a6a17948398153029e1fcc46387fd111a219c45d885311a2047431b93e905ee08e437485d70fc21ca441a8e050d920b540f280b528b1007641986af0d6a41cc86983f703be20ec005801d01da045c3f98813111a0c7c42941178956045a409c7f30ffa22d443388bb11a213b406c85408fe7051441182a70fe6204c41582ed0e1120ee0a8815302aa053c18682650d0a079411a819a906713dc338852d003a14fc0aa814f0a32146c255844f09ba105c8b9813d0d1e043408782630c55077e0a9814f042e1edc147831103bd1d46338875087ef002c00c80890116170c338852d0016007429f83d70f36) (ReplayFast.packedGroup 6 0xd4c19e873b25ca1b54442861d062918260e789048213073c304862d0c96242c970842d0211192e30481cf04b2192647c863f894a0df2316c609039e18a60a288088c13041c30986090405186e9e8859e8c13041c30982590c12165c1a983550f3611042f0843b1f321e447e94613a10a108c91a4609888213d428b92e10c25096608381cf11ae1e6c24b825911e6154425588de84b3041c12c81451005096608381cf11ae239c19b8087050a467441c88ed146a21b411386190b6a1ed415482590e9a034403990f68b8f010c26e45a582620cdc08241cf839e2474083861b0b8e182483f85a48c37186c2e381cf0c5213dc28b89510aa224b498180fb21fa18b40a288208c5b42e49868067030118a630d81cf0b49189e1a98359247e187c893461b8c36129408381cf11cd186e0e7891c8c13129447345c78b8e073c30489508c27125c2d24609892e073c1f685a48c07186415484ef11c5177e36a87548b8f12ac24b81cf0aa224b21b7c36f227600149d745a5923a0df44a5442f8b5a184442f4109862619c427c810706a60d5440b86af06a2072c94e8fa51f661064353858b0c0a191c08491aa87bb0d4c1ac835709d2126c1f4801508b1073e0e78145020e0f74401842f07da20b486987ef0442175c2cb85fd0f5e415c9f493bf0ff24c2440a44138b2e42a49f443ed882642121eec1cf217201cc142833309ee0f7419c81070b4a0fb4110930d25be42e4189867106a60d5406f81df04c2054400783db01f608d426e90b51e190fb61a98857106210bc1f645a5839e12d685c930d25be01ec0efc0df0301073e25a8145104e073c2d284e91241073e25a8145104e1d6c3b290570e1e073c42685b721a6077c43141cf89f20c3c375807b026602040e781b910c60cdc197895527d2229a2d2c10711da10bc1a9835707d20fac2db80730dd621321f6c5b7044e0fb438e87370f71104e357841325c1168e2cb83b28b2313dc35c41078886041a2bbc4f9061e1bac1008132896b0bcc27784ce820f041c25784b50aee13dca204577a2a6209a2a8c31d0a6b0d641aa85348a77505c9334107895e041a29ac63524ce141ca0b44cf86a60d5c21b85b324e64afa083c10705e612d42679153101e4c7c98090730fae0ccc3fc87410fde0a9c296c21f2231133e0839153102a203c24e837c896b051408343f78e62186a19ac2c90ee611c2083c443020e0cd42578515119a11dc3ff846d11620fdc4644477888614d2231c0ef23950cd63598750820f110c296853b066a25540c39497104e03bc08e892109da041c335835906aa0d5c27a846d10d6125c49885070eea11da083c52d088614ec19a8187104e2484276811d292e242c03b890b12aa19ac1a9835906ae252c21b83eb0eb6434c82b877f10c64fa428388a7020e24c219ac335023a0bfc231855108da145c26884d3096a133c283857707ee23ec984918b279e434c9e24577a6a624b22a8c4970a8f13cc1a983592456185c8934463a92e03bc279811d0cd2249423188f907ee2472231c35509ea11b44358497122211dc28382c90ee50cd619a818710590cd619a84c3058e151c3e590570ee2061ca4b80ef09b2485440a81070ff10cd61aa8187292e203c30b8551066a141c40a8463095221ac083851d1fc6457c26891672315154624e854ba6a620522a3c187245a203a29dc8d30a5a14ec46643f786a60d5c21b83f68a7f13e428d453b8a6622f4283866908860d641ab853b0ffe0474279877f0f9648ac45b453b8c6a141c1ac835522a6125c869846f10aa43143ef93c88a67110c1c0886b09a24232296c4430a5a234c22185330ffe14d625791528a67047427b8443116e13b4335835906ae434c4358855117a4f2428387328a5b13dc35a851a89b71ad418384f70652525c1a5810f0a3113661ac83550c6a11e226ac35906aa18ec23c44cf921e0bfc1a98951086e01dc48344b58cd20d641ab84eb0efe5022236c4f521b1118e1c0881488bf13cc2778808887f16cc99343f78b66184a1bec35306b2185c2759127263d0cd6275833486bb185c275845886a30cc40d7433586a60d641ab86690c2e488c267431588be12d423142dba1ce43aa164c35706b21cc2159c4b5096618d4237429f89ee1a4a14dd2ad0fe10a3602a838d0aee47149a340618af601842a8427b89ee4c74865868b05aa0c342b286490d51094e177941c848f139491b9286801b0f5c27e809b048e0b8416d813f001a04ca123c35d09b908b6182846c842b0c4c8d8400b86560c1c27d800a841711043144203888204aa0f5c1eb009a05da084c55f0b4a00ba005c00b02110806005828c83c3002c14f41d78016152a0e7c00b0a8d06e6005837c835f002c1a8418b8016136204bc00b012d061e0058532801b002c006415d801605720c2c00b04a50606005820082f7002c0f041598016075a0a9c00b035d0546005818a829f002c0c3410580160612078c00b2765026e005809a81b7002c0824089801605ea028c00b0301013e0058158805f002c07840218016008200ec05123b5006609782d5027d004e01780da8017002c0a480888017073c044801d0016013c34e400b8406232c1058509009e20d417e800b11a21aec2828c87105641cc0dc88668017080c465804f0a5a002c0a980130a7e00643398337042a189c11686c11eb1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c26a8766880f005449f84d90a42101a26cc015127e138c281843506a60d641aa835700e60fac3ad84d58ee211c40778149292e2332267c01509ca13bc47f4315802a0c5448b84e911fd117e3af876b06b910be0bd9496862b138427188f885570aac18a842f026205241ee88b6885f0c54217919d0262052415983dd10d110be1f48407829223321f4c13107bb0ca40824315802a24fc00a919d059321fc48b82b389d6189a155c2ab0ce208b2155c0150556230c15985511289092696f90b9261a0922159c67109fa4c340eb42ab829222dc270850306a60d641aa88c9087a142c3c4878b0f1e1dc436a86c9122a1164308885f0ed216b441b82290c9a17fa130c17b2395092603e81de824f142c12483ea824b0c4c27f82610cb600f49a483750ac2217a083c01506fa230a071c015128a02768e590b925be08048424015813a038c15582b3002a24cc9648814802b0b2415982ab08be049c04e8125020e20b427c8e6d220201cc068840706a60d641ab8014820f0274964809d024e013c159845f024a041c40188270a72202441085b307ba187c96d87f485930acc22f8125020e125c164849b17c6200a164c2b308be038c5f188148567049407181070566237c25282b301c602741558933009e24c409284ed08be049c1a9835906ae14e447d892d0b660fa43af82070ed621ec06c845a85670aac22f809d020e0b24479910522da0acc24b88288593049424d82b38556117c093809d024a0ca41598539258e243c44580770c12477438242b3813a45b40928355292e03bc276810706a60d6488283fd0c2618c423a87730daa116c20e845f024e041c1a983550a363e6427a81231dea3782155c09d024a10bc155811d09da0acc24d86550c510ace283866b05921dcc04e8107292e03bc26a907311290aae22f85390566027415584cf062a061c4044315856610bc283809d09b21d6c3b88187013a0494083835906aa200c24d831489b3049c04e835306ae0fa41f585b300e639b441044cf8c5a0272155c42f08be13dc15584970a310aae04e82ab0c22141c092835306b20d5422c87670ee20c5632a8470856710bc22f809d024a0d4c1aa84df09d213ac26785391012242c88082ab01a2184418a87670ee20aca267c12509d613a422f8107092e126c28e88ed10064b7446b442f81c610bc2678814885f049427680e3020e237c093809d06a60d64252842f12620aac30884590eda1d642d1892c88bf027409280e3020e1ad4267845f0bbe237a22fc127099e117c04e86b5024a041c26c8803104e126c275853489b3049c267845f024a13b42a3445f813a1acc35a812501c6041c49988f312aa20b422f849b245613642d144cf830e0272093c09d024a049c27684eb099e1ad4316c187104d049e04e8107099e1acc09388f30876117a093c09d0d6a049407181070c5a237c498842f024d18b60928547893a14d631682cd0a69133e21684cf0a36041c28e8497024a13dc27c88ed0a8e200a267c42d099e146a2efc815085e24c2267c4f5099d027609280e3013a041c1ac8355115622f424d85df11a6141c839888f0a770c8431d853a8bbf02742ef83ed1199177e092809d01c622f408388ab0936232421d835d0bbe168a31fc35906ae19ac283877e89b341643aa4125813a049445b44078a72243a092c125124a013c19592db10ee24842e7861901c6244408388db0942049449283550c2641cc7f1889922460a947b841cf883a45b2092c125080e073c0719497030e03bc40a84d9218a1f7c86993c90fdd101e04e88b6839f038c2838127830e2052092c09d116e18fc31a864b0242047434a949701de19240e784f30652525c1a9848d024e0494086892111f236c472884072581073e26f85170882073a325c11d01c613c4488864b0c92195607794968c97038c04e8107115622f4250862c8c9319ac1ac83570a0e1dd426c463f81c62442316c66b06b20d541ab85070c6a487a314c66b0a0e042200ac4e907d6005422d45a386a60d542d1460986a60d5c03b84f107d5133e218843b12090d761a9835906b9038e25580e287674c74991868a81c718240c3809d0f3622c408388ab0c1213e428b842d1192434c42a822301c6233496f80d1076622da071c09d21a6215427c84ef099e4b5431482eb106e21a469b813301d601ec07180db02a118a617c84ce8c131e6c04e810706a60d5c0e7860926a61ffc45588b1086201dc1f580fb26024c0c3ad87650666024c38886ed10aa23241119401058a20f40944609813a4d4c5ff88d288bf1acc4a8442f894a151a19ac4f70d6a14620e7c4df0a3202740e786b50ffe13c445841cf88be209c278890a82130d641aa8334813b02740e78629021209643cd8497013a0514416855110290966255879a813b09640e7809d085e1924485442f839e0274304825925be034421d822b11f20ece2cb835306aa12941d987550eae1b543d98315085e17fa04ec1070c12010c12c859709f2042419c8353010e1e6c29c844107ae1ae426e90b925be4c34063807d0042027422781110a5214c4884860b0dbe167c7b18fc10ca23f0a04ec339084e3e2c04e823504560d4c1aa8f2123a63c32304c2590c1218fc48e46098c5a182448e462d85524b94442460984b212943048087108e252c11292df01a20bbc0848951063a) (ReplayFast.packedGroup 6 0x1486042830306520aec0c2816b04ba4db49c793550b82189225bc97b20e6421404989dd0652271c2d984d50ba24d84829936b0b8a4dac4e887210c2e2432217c607085e1adca2b442f8652472c90b80f5085e020c861442fa0e61f6c18283290ce610bc08284e501ca148403980370d162a8c54d89f90946185c25b84bf11f91a2e3458bab14762e7c30481a728211a2e96a8a4b1482185c2d992610c97164c15f819e89fb2dd45428147135e1a2c51292d50c95075e27e867303ad1a2e5ba8147135e19565ba90dd20e60c545898ad7048e0a945bd8865066e18c409b40cf80f613440c0817b019d192e0068b608c9310ec9fd463fa5721372155c637142d04c688789e0801b04c427e800d027a0aac09a462d956618dca5f4629975e18dc59646278c4e01e403b89648c4f28ec03a89c68c0f0ca430381048c1316cc2da8a3a8c0f03940408520848319d412045238e764dd44e842c7858e1b7a00ac0150a45000e00a80028bbf00543ca45a38126469a2a8d2531725152e207927f21bd151e2d993da8a77069c10d81c88a6b010c8fd44d98d6614e222fd16d012613644f0845f0bae135226cd16d0126441435985d109aa43444bd44d58b6610dc1118ebd0bf60b141609062899f110c1e9447585fa4d7a238c31914e9118618d8ab288bf434c4bd445ba6da09b2217c43d086a51e45d5440d846648ba203d0d315610fae1128f3286fb41641aec7431319007e19b8671060e007c358932d0b5248049a54359a71e04121abc61910f90d5615e8f9681d703ac961806702f50d4e195840c862b03ac83d92c301ce134403d817b027e0b74067818085a348b48539286835f0c440d742c989f61da41eb85c309ba181c9cd83730aca43a4163c009089d0ad61948671045a08540a042ab80fa05ea0e5c6b321a104269b084230805038e2b2913a802b038c0a3801502120aac4614109802a245c00a80e309da04244a285470591042600a81cb127e245c15588c3060e0cac358834b05760ad443f889f01c613b417b82390c3a0a9406c876f02110aae0a280e2839700545ff892720e6227c8e580ef01c60bfc00a81cb0f9648b448b41cb8c7200541ac83550ee211d424e89168213038c1a9835901b21182071c0150212245c0e5894501c612745ff892683970aac00a81091036072c97a929d0abe1a540718497122e12744938213261218aca2686072311072e00a810901c624fc48b8617093a13ac493930103964c2418b83331186227c42d82a7043e238a155c109002a0aac49f881b01c6245c24e892705670df496f42ab8d2a005433c86bb0397042400a80e3122e12741644127a122208a04fc09f21090496189835d03960aac32d408380fa020c01041178ab2155c42f410981c6042424f84a31221042607184a302924d4c45b4107834e045a006c0950019038e084812501c6041c18a82c70a0a4d4c0a484e506a60d5c45b82b310d24b0c8ce807305a2049c45842d1886a22c2163c505080e23ec48884e506a60d5c21784350a161e2c3ae86d507d60b44163442f829222f2203d19d10f60acc488435d807a469493f885e862b0c54092810906ba24c416688bc86bb0d741bec0e501be03ec0a8435da5be4d4c46643158292041e0928109002a249c18a9303020e24fc96f930d01be026a18ac01502120b269a98926858f0d4c1ac84eb08b50aae99a885e81c70494084801505560b1c071893e858f0b1c084812505560b245ff895485a301cc95542c9858e4d4c16442cda2da0ca485c92df040204fa164c149024a027446942c7821204941558933013a24c2155c0150556249c272891106ba185c313876b10f61f448ce911711f616cc49642ab97fe0aac9a988d285570df449241378d821aa2092c12505561ffa092c54b021300541ac8355024a206c281813705921ffc1948407105a472c83980ef0ff211c408487730ef20b3416382d120b21cac31c8281062a0a8494f8826862b005440d867f0c321fd482a882104660c52203c125085e41cc3fc43158a3e1fa2084c12505921ffc09b80151036140c0848669104e1ac494f8ce1021e3112164c125055700540a4881a826f049400a881b09c2203a092c2ab0592101c18a801511fe0d4c09b92df01ca037c092845f195204340a8445f81be039400a863f128a026c842413789fe00541a983570eb61d9c22f813707d610dc49c445f802a0d4c1ac80d108b6245a203c2ab0592117c96f850306a60d641aa80d101ca037c18a840711f1117e155850305920d4c1ab843509c642e40398126880f116c3b3877108e20fc607781508593101c16483f108be140c267835306ae052445884350a1612dc3c588370eba0c3c96c83ea88bf0fc42038107802a041c48b4137802a01cc03c8137061e2102217c50706b20d5429d43f18592101c267801506a60d5c290807309aa23fc22f83f10b722104040807b085d117e00a845f122d13561648407099e19a426a84d9087a241226cc5030a420d4c1aa94970652050490b80ef01ea019c08480210072329420d8ca089ab140c290807306a60d5c26c42c9880e135416444d9886a049a164c0e7002a0b2407384d901a2133c29a8149116d14d6281835306b2116c36a878b086a142a26cc8f9056621ca26ac0e507b9101e00a835306b20d54485893f0a06138c20380d11242)) (q (ReplayFast.packedGroup 6 0xb1c1f5835d06522f2c8698bcf155a42945248229179e101c55643eb81aa056c0f0814720e6277421e86b113c214144cf92870fc61d8c1f54407a6b605521f5d2a513a10b1e22f815a8557097492d8268849314a42e441e181aa13fc0ad8671065244049868175a2b603c20adc2ab049241cc06a82c709ee434c0ad888902ea08d422081e10c8a101c0a289dd137604c41f544078c8a2ddc0e58b5507d710ec79b424981aa0aac16383eb013a42e418984f70ce2092410a9373272a50c403584dd1112113c85a91bd19110b1e15580d5080e13dc338888902b61da42e1844107ae4a5488484dd0aca0b1a0add0d302b613dc230814513ba271c4bd843707da41cc44489e1133e104c4dd4461a1a6056c27b8b7716c22a1421b83ed20e622245bd8b1316aa104e2eb8412880f12d406a42dba8064a520f0c3d709ee19c426e84410d5e4d2c04885150b7a182c2f081e108fa113c32382db21ea00248bb43ef811e37ca1f5c33305090cb60088386855703541968b7517960fac96f90b9261a037c5de809d179e0aac5248249175250548698aac81030204010432d81aa05240a38b77135e0cb48698a84865b2dac96f80df013a2dec98690b905562894a0a824916c10aae03d8180841b01e42db81c883f7182c065844e83630214164415986220abc11d91d10362188c310815881ab03540fd83ef149a08a45e841fb81aa07ec1f78175080e0c9c10b82bf21660d8416c82ab02fe0cb4106841d0d064ddc0cd42ab842e101c19382bf069e1acc82a80b70c8a0aac1148b3f085e118457e42ab8c8a285c1558a0908c30a946af41cb96f618dc5894175839605d21f7c45f07dd10be5e98637167d0fbe869815b01a907ee06a81fb07de434c21742ab8556293a217c42f1492086c556442f885e051c4b2821b12f510be10b8598880f101c557822913f1101e111821b14950fbe22f81fa86af47cc306942483f707ec1ab83eb829205144ed435796ea051c4d741fba1a607ea116c0f5027d07ee06a81fb043e052455641fb81aa0fac32a8a24839708941148b7682eb28941158a4a82b7056c542822b155d056e10f822316ed035606a842f149a2f441168b7902b62f54203916d20e6024c5a090a502a9056e06a822d16f210bc526817513be07ec0ad81cb1561056e03a84b725b62bfc1fe8631220a1744a4b907301de056c5a0422d81aa11840bac1fb030e03542178a4d03f64b9457f82f517a22de48398b4106320a8c1168bd504a61ce48698175156108b69728aff20e62d041518239063242148e5809301de094c39c87110e460a0431893610ba245ec20341fb81aa10bc5268bcd17a207ec5ea84070a0a10f495b85b7175a051c00689de83f703542178bcd06ae2f44869832b0ce610f452684b7028e277c1828bbf20e642140fd822d175a16dc03c83ee83f72ac45a0831f239603d452681a70ce607ec2e8936120a64dac082806d0e420ba40b981c287df138438987190eba1d8c1f784bf254912de0499084885f117c2174471a4661f7a217c0d516f210bc0288461828a277a1abc0d506ad10be06a8357179a181c0a389de86af2f340a48b78824314a475a40d5a1a6035409084f506ae0ca4a4b921709b203d40d4804307ae137422790b5237a080a0d4c4af08d904861ab8121155e2eac96a845f1495048606a8357065210bc09081a9091a41cc27984610c4e172c3048da30c5a18a496a923b149d11861ab845f860608cc85041a9a2da0ca488286b307fa4b6c99686050352107428e912327ce0c0c04786271bde02e4684442fa1a603541ab842f030e0ca48b6907312f62774049899f09b227849f487e10e2e055486a8964885f03541ab8187138e117c4ee4357a1a603541ab842f08e20bcc0a2897b13ba27842eb924708c2271a238c42f06ae03545428b7716f626bc2eb82ff248e2d84230c6b90a7110be1ab842f05e605144bd831b20e6267c1538523067910be06a8b7706ae26bc2178b610f36125c2578b6b16aa48ac30b843b0b2e1f443e986c70d9219849cf85fc885f0bfc03b9357086e241c2c9859706c62d5425784ce86af10bc06a92e50d7212dc11a847108c214e41ab44b781aa014627c81ab061e0144099800f03bd10be06a827d046a11c49729073085e16941abc4b7097a0d5c41f84ef175512f63018a3a896f298c57492d5141111c69728a8516ee2b5c2388a250c32069ca1180b50882173c79a4471a5ca13e45bb8ad716c20be49ab859711122d520d4c6190c2e2bc206ac1a90672434c06a41a9a1a611c427e814513b62ab40d48bbd062a41cc57d907d167906a652492d5035111c60a484fc88c30c74230442f863611c213ec337020a06ae18785e281ab13f406a8aad0356276c13e8a49034e01d45e5837d8f0645fc3e1427d84fa02ba1aed073167909f683987db0652041415f82330ae106ae5de8aad0c0e29240d3861724e206a60068ba881ab051c21780d512ca25ec4ee843d0a3e16d43e9840120e61c2c36489e10c7a17fc3ed81570c950356194897b09ca277406a89e10d6e0d6c963837d0fb903564ee843d12f641cc8e59085133e03bc25b8329020a008c18f809309ca19a44e884a30c2e14844c6835d05f202c415282390f961f443e987d7097a130c43292630e221c8c3b586c908b21cd431980d5035609f42a681a90005) (ReplayFast.packedGroup 6 0x52456f823f15a6138c21a907315aa1bc4560423f801a07da0ebc3050f0e075a0fbc1471309073630b898a82d7088c10d8a0c82b309a43699158829f421419b806d0b52414c9b040f981f20cdc2848bff0bba0c240a782bb20e64154842929f062a0f740c2816b271e0734131911d26d6157c9b085e30842128a0a7c5dd029203e45ff815b028e0c542cc849f0a060c2419b8509136626b4111843d254a1e243c5878d0daa416436381f7210a06140ac8771062a127c19b87db132e18e483080ef057a1a2c1ac814f0c224bac82f41f7935a112419b86c1026e26d4048863108ba48b494c85d10bc2034416282c1054207dc323823f1741177607c85dd06020aec839801f210a1f6c1ee818502ce1ca40b9869b833e192e11f942d0c49177607c90730b8708d419b87db0b0b09c40824501866e084c18590730b09128e280823c839718d40e542b1864626cc4ae89ab043a1d7207cc149028e142407c832926a64b1c163850303ea0ac409c86b713d610f41ee907302e604fc0a08645134e1a1c07786f90c7227641ea841719a6418466884e108921dd2158c1f506524b1c9a982c70a060aec18082b127921f8c3b183dd01d21ca40b98687023608f424b83d72506170428542b186524b1c28486b683eb0ca4963850904261ada07cc64b136e14140fa89ab09c610d407c835d0eda26ba07cc43509c614144ae92cf034e03e44cb81b3094626b207cc2b101f107d6325850903ea0d742e189b7135e4f243f18763093e14144da84e505a3142c21e89b283eb26dc284895d05a226d427d81f50bb90b4617e89ad05a241cc4cb464b842646743258b8716d22dcc21a92d5287228b41ae80d48c970c54200c50520e6084c8ce8f070a121aec200815b21ba191432586350a1602e46d5440186164c040c082dd0e5107d620089b281f30c8c11d908301f24954049863102e21a6c83281f48c971e243c5905720b2486c3258b0e880316b4200476d893e21bc9e4445181a211423b3c5b508011d9631c8b4e8eb3262427189951322263424f86350eb11b8e15386e28d2f127c31a86968ebf0a9c562475d8a0a175c2db923c8eb7127c25189d086ab0a9c1aa47598bae10cc34b435b86b6053490d89dc8b8713ec2e185dc8dc718e437147578c221cca0d8c6710361161609b86c1285616123aac0ef0c76486c8e690608ea3467498892c28e9b1d34304c7510c121cd23a8c39f07560eb46b4474f9b0646cc1cc8d728e9b4fbc6c04371807a0dc2366c21d2579007e00f90848bbb0c342ee42f7909e1b3417b41f786621c443b881f702e249643c090ec84330bbc10c416f862613fc951816e8e6718d491393c88b0b421419b934b012201b42c2469f8cd61124399869e8e7f0c7491047058d7e1cfa17bc2f728a51b9e17b87050c3a1b9a3a5c70524d2213a3a0c7230f091cee17785b725e21c1c39d82a92111038607080e900411cfe94e901525e90e0622183808dff141c31a9297218e48b2349c5070c6a4b9c94b43818702457c435445d8892117233dc6ff24cd02ee18e80ba8b470a9c9f487e50e821f8438b87df0e4e18dc84482c5058650042d1828089df13bc30b939d236a19ea10cc21925411506274854084331cfc10c41e98c6e0a94349823903d11cde0e186ac8a47244c29180688573125c15c43f78cd611241fb469385ee4aea254c44309524eaa2dfc3110b7e156434947359f523fec1d38d8289234d9c5c084908e6310f4598471da61e1e12264c63910c911ce264847284bb29145e341cd839a09722c2c58508b5118630884608e3319c427f930d02ea4b7a387d0d312e505fe0bf819e8de3128c0d946978a0a21bc34b46ed8b6e48a2375c5b917b90a1e191866b050d18b617f862c8d4716cc2db8a1c8d3b45bc8d6469980ee01e44ab45478436088c52c43eb86420faa106c22904190896277854683bf03940ef4135844a04d22fac5f70be91a2e184928882ab08740aa465b8aae42ba305c2ed0c15022618680890d1d195627384e312ed192e58c929b142117ee2db85fa84330bbc10c45fb843a17ea0d9c5050365190e52c85b314b504d609a8a89045227ca09ac223043628a2038c14105be01c409a42258456087c11289fc82df05bc01d80370cb509ae84286be83df07bc135444b8896124a06dc0db08d50dfe2bd837e8c7b14a4856444b8896190a316c2f9132118a629291708bdf3cbc2fa90070bde40422fac5eb0bea4022313d37f212918367a28d97014e38ea256c43d086a2a7a235c4ad08d5182e17c82f7136918261d883a51ac917fe5888b0f06ca2c322f1c309210d100621e84008b93087c4bf45c1887a10d44e5459989ce13844d641ad835a20ca2b8d01f1f021944810454d807a04521bac3d10796156c1ba4523813a1b02290ca6d054a297a28fd17d15ba185c56a445d8c2e1172144d2f90dc20a247cc44fd863a0c8c9ff44cf813611348fd848e89873dac6b083911ee512f66c68e35014237ca21cc439248501c62698070810310f4576407b80f6020225bcb6716be48fc56944618d7e4bd20b4c2df242e05a2209c32b21a9101e21e80b086bb0d740d58181a6020b7498180fb012a06040ef92d286bb4d4c1ae43eb8c6e453c943435d82922ffc0a389b72612265c94387e30ec626cc2828147029210f495289ac858f03540ad86b50d62))) (q (q (ReplayFast.packedGroup 6 0x2cea095c01901f2434c0d98007018604ac6868081047e078407d930903020394089814905422dc42d78b108257006486980f90366001c061812b05624d4c0f042b193ee2a64554929b0f9641cc82b85dc847f006407c90d30366030c09580810d3641cc11f8a23142a18bc10f835a847f05245af92d516e104ae0a48a8281872f245238ba725aa2aaa00cc0070d361424270812b0a0a03e48698081036608fc0f09353260603ec980930905aa4dc426885cf0d76060423580e5003200e401b8115092e030c0a484390eb22c62061c61f016239947438fcd1d9236a41d180c284ef039408a423f81021264839823f086a09dc91f87cb20ae486c9e48a7084ef2a843b68b32847f126428284e10a1602c43c4905724364f2453d41b3800e03e434d8509056a1c12095c00701f20524095935326064e5c5b48a2d151a085496a8b86825703e400381e10a0612648698081025641cc0d9923f01621f4421a86c7003e2cd20d9c50317762d3c21a801f251a4a92095c00701f20784869849925be4c3410a80df056a054408682350a8903e60068006803f187413b4007828e434c095864701f2001c4e289790de24b5400f89d68257051c869808101f2472c0778bff20e6001c941875b0256007c06a8503036610d416841b3939a1704058412ba39603bc5ff907302b61b4c31c850320c21de4862872b0f1a1e14835850a81f3001c07c814725062764378812b13a903e60a380072506052486980f9047e4d4c3ad80d5058e271c4f08435060e06ca11fc59b056225ca07cc149000e4a0c07c847320e60ca4281813f01de10d411f44738652273c839813f0eaa266a07cc4990b3626ac21a907301f1101e24f82a50c72142c2a9828087d3127c264435b85461cfa11fc4990a161e243b8906103eb18d431c89a6801749f439c40078d36001c25d84e709c2481c4c589630de24d4c00f89d113b208fc86981f50dd241cc4ce4007828e001c5ff800b13a21bc4281801f13ae127c4b189d5087a2012005c00717fe1d6c8e580ef17fe41cc00580d505a2434c040835b247e1f2c3b89061087a18e40a6435b887a27a2168c5030d36142c3c4877120c20fa405886391349002e8e580ef0d36002c352815b0a061b4c31c90610ef24314395878d0f0a0b42003c00713b21bc49a989d1093e258c9a989d10652141434d898b21a641cc09f8979133a03bc90d863b0fba1f7c14390c508e504ae9a989d1093e4d4c4e8850121a625e2003c12b26a61d6c0959353000e0b1c06a89e113ba0c1c21e81b39a3e06cc4cf4007a0e6140c0959353000e434c0408407094648fc3e5905706b6486c4b844a393d214044c044078caa101c4f6400782564d4c194869b0ce213ec18390d307ba0f5c84984dd000e128a095c12b02b64e5c34d86a50a1208d409a876f0d7a199430f92ec8edf0f5c98082d50d36142427d86bf0d1e432c2af92388d4b05244c24665829226d213bc2a50cc904ae224849908ca166c282850921a641cc11a813501f21b4c216921b0c761f7c862906108de03bc1bb813d027e04ac8de8209276209dc3528f5a89930a94264475d84721d723b6c61d054a1cca3b3c49901611d7615282f68eb306cc5c346f1828e05244d640f98a0603e4369c14922a9166e0a38149136d11c6238921a834b166c0d2469b848a190a32ac14713d5191e0a389628c87434c040460f8f824f8a303c43d13d5178e3218a3e8bc3012c8e4925e8b532da490d8b0e82ef01249b481768b3700fc1324491a6ce12445c0881311e913fe1cb8fde805f166c2ce802e891f13fc37c885e8897112c24745018a0610f443793be880319cc3dd4359843645ea160c201023109f6033802084873a2c8ec41078bae041a11fc4e709c22752116c23b14e507de24f80d483eb139c2d4416587aa08f207cc86f24350206040814901f207d4040814901f2297c3038149010203e40b281f5828e25ba0b2c149010203e452f8359060a0ca411689ef26a6298c33990732396053c00f8a5d05d229a4533863901fe090c2da81211b4503e60fb80f908be051c19492c726a60b1c0b281f5130619544bb8435093e0b020b2c329258e4d4c163905505760c043399073210a053c94f87db05d208fc07392c30ea2059434d40f984fa0c5407c427d84fa2a340a3840112e509f607c850917fe0c5428041f784fa07da2eed21b14e509f619492c70a1209f435b84fb26a60c041ee83d7047a1ca22d4c4e112f116660b983dc858306cc839897084fb0ca49639353058e002c22f919d028e08fe281897f12ae0b044c041f7a33a03e60a389728103020407c8149047e09f422f81f6847f02041ae80f90292117c56f8ad7260e07dc0439363010e2b4c56a84350932142c839878927ae2b02040c0f9029208fc04081f726a6007c06a814707d3140c4ac899113260b0624f843d101508be9b59360810308fc19b867301f2052404e9073210a472c07a82c1060a053c2e782e90486070c090936107d2107402f8da3057e020411742c195ba280c96a800d15a508fe07c823f06b20b041839353065203e41ee9073000e00242cc81470eb1166633883d709f61374251c4a305d206d429b844e8947183c12142c1828e0b021acc50928ae0ad435b42c58a4a436a040c43501010b064ac899513261d9c4c8426380ee01d4503423f81f2) (ReplayFast.packedGroup 6 0x6ac02c808104262d1c35d83548103001c5828b0323022bcc24e80808037001c00590730ce602748e59085066e1f6c5818b4701d60c2c073919d258618e40a7916505d200dc11b81270576006c096c64b20bd049e003809d1606472c84280eb14a60c7c0778059054e0bbc13b8280824b001c5b64083800e2bca03ec0070cf2282c0628b01034e4b54a11940515d501660038b7f04262b62005c1250106016427c818720e6002c33c807d05ce125c5558a8314e6141c30c82a91021020e005805900fa020c092800d0636087c2a48603174d0496005807100b201f40c382450cf2173c30f86b9046a04d47ac40838016016403e9073030e0b8c03880830163061c0068b73144619ec5af408380b241cc0c38465001601f41ad864500e2091433c85cf0c3e061c04181351ead021e152945e8107061c11a407d830e41cc33c8245066e1f6c0388235026a11dc08286130046039485180390b9e18646a68ed91e4e3c5c2bd806b8722178202cc0070016016455284eb0c3e41cc53b80710c720a9424e860f13f501860038b2f25aa286202cc007001619e40578007001619e4122867320e6472c19b80f5047e075c182805900e2053c9bd85cb05d2070c31c8da280b3001c59792d500e22862005c059030e41cc005806114f62a2c55d863905da0a8c18c822b0a920cf455f87390162472a030c059030e41cc0058285013a4b7c18b80d100c201ac2a48507045604b4553406b85da2aac55e8a7d0c3a08ac0934061848a2a0c5468a6d0a422a2430e850724d6165c09781a914fd0166003800b156e4c3404e8ab90a0e2a9409683dd150d002e0ef800b00b20184028800d043e15245ee8a5b17760aa42db80790431018600692df01be42e4189867109f21194028821526e604f403584dd091e0924227405983be41cc0c3800b06b61194322824505ba4b7c85c930d059a037c03e80870352020c0bd835702de08d409a81251ce6016402d8ea11e323b6c79480611a9d0b7635c85cf0a3e413a166d07308ca19140c3835b00a208d409a8215041b387c0528d4e8017077c106821f001a472c842857701ea03bc04e907301360394851807300162d2c50e873b166508368e590850aee03bc04e818720e62c64515831f04720a9431c82f5034e0a043928707170608342d28b6684ef1c9c39e852c847f001c29141df800e01a497e81df047d018e1c48062847f1c6405741df800e41cc04e91cb168e03bc18f8239054a18e41408bc30e461ef400f41b181de002e005812a8357001c9ef4149834e50a207cc007178a001c5e080f91485051e7a181111e1104be54085411505030e00380688103118439940078292051c86980c303be06ac040812f000e10f44ea4007800e139433c835d01aa08fc040412f8cf2001c1ae80d504ee48fc21e87cb20e6415c09741ab8102001c33c835d01aa140c27283b3103904be90d814c8187030c0ef83e91369030e09781ab059a434c003835d0362001c1ae85050b82030c4bf89dd13964f2424f84e310dd030e003835d01020ca4839813f01de030c4b8899f05ba266a166c2cd03550b762eb84e30d2d06ae0ef89b3000e0b740d5870e85bb138c16e89aa835704bc2eb800706ba056c21e8696825f06ac097859b07d3117c00343b3825e181a16ec12f0a12102a0d8c1b107b906ae16e832922da04fc04a817b0356001a16ec12f170e12d4003412f825e190a13bc5030ecd077e0388006825f052409781df17fe056c28191cb01de41cc8aa86f10c724a5c3bb801e83bf0274097800706ba077c0ad8071025e41cc0a483e922a9077e003812f028e01c4332412f8826001a067c6d50f7e198203dc21b099901c606780df03be01c4007807a819f06ac08282dd061e04bc067813280e3039406f81df013601c20c0c18101f609da098c1f502610d6e31a863916350d5e0bd813c86470c8ca2342e389fa2a3418f8b1a81c3005c15e80e10d15036e22680da85a318ec238412d893a04b20bbc02902ed072e34a81ca856313ac22e405380a60ac2095c2ed02550b2628392e88583125c30442b581022992030c39100c10ac6171835685570c44155429b87820eca13dc6710591091e357827a847f140c40e41f7853600020d9c5671b4505fe160811a81fb03f483b4127824e04ae18c87c4820f16d45dd40ff856e05fa07cc229020d030e152823907d502c6077874080330bb41ad4007800e006404e8bff239641cc077800d016234340f085030c86434c07c80c325ae1f543b1843503ee142a07cc5031a1a2aa45d28b3b086a08e418f840681870fa459540b1800e006400691cb01de42140499073066e2ffc04e86730d36434c040814f0b9e07842818499018604ac18282e901fe4d842e8841d01f202c426483f308661cc207cc4990a06138407c84350a161e243c787110ee21b2483081b30c7228720d9c21b22f617ec18f83f281f32ccc5db8639087a03e2095c4990a06138428481370c6241843b990c520b21e342858149086a12da061c4990a06020407783370ce61a6c061830505d203fc9b0841d025612b4058412b954229ec21a863901f3187480e40c381020cdc28481370c6241843b99059247e05245454019800e0064869808101f206cc68680c30a0a04ac194935303c241cc09f80ef047e091c21a881c848f091c595423f851e)) (q (ReplayFast.packedGroup 6 0x13ac3cd849705fa16d433c905d0ba2080c1bb814301aa141c31a846e816308cc118821713fa131c26d8abb09ca2abc1c08a93154e09644fe8a9f098202c2272d105157a141c2728635153e1e6c101849706ee2a9c237c449280e431c23744f189ea4a52272cebb059619ea263c231046603c42638abd009e2aec19586b30d5227f44bf807509ca13d404784c10b962a9c30b8dff0c0a4cb2272c23101e2131c55e832b0d66146c20e8140898f08c411989fd12fe0bec9a9949709b603540778abb0dfe2a9a260c43313fa16e454f44338b6a16cc4fa4429930201d44ff440b8ada01d44e741078bc6102c2db810688171bac5dc426d92c216d44e6412d92d21bb44e540f1a6a601ea04bc22304360d72043cd07016a361203dc00b03c101be043871a80c341cc27782a109ca0184251806f085201a42e1406fa39603d4034807b012e03a408d849700dd01ee5ff845100160c5421c84f1011e0ecc03a82fb066e19cc166812d01e2053c18f830d05d210cc11a82370b6e10dc5fe807a80df2ffc228800b062a01a404783b305f6047431c90850126472c07783370ce6434c166812d01e2053c18f81a7061a0ba411b806f0ba20d6489887150982131ca06406f866e4db421c83b326c209b421982350ad216dc424406189ca0a9c03780690426002c8ce849f03c201849cb84ba86a317d42f785f10bf240d2179c2f324e90bb627984eb05d90d2e1d287030efa129a14ec671061a4d64197835109ee08ec29b852f0b4e16ac32093a90df20abc14e418788160814583818709b62b6a102c40b015e2644102814515b50816102840b015e18b457a9353292e1acc57e80ef09f9081620580af13222bd40c38adb26a60ca4a4b8afd01de1404891834f0696085c18186930c2e2834584820514ce069c29c927115d9140657a818715b64d4c57e840b292e03bc8b680af0c5a147420e809109fb1bfc5844187881602bc0a28990815f061c0974007800e02ba277c0071225031600380c489cf001c9bd44e5800e4602271c0072745138600389fa89a3001c55b44cd800e2f5a264c00713c9129e00384a68977001c53b44b7800e268225ac007159112b60038b228947001c58a449f800e2d1a24cc0071711123e0038b3688e7001c5524471800e2f0a235c007178911860038b8e88bb001c4ed4451800e2dd2226c007179510f60038b7e8873001c5b14435800e2d5a219c00716f910860038a0a883f001c5754413800e2b62205c0071601101e0038b0287e3001c58243eb800e28621f4c00714a50f660038a3c8767001c513435d800e29421aac00714850c6e0038966862b001c4d84313800e279a187c00713790c2e00389c885eb001c4c742ed800e274a173c00712f90b760038aac85a7001c55a42cd800e2a1a160c00717610ace0038bc08563001c5a242a3800e2e52148c00717b10a160038bb484ff001c5ed4279800e2ae213bc00714a909260038b96847f001c5714221800e2a4210cc007146108569cc8128841b12947d3820d1cd2048c72b420d9f4e3bd46f4417b800e2a1c0a2897c80df001c4d08145162901a6003845f1226001c22f8071239603d483990850ce6075c1848161057a01a4360820d0c461a1c34286210df24fb4227806f08421f6c1ec817b26c2417c1488728841b42141848161057a1da40b9826526fe451c13081e500de1a2411e41e9800e0b4a0efc00704f104ce0038b49054a2c12073c0e70265075e0038bff1225071620f8f8a83871acc28e416f92c61b8c4ad4147800e278a09bc11d03d104be00581e1047e12ac27c8519025e2ffc35c41339a9a029470e412f80160acc0f0412d800e289c5bf8b6325aa2a1a093c74d0582049c39a83a31f69049e1d7938c81e3001c0e24017802e036a075c0bd016e3622073c0b70152345a06fc007270102c603c84ee80a31c0409f400ba1a6002a00dc6c10185003638e812a8017006c0c3800b00364b9404e8a5f001a29ac0288a6901762982028c09d00364b940058a5f14ce08ac02880de813b006c0c3801b25ca002c839800d013a02c410f82f301ce02ec38482a7158d039e57c86e3159d02c604e800b0036003483984f925ca0b8c56f926701ce1f745019059280e02c204ec09d0016006c006821f20e64b9407580df16162b348c1827e81bf119400d90730016003432292e525be4c3406f823501e218d404d820c81e32be4567849d0c720a9c0a340eb80a2006a072c2210b45027600d9073001600349728adf15ba2b0496f930d01be2b5456d93e90fbe43141f882c8801b41cc27c92e50ce602748e583370fb601c407a8135046a03c40068477004603942e5805f0c26428c76b8f23007215ec6a4806b1e25039e187813308a22b52040c49d224a0ac202cd3d90cfd006e003800b08ca006c15a830b04264b0c8ce8ab7153a2a948398a770c721b8c5438329057645b408283150ea250f44fd911d0b9a16e49b58da28037006c02c807d800e19e40574059803619e40059073239642143ed8059060a075c03e80e725860aec07591650ea204b4a1e407d80e201f202cc337210a472c00d867908ca0164185919d258603ac8b2814f026e116c745817280b3001c00d800b00e2282c96a800d15d5006e003800b003601641948081042602ba040c0070e322c0a02cc00708ca002c839801b0c8a) (ReplayFast.packedGroup 6 0xbf4061907305620c7c0f38343068219a433980f1029e051c174811d046e1cbc3e5922b056509560ef801b0466055a0efc0c300fa1ac41444157851201f483982b106560d241b084cd028e0bfc82a81870472426430c82a509721f44068871f0d8e09540ab83810572068a03ec06f089a002c03e81df005e01f4169833306d901f6037844d0016077c194836d00fa1334148806f089a002c83982b124361f740a383070466047483982b1064219ac1ae81a705f60a1c3628187076f08dc39483dc853b472c2774289825e077a13cc617093a4ad2132c265051209e414e8d7487030afc08d435b8c6a1d920b7c16f0bd617a479b434b834647540cd431d8c3a275a18dc5290a550c5e30c861d178d08161028420861b3d1c2f48f48840b101c2da820480f301e403a830a85cb06dc20542e18aea180216ec5d71bd9096e89d933104b5075e111822b150506067af8f6d0722355a06dc07700f202ea037d35300de12ac0eb406f85ba03ec170930300de4e5c8399301062e06045ff80db26a6069420d8493089615fc248820d028a03964e1897501ca26fa170c53305b9095e229834a841b05144cc406f81f601bc08a410196be01dc4d6406fa72e03ec16e9073260606045ff879b01b64d4c0688185095204641508101013600d412b806f130a2b445698ad500ee0d941064257961e2c3458885ff132e01dc106c4a51bb501be11c84a90f3601bc20d8493089615fc2488b5316a226a403b86e680df08e428b84df09ee147c305926304ae2e1c0378a8a82030b7483993532606061407d81190542036c25480d126020b840c08bff0f36002408090fd28ce133ca2684df09ee147c1728683041a0664936812716b508364c28ad115a62b54218820c85cb2c3c2ff899700ee377216ed35303ad036e5ff80fb0a9a4c0c04a809b01b64c24080863d0dbd0b6e90d85d721510b061579284853b0a241ca8d8e8513099413c83ab072635da13cc3af075a13fa132c74f23660ec41cd8fd284b313dc2df422184420a24370879c848f3d947bc83e31ba508b67c590b4841b0d941064221851208841d1838b1aed08866b483971f39078e0f186ce8417134c28d420784420b04105818725ca081c4e542218582082c0c392e5139605145b2420b84160ce409781451395082e5b2935316ca082c8398b3084172eac07889cb0eba2e8a103c2c105764b6c1808bb9292e4f9c9a980ef0d6a2eac5db86931745076e20d84030f5610649b041d383a651746a241d391520e9c1cd8f0c8397351c0e58f1f07623c820e5c39b073a3cea0e3c1cb06b62dea0d2c51d0b22145a0b7cf530bee406a090c63f26c102ee05d935312ba4e5c4ab812112da41cc4ad8321038d02ee4b280bb20e6256c11c812112da0694a2480ef292e04fc4ae8333259e152205dc16f21a64b3c0e9896b12c613ac05d41d392ae04844b6816f12ba0c744ac831b0ce20c344b480e512b60cbc9849359053a01b40a041c781ca25a205dc16f12ba04844b6831d0176185c4b288e3054e4c244ad416fa6a604844b689650a0e525c077863512d2071c090896d250205ba0e3c7df218a4a5c4b1416fa1a6255a090c31b02de1acc090816f26a625940d2831b02de013c4b583fd0c62258c275929923c61d0a0d2c2a520e6256a0b7c95d066e0c6c90b907312b64c04153816f12d61abc83f92e1012212bc8918247216e130c4af416f866e4c044b2907302dd0486103895881b313cc90d80590fba1844372885104d103360c3840708ea020a058c2fb254e072201fd05b264d00be10b8231046600bc0618341068a0d0c01f82d301861adc09c84e109a20bf42da91cb01e203bc173807509e61e0c3e587d30faa4d4c839814f0e461c2c36486cb01aa12ec3ed82e90f86071c32481290c7208dc16581570442034414082a5033e0ad42ce8c50807f08c401780c306821ac409f80ef04f24d4c83982dd097606ac283921b0fbe431494b8472805f136c01f802f016208cc118949722da03c41949217019a13d4220879b02864ac40649461040612044448386819b03c44c084290652525c55085cb011e10dc2db8deb26a603540668df71552126c2218a94819b144c08692c71b5e2aa406c8a68807f00bc119823109b627fa017c03f046608c4078895705fe19e4058949722da048406685390f36050ca3080c9040600bc9fa4143888213d416d840e819b0ca433c84330b960332090d16d0cf24414359841d0a7210cc2e5808f13ea10dc34c8dea807f00fc05885b50cf208cc11880f10a72172c0478e030d3201d44bb4103a77642dc105403f868202c433c8233046200fc2e586b30b6a19e4066d35320e6123406a8da30c7252fa064c525020500fe1a186b3068a0d0417e80b10462085c0a1802f8cf213d40ed80d507ae1e6c22083430d660d141a082330462033417286750cee00fc017812104060edc20490df1d7204fc132818b01de032453086ff14d5048601f81d3033d033627a81db07ae13740909461237a4d742279169019a0ba2090c3d70f36110427a8203076e1024090847d027d050e17e85b502862a3c55586490f5e1ec482b870720b21a0433e87b5096618445309215045a06920a1c79b092e110427a85b50cf2185ca0387cb0fa21f4c82b86c70d92192454b814304b2492c06a42598c6a1a442f686608287)))) (q (q (q (ReplayFast.packedGroup 6 0x5ee0dd81bf1d6105c60c092f71aa60e5c7ae415587a2099400f40f9848e37341f08dce81630f34110801e80ef124400f4059a0e6016403b8085805e4f0203bc059042601ae869817a80b301640f3806b00d208d2035c1e709de1f6c06192fd0b090166037807d01860b1c338806906521ac40d5864500b209dc09f810502e61a1c75c86f91b460f5c2db828480b34efc3ef90c50a0e0ca403493f901f24ef4164404f86ca007a011c7070dca085200fc143003e013c0fa80b116b613cc17f843500b22d7419b815520e62ffc0b88b550c72008c5a884f50f36110424b912316a6185c916827908921f442b1876b08b20d8c86f9295020a021475c941e8047013c0fa805916ba050c5ac8bff16aa41cc0b88639003e472c077908501260cdc0588b5b05fe10fc21b80770f961f4c48390d3020a1dc436d876114fe008c11284d5044612fc26285d5017e01ac23c415583ea013c21a81550a722d420aac04f03ea01645ae80910ba2421404980b116b6434453f84d516b102c60fa804f086a01641f68b5c80b3050c00f804f03ea02c45ad82ff00de2d545a984ed00b241cc0b840b18162013c0fa806f16aa10d45a986950286007c83981710c76191424e8155143e01d46fd879b011d055602781f502aa29fc0d6843520e605c419084f700de2d542838143003e2d4c276811d0eba2b440b283f682ab013c0fa843516b20c440378b5520e605c431d832109ee02c42838143003e2d4c2768695023a175c111869f0a2e1e6c322842d16a2096c24e924907be3eea058c04f03ea2d6424b804f03ea01bc5aa8507086a050c00f8b5309da047483981710642486c3ae83f70fba1f7c3f08ad107aa4164862871724560b245ad80ef09ee04fc09e82bd047a0ccc0498a7f0bae088c0aa81f9143e09cc3ab91d080b3185c02c404fa6a641cc104820d039205c405883fd0c62013c12283c9220a0a940a1801f210a0354414875d092e4ad45c640b1841205c411c82a5041a02c426d94970e020352104c20d0392050c00f832909b641cca4b916d258e035407780f515c22b942e783c90d2613b424e844901621f1c88286130fa208247fb876b013636a477d857b08b2008c035420d83920ca4963823f26a611840a1801f041a01d43a58498839341cc0b881c90d6a1ac4124814326a6118490d87dd0daa007c125823f109e1262125c1c90d6a1ac4124814326a61184283801f041a0bec03e8307023a4f040178219876e0cfa0e4d07302e24d4c06a81c905461acca4b8b9d01de486c3ef90c505922e320e4d35301aa41cc0b88143003e07243599497016203bc19086930432117c51742198286007c93386930fba41643c18b8a8393050c00f82ff26a641cc0b8807d041a11842da87830f961f4c03a822920ae1c8c38592a10392486c01782cb059e09249e091cb047e03bc421420d88be08620a1c0f1025d040e220814306e6040c9a741f5831a051400f418d867204ba0a4c22b00ee081a058c18d08be2e6c12484db173a4abc839817101e2007c51b8075045202c48698a96816316d427982ff023a0c7c0d381490d9a02c4308824b046e034457383010576099a0c6c18d003e05145ae418d80162e4a0c4c0db1311039606d89c500ea28e200fc30f003e270427b84db135241cc0b882a701ca14640c480910b7a0cdc84290d71466448c7854189861e41cc0b8801f138213dc0729251137618e428c849709b626a415383191386141c0c492b305d60a4a072c30f003e270426d89a920e605c415383190d5e270c07289bf272e0ccc11589bb027e1cfc07782c32891007e0c689a9061e007c4c3949701de08344dd907325b605c40fa89c32436141c3ef90c5252e26e200fc2f9041a26ec8398171137248b48f1801e841b06349a989a8831b01bc4dd907302e21b8c4dc4189a0e605c439f822b137d05c62568171161a525c07880ef13324d4c59084db164e0bfc0c68b1f0dfe06220c6c171161a117c0b88b0d095a03c44cc84db164e2c9458e85b3086e01dc8b685cb011e37ac20e90d3220a37f453785d71651062626c8b2882e30ce40a2812f1331014e02e8053051602f686990da80a7014c2c7858d0b1245aa029c0530516434c3d1405383220a2c0b880ef05420ac41e880530566014c14581a522da08248b04053852206441e882b10516042c07780530a2a06340c4817122a603540e180bd041a2c3205ec2a10c720a0c3929059017a26a45ad82ff09e619fc3c190990d02184450f8ad10b5a465205ec7270e7a0a8418c908104560cf2029c28b0fb6118414584ad01de0a840b8863905061c9c39e818d057e006c21a83190456094c19e821905d602f402981ac85230a440c883d105620a2c0b880ef05422e44592863905061c8c3de807d0a2a2e645c88b250c724a645c5429183220f44158828b02e203bc15082910567118425682d104910a468a9819107a20ac414582a10a2e13dc1488b91137e2e2c13c8b988563064413242918aa218d431c8b2882af01f422f84e1048a41cc0ab802f0c3219e415f8289836e16d41148f04850f434c15a40bd817a02dc05c8f36817b353c05e8d8a84ab0c5c0c34057a396015c84241df8766051405d415789760a9415a414788720514185407981b601e41ec407d80fa0afc144407d84aa055c03e81df003600bc1ae81a7099a) (ReplayFast.packedGroup 6 0x167c04487a3095e018a03fc21721a6025c09a82bd02da0584033807f09ee1464257834a80ff434c04b82bd026a058410b8067015e41cc31280dd02e6189c13493a500fe06e206ec0dd01e6036605980d881e726cc111897281b304d40b080df04462c5c5c180d91709037e5368a8b151a036617f80d881bb04d40b0822b043e056455d8a79157a0bc40a480d88183025c0339073015e191435c80530b9e011c827409780ce41cc05790d3042e4d4c9e084db292e0354077845f249e1acc04b821b044605ac2a380bb0646295a04bc097045202ec4ff8a0113e20b8c4f74097830e29e41478abc80cf434c033845f01be01f411182cc80cf434c033407182ae0ad2033c07d012e08a427040638d7235fc6d584671b2d014e12a822b0a3d012e31c86351699011e0e381450261011611f8d6e804f009c14981e91a7d009e6a1801f1e1d009600b814b004a0644022804700960a1400f8f29004e3b4478685590af248149898f2b1b863c948ec852f00a63c8c0bd854f005a168414c86ef0c66177a025c045057234cc6a08d4f051a193c69f8d511a9a156c902931323b233fc6a5852f00963524029c3f923fd012e2bd80550296153c01685a10dde41b406e863302f9011e0228291002e196c0238d331a82352402a857b047e34fc9028cff030600b2023c57f050a007c8c38f0c808b01146a182851e39011612982931a81009e793864f1e5100962c080170322009469991e51a7e07a401985551a86106c687859f0aae15646a48d4d002a10646a54015829615d410485a10df6165400a91a8804b064400f802523ca3b3a012c025003e0a4c00b814b23ca3c3c2c091d91e2e193c78c859f0aae3c4c294841b03220ae470c82bd056e453478a820f0aea08240f985a10b2a00545304025803e479478d4021841215d40f99212802f078c74b8d23002e08941498285003e3a640008e931d2216048c34017802e348c0f18045008e01240258e0d1cce3a2474980211d1e106c02940219a460124744804b1d26163c0238e6703c63a5c32e86571d3e43c47504017802e3a640388e93077a0d2200bc1e31d2e196474f86531d42197c74781471d46042c6918021076a3a4412b8b431c8e1b4412f90c908563a6c01285cf1b661a1c01a8167014a0e0c00b8e0c8043078c74b86591d3e194c750865f1d1e051c3a28e670b1618142c9810b1a46049c8f685651c8e009c06080630d9e1014079826f0c2a189428a833c802f019c00b802082170b4469181e31d2e042c14842d183c63a5c2328e990ca6196432f8ea11d3e3a3c885819c828f3a4c038cd2303c63a5c0388284821701c474983bd067d01c61908e9100960ddc0f1833f07863a64038856f0216051c72380270666018a085c33f06423a441e18e9903c6458c74b407180963a642b782d303c63a5c03884691cce012c3a986d705a23a3c0858e47004e018a168ce9903c6197c74b407180960c84748835106ba3a7c0f18e9705a21154723803d017202b405280011b6638341fd948300e2451a168c1e31d2e0b843bd911305a10d762b2833d8c0a0cf4390435186423a440f18e971d42194c74c83c3067d0c86015804b06421d2436b8062867b0164315432183c63a5c8ef8e9f0056012c03186cf22263aac7508ea305a60b442b984651d39078e1908e99067a0d241dd83c11a463a4c748804b03c62d0a1a4cd23067f02e4000433d86423a6419e80010442348a19ec33d067e3a441fd8db3015a348a19fc3211d320b3c691433d9a460c8474c828b059e08847498e9100024c8c74f836f08fe193475043219a4602e400083211d260f1c1258e91240a02b46d943338d861b3a190c32100020efc69182b123ca3a42190c41b1c1a029469143178672051409780ba861f366c80582651fd50786a308372801713e4005409d89f202740f0400b8016078692881e0855f452c157937e861b161c9e34081810248b2185c2ff05fa02ea17cc51328e50bae8e58091269642140fd914485cb0b941758faf047e4002175c253047a3ee2172cfe31f4207a47ec42e38642511a170c389094d0b4e1c4837a85a30e241bc401f874e007a167c3a9003d0b2e1d2801e858710c400f42b9894a007a159c43b003d0ac61d1801e85470e8400f4293875a007a148c4a1003d0a2e1ce801e850b0e6c00f42678732007a132c397003d098e1ca801e84a70e4c00f424b8722007a124c38f003d08fe1c6801e847b0e2c00f42258762007a110c3af003d08561d5801e8427165c00f41c58ada0712106c3c51a55082602682e083b70ef40ed409d83ce0272070c01101c106069f882e28113060404441fb891207ea0fcc181275104de190813683eb141c1fb41d38ab60dc20e5c01f03a634ac0e541e9873e007a0efc2ff0cd21fec3c141d9830e0b5c514418583b2432a0b3c2c702b64b2c06a41598b9226ca0a3c3cf02aa11149a4406b80d60164005806f01a901ae0ac81df02b201ac02c815903d24b540a34159a78200bc0f382bb06520c049f3808f00b204e400391cb210a053c07a809b05d206140b3815883930d442f7830d0bde17b42f98f4a838b0b9451f41bf8b0206260e283868197098c0c440c7818e032c08a417182e2007a093c12707a6007a0ddd1fb038a42d20d6c3e5236d060627b805882af055c268417b97f605ec6da81bd1bc5)) (q (ReplayFast.packedGroup 6 0x19742a240e7844e106c07342ab802e02dc693424d80fa09140008517049e093427c82e51cb21f340379050853b01f42898001051e061c12780531e690a660c3828f83f24e9482a86b8804f009c6c3428d9dbe3bbc3288ef084e315740dc80250ab615642ce82710df643941364271804a06e42ad859d00d209c4135406980d234e2138c1e1051235cc7eb804923d615d40be809b238209bc1388e7a8513078402a87990db2450c137809b26d6120c690824b1cf109c6241936a83e707cc78740df81be3eca136c00101f2025c8f7826b9ebe3db41258d56823f3dcc7718ea9023e389a123c2471b51099e12580a51c5909866d4801f1f99097e69d80a51c2d095e775824b1a7508a671c8e29003e345a113c229044d091e7e6824b1fed08ee6b08da71b5235c4698820900661e5a117c22f050a007c7d2422f9afe08fc6b84229845235b411f8d7a84530a1400f8fa0844f3ee47f1824b1b25088e77e8eff047e3c0a10fd16d210a45cc14f86b8843b106c09e41ed8bd616840f685750bb5086e02a837e804b014c01241e183c23e9c6b282851f3107860f0801f04963f420f0cd73047e36020d6c1e11f5501a6772824b1dd1009e0d68fac804b06640dc855d0ab615642ce8017004a3c3c79a80271e5a07cc75b8e7100260444725401388ae004a012c55d0332156c2ce80690836009410d80e1057e155c2ac86c103220b54891421b8b3a156c2ae819900d2106c012851301c1009601280c181823c7a034d16d00d1064643a844680d301a413580c280d306642ad859d00d2144c10d80e080d315740cc80170322156c2ab85590b3a150c03480251e823b5479e8d451e2200ac1258f1f1c36005420c8f3e84373adc09e41f59b12007c80041f39a86092c78e41e38a22171a0f0cfd5049636120e3c6af227906e60dc859d038e075e1618206838f156c0dc807d0aae10b427841bf862e28820dcc59d056506c60d8823d04ca35aa0d8cf9f056235e20d7c213007d06b612582b11fad067627a81e1081e152c0648005070e080a0c1c1870b6e2b4a0c0c181047a09946b841819afe0ac47d24097812e3f646c4824b1f5d03f625580fc82f7401c1588d9882d70a8c1678d8482d30c744c9416382c605a4133828b1b2105a66bc82251fc105966be82cf1f45058e6cc9023050a3fa20acc12706de05520abcda51fe6092c7e4414b87e61a8c59985b5142505260a38d911ad60b2c6cc4147828e3edc1128fbe828f0b3c00f9022826f04dc6bc8d91047e35aa09bc1371f6e0a147cf4137803e092c7f0412d85620a4c7db412b9fda3f0c1258d9c821714c42928569030903e6000940b0066359204bc0971f4209946b640978562025a025c04b085d03ce12381ad01f102ee09680bb0b6e09b2075cffd1faa4fd473f40e981d23ef480282b11b2d03a60748fb3052635c2074c1e9003e363204ac2ad060208ec95490af031e0d7a034c0271e223cb41588d4480a3092c6b0401980a20c54029806905ea00645ff9073239611740d884b6803303a41898051062a014c00c4069812a01a405d4095812a03a683984b6812b014418a809500fa089c264805905ea04ac39c872309de03a407585d30f0903ae0778051053903a604a807d00a213242778315044e016417a812b0e721c8c17781b705ce08d40d380eb241e118c93d80e9186103ae028831505ea04ac39c872308c6014418a927b186603a607d845c812b025403e4019803203a204ac051062a0a9c2da8051062a089c18c82ed05e501460288095046602ea04ac0f3210a024c86990730fb601440618345253e132433980eb06860d0403e84b705ce0c7c0db81a705fa16d4037809508ba18e40a7826105d208dc08587130e4a0d6414085d1054a4d8417a845b27a2417a085c66920b251ec36240f380a201f410b90d305ce0c4c07980bb034e01bc22e916d0a0e024c83340f384660142075c05101860d049de405180fa014407582f506a6132430c9073096e0a9422f82bf051202ea075d1e900a341cc25b8051054a4f0417a405186520c4c83984b720aa0bd411c806f00a21172074c06f08b9038678d8f2b0496354206fcd8d04963f7206ec05b037d036603a81a7043a0df2060cd4504963c42059c285047e34fa057cd6f047a35f204dcfb11fb6092c6c540979af608f46c44067845208ac1d94063a33a01aa029c067012e085c869813500de056c03191cb01ea0cdc0d790730fb6421404d816304e2067404480530b9e03aa044c33727a2110c20e822f0b3d01fe05b80b31a09018e869809700ce02bc03f90d3012e04d404480e1057a0584031846500ce41cc0c080af042e03cc08e80dd04462e1406c8b83055613dc07480c116dd036633c80d881bb434c03380af012e03cc04482bd026a0584031907303022a3406e80b301bd03768698067015e025c079811d026a038415e816108ca085c15584f701d22a0c060c16909da07d40b2925c8113019c839809721a602bc03f80f3016602241118a5f0e96075a044ca89162e061c5c2921b0a0e1f7c393813680ff08ac0a2815880c711948698097026a019c10b8063018213dc188868f0a32146c86593050abe18ac98b9109082e0f6c09e8357021e5192031c21721a6025c09a82bd267a434c04b82bd026a0584033907308ca085c05b864502da01fc29885370336) (ReplayFast.packedGroup 6 0x3a406f8ef31d6e47ac74090211fe243cc19c800f000a016c097808b097900862ae81b900c2013c289850f00421a542ce8043004a156c2ab855900ce00c41bb809504da025c377906d0f4e0a24034818f03e602dc01386a10ca2026a05bc5a10ae6176204ac03106ee16742ad81b9004a0184027851304d500c62ce81b9004a01840278513004200c43098f6c806316742ac85570ab606e4012804300c2013c289850f0aba000401086b3038e025406e8f991fb200cc8f786f50dba00c408691ca80633f641348e530a3e05140184095a10a0082033c0671faa037471780a51b09019e1bb81ac809f00840308067009d022619d81d880cf01bc83980892109013e01080610ab2155c01281b90aba156c2ce854309e21acc0e38067012a3e9c8008f75016e081c12a804f06120abc5b782a7167102de00081b7266e1bdc3a386f30f4a3dd4800824f00663ff405b836b0ca2185c80185bb0d4216847ff40b78b66013c5b88af7054e0c241578b3a812b0a4403782c680ff2dbc0a289d480cf13c4359812f0002023c03381bf015601fc12e8de880ff0704a2d80e480cf074406d825d01e50186010859d0372156c03f80610c260782030c0250aba155c2ac859d088e01843b48095003501862ce844700fe00842ae85570ab2018427d83ff00360cac0339055018a014c7a68f410f9e0ae41aa406780421674223806109f6006c195807f0ab61564293852504620d0c0ed806f210a089c20e806d018a116c35640618b3a111c1eb807f00fa0084012855d0ab6155c2ac8411016e1b040308067022e41cc9dd8bff0ab64dac82890f9046a088a05bc32b07ae104405b8035008605d205bc6b104d20314309822680ff16740b340218b3a00840b3824c8043155c0dc802101ce14942ce807f067200947bc855b1f56157400085592026093c01991ef0dea1cb40758f31016e3612075c18f1b0a3bb4125801f1fe203aa07ec41b22d9039e28985590aae008401280e680ff008401281b90aba156c2ab85590d7e1ae40fc811704b201fc28980e783660c6c07e863c80ff00047bc901309e2093c04780cb1bd5008601281b90aba156c2ab85590b3a150c010807f01ce00040b384f102961ae40fc811704b2023c0af816f031e08d40f38191049e032c0c18d031b7e0a9c0bb41919ebe08a46e741838306280a0b7c00103ee06fc079815f049e280c065822b1b89057e7d782291bdd052e0a585570b3a156403f80e706861a0c2ab807f0b3a059c2ad855901ce13c40a58303060a023a0a5c5570ab616742ac807f01ce06e40b384f10a1e008402180250aba0a7c35c8211020e057c0fa8191243a00d413885570aba009403f859d02ce156414f86b9042207d42ad80e709e2041c01085270a4a0d1c8c287e70c7a052c31b816e842308cc91841f58aae15642ce81b900fe059c14f855b01ce13c401080250aba041c0af808f0321057e2ab85590b3a06e403f8167053e156c07384f1020e1ae42ae8001004200942938525038207d4147834702be0c9c3f382110bae13044ff4211a032093c7bd41f5805e08c42eb869d015a361a0c8c6b9000237bc6e7824f02be4e9482a853d005e1a7416e416780de12c2073c5130d6e1afc183819080ff155c2ac8167049a039c0fa81f9022e0a7c12c86b508820a34065808f0ab615642ce8211031e01fc6fc8ddd003e342203fc4410196023c32e807f026a371a108c0250aba2ecc0cd407f8882023c16c82d50422197403f81ca851b2ecc2ac855d0ab6167414690d302690a3600b824f1e82353400f8f1683eb1ae412680e70a2207d2138c34102e9039e2ac85570ab615740128167049a09c435c84f101ce16640af40e78aba06e4000855b0ab2167412780e684e320bc126425d8cba37ba126c1b90ab6155c2ac859d0d6e1afc08b8307032221d422f808f00f237a4681801f1bb1059e01281b90ab6155c2ac859d02ce1adc35f8307032202aa0b3c0250372156c2ce80ab0a22059c35c81f5804a16742948043023201bc8b680f5082e4f2a0b3c441004a15742ad85570ab2167408b833504b2023c0b381f50452374400f8d0084530f9c0e081be83eb3a9c00f8d2482cf354c7b38f61050a3d74148864f0232059c2458f6882bf1ae402f809584662fca010c09500fa167402180250372156c2ab85590042144c287826b01ba087a010c59d004a06e42ad80ab0042354c05680a51b9a05fc711402180fa110410383e702be356411f8d55083610646888d5d0152168469e818f004234d20afc0a5003e38940bf8dd081573d7c7ba801f1aad025601281b90aba156c2ac859d0a4a02ac04a40e783ea3eba055c07d0156010c126851102be039c20d817f044e093c0568db5050a36e20afc15f049e089c20a84dd0232121c9e3415f9a5e197469640e781ce093c0528e0f003e384a073c0a5045102ae02185130a1e000412780971b1203740528e30812b039c0c7807d0b3a010c01281b90aba156c2ab85590a86061c0fc93a50d724f0c11880950d3a18f412e85130a1e000407c827102be037475b86ef01560a34836801d23d6348212ec18704d201f43cd818b040e01f473680db0532013c12e42999bbe195c6ed40e7804a15742ab8559053216742ac85570ab615740dc8025053a0934073824f002e0aac15680b71a5a08fc69442ad8836))) (q (q (ReplayFast.packedGroup 6 0x14615d82b307ba05cc82f859d2239013e001805500fa104c22f8421009e006406c8286809f000c33c80550826117c1028421060a03343e9870b009e42cc15a404f88be108417e92d50a7600cc20f400380aa000c00c804f01e2104a027c05500b2013c21e400380aa030c03e811d00c2016421e80510602014c22f806b06524d4c9e083e900660b1c01782fb03ce019c271827f210a053c04982e9046e18e40014023a0be0f72001d3c1005e079c13787db063e117c02c83e926a60ca415d847100061c4c8bd85d10d5a0f748ab8172800713b40d3831f05f609bc08e86e50e0e008c36281292542455c265866d0cde034c06b85b118de0194001406780aa016421e845f278200bc0619353058e0fa4180807d0a0e0862030c0550186104c203845f0d6241cc9a9842107e212d416382fb00ea486c3ee87df0dca431404184ed059204a407780d1057e044a02ac18d028a0062028d073093d013e8ce845f00d500ee0cd81a10076495a018c06f024a04bc02989ad006201cc03a8101009e288c0d4827b0b5a2dc45b782b3035d00c60378b6b21a60154018805116e50156092812f135a014c0d48889095e110c5af84f716e20bfc5b7843726ae241c2c98363024d014654190731622014c5b782b304260b6a027c12500e6103c080403196de04948398b110c26472c19b930102b60acc018803504260a4431c900d201e3fec0fd936b0a1e1004026d13b016100c619b81250282472c20e84170d561ab40fd81e2805740c47fb823f1f990096149825303d2358a009c00f215d002e6bf800b1fba060401882211fde1e442be8202801735fc00580131f4a3d3c0568de680271434167802b00263fbc7b9800f215e167c7fc85310b063bac8f586fb21ca014c0568f2b1bce06549998eb3030a47bc7458ff68027044472a810f1cfa0b3c7f781971d66009415e80130b3e4c147fb40319afe08840188180806b003c30d403380e601d48618018806334ac7f7402d9ee601447b540298d6a04ba013c1b500da41e2010c00f235900760d881ac802b0acc0eb400f8aae15740128021002a10342ab8029004e007400780210ab215740128015018611042938525069e513c01782310bca030c04e808f005a0714701402d811e00b40c380cb0bae37f2016cf8d049e3b12014c027003a003c01085590aba009400a80c30882155c346855b0b3a149c292834f046600bc11881070bca513c8b6841b04aa175c01a8fca804f00842ac855b0b3a091c00a80fd001d00760108015001e073c7084015802a167400780210aba156c2ab8559003a3f248228ec5006647bc377906d004e38fc20d8156804f009c7a880a71b49009e0c781571dee10641049042803b00540078021004a15742ad85570ab21674013801d01c202a42ce8021001e009c2ac85570ab615740128015003a00a4018802d009a06f4123824f01110136759824b1a6100b62ce8021001e009c2ac85570ab615740128015003a00b4018c55b01c100b6014800f004200542ce85590aae156c2ae8025004e00742f5802d083a00d2016c0210b3a38b41258d1a80530084007855b0aba009c78d8ead037a00a42f58fcb005a1074715402d81523c6a014c0150042156c2ac8fcd0aba3ab41278f1b004a155c044401d8836106400e9075005235c478d80a71c5500a620a8419008600a401685eb1b4e029c720402d9aa2007c7a2947d018500a620a807d28fa183432e8260803b083c0f78029003a3a3476e8efb1df2093c0de85eb13fa0b5c0c3401d805a00c42ba8209003a05e43d582751c8900c67aa904b1c8219440f5904d04e61eac742402d8df61bf487287a9005a2f840f68ec6805b005ca368f5880533b9c78d8e2b1f9607b43d68208804f00540078021004a15742ad85590b3a063c0138d711f9a3b9c756802923de1bbc836911323d63f3c0168fa5083610643d5801d1f9500b629285290db2473c10d40278ab215742ad8529004e095c1238031082e01346988d7f006647bc02a802c809b030c11784410086092c7f380ad0a1a01bc6f384dd025e519c22740359fea092c6d3403184ce346c6988d7f009a00cc8f7802d8dde41b488991430db2086c6d5826f08ca4daa013c5590aba156c292841b083200b4015801f004e40b43e4813c804f106c2ac855d0a4a029471d8e150f92009a016cd1b047634ea013c027003a097a013c6fb21ca47bc0528e42803b15d410491c11c1500562ce8043001e0084012855d0ab6155c2ac85431f2a3aa47b58f8d00660074785818f1ac23b8c1258f730836106471380151f2100767548be10dde1e9c00e8d610496007c7b98f850832105483a8f9128fa17ac03e401d9dc607b47c88419083a047a007c5570ab6007427880210ab244f400782170aba06e400080250e1a405c7d9901f0a3613e4333851f02da08a41f7401d8042030a007c1b90042155c80b80c30aae156c27885590aba06e400080250b3a150c0078f7d1ebe09ac7808033031e02ac76f8eb71cea004c72780270dde41b400e8f7f21e611fc02d84030635009e648802d2222373c0db8035011e50c48b2808d09f241441ed8426801f155c2ad84f1004215642ae81b90002150c79c818f01f2003c01691ef222237bc0db853f011d003e2ae81b90ab6155c2788021004a15642ce86ef0dea41b439694551b1a) (ReplayFast.packedGroup 6 0x19603280e51eda08847b740e5851609947bb40a79d5e0dbc053847d00ce14d202cc059201a36741328fec81c70fd499840a98c8a0182050c09b00ee02ba04ec0a101ca02741328d9e8143403c7ee828b1b19027613180e480cb355c6aa82631ab5014604e8078803b0194050805101f20072050c06500a202846bc8d8504c63662050c0a1044209947f440a1a00e0a2c7ea406580a20194050816300ee40ec1458ff281430284028813700ee055a050c05100ca02b49028de3050a37dc042820c80cb014403281370142058c902819910910286028806502c604dc04281d3023501c603884dd08fa14a489d406580ee3692028c05101860d8c0a4806500b60872032c0c300a205ac0bd40518142040c07180a9010a01440738039020e43bc0324107810a039c1eb80671f160402054c0a10152038e6728caf0ab60572054c0a10222105408980e306de02a46959023020e064c81b41138142030c7df41118222040c7d5812d0132040c7d580a11f7e41440028011025a3adc0a841118206028407d8d2b00cb01948034103814235ac6cc80f98ab644ec2ad921100a102860508d6b01f2364410a8d850206368404280e2820f02143d58e690229040e07c86591b2103e607d80f908f62fc406d40f997e203ce080836e814303cc112822101f23ff47a78df70836028471b40f9844203ec07c8ccb020611ec06d410381f603e4665810180a2036c01c86df0a521494196844e81f702641b740f980ee02aa079c593028e08847d580771f91016e0388eaf082a11f402d40eb82ca09241458d6e80b301646be82211fb502be7e78ff9049636aa04dc09b015e0ac41328fa281cb3fbc1108d7e8187160400d40698b06006a016c02d1fde3e941678d7e8017002c016c02d04920a2c6b8405b81ca1374019807c805b367c1258fc4805300d486a86b8800300040148077005a0234314801b27ea02c42b082950b8900b6000802900ee0264998801500b602c42ab90af0036026c016862880b74cc404c93f51d6e1eac3148061005b0294015c07b01e50006998802b005201dc0009321016100060148077000207540ee8682800306dc0148077002a00ac14a80b10aae42bc010801b0b06171404d84250ad63474034868509ae025c24a8001058e1bbc836863902f9000607c9485000100ae0148077005618a42c58581070a0294046813f065e4cc4097804700c100ae0148073008604f402d8188805300b400d8029005500b699880232662049c20d93eb2662049c016806f070d00b620a841b00ea010c1c2813d09ba03d485a402b8c5201ac03c40298036160498e801b00ee007c0298018804b078401281e101d6359c11e8d74803f030c00f802b005a0254014806f01e741cc023402d8afa00ac061857f26c21ae2015c1990a4a15f4060807d00d644ec00f8e8b005a194401540c38332046407d823301e615fc059801f0afa0304061862901aa04dc022c635020d007e00f81010afe03cc0228d7c81e703cc0e9810281e715f4060401f820203cc2bf801f050a3e8c90280ad1bc904062bf81011b29040e0cc811a82033f941258fbb0afa1494060913a81e715f407980c1002903ce2bf90031fb60a146c540eb83c209941588f9a81d30aa43af404980922162001c3ed0005002e005800281cf13c400140298052000a072c1e30005038610f800281bf0be400140dda2c2000a06dd1f70005036626d800281af082c00140d3834a000a066c1c30005032e4448002819311dc00140c58352000a061c335000503061018002816f11b400140b387fa000a055c539000502a6a3e8002814f4d3c00140a5a5c2000a051d07f000502768ae8002813312ac00140958d5e000a046c6b50005022e35980028113110c00140858882000a041c51d000501f628c800280f3145c00140778a26000a03ac511000501ce287800280e31434001406d89f2000a035c4f70005019e27a800280cb0a4c81140638f36000a030c06100c6362c1518d9c80c70b3c158900c80c33f0c6b782211f610166131828b1b15015600183d7088213d40ce8103277651840648db680a3103c001404f895e000a019c003095e010a017c51b0005008e1e780768037003c2cf4019818200640598f0c80330304059801f1a81001e18f81fc8007006c078907300360afc06180070d620c1c22f8019011e01e4001824500fa0ca49a98141214219140d5802f1bae342c09980b90bae37c420e8e04800f006c22f8019011e01e402980c30272000c12280070b96139c1958dc9068608c40518d07017241cc1ee814f1bd60024174841d0e6d0066011804f20e6006400d845f0006030c1f5848f00664d4c3a582c6809f006400d8003018608e4152832926a604fc16380ef05ee512423540238032006c22f8003048a030c03e86b120e64d4c86982c700e2008c03e849f01b20faa011c11d04721d7418f847103be0d5200dc4ef20e601542518003025e0064092875d17fe1142001c0030cf2006c027800308be018c00c80230fa60142011c04f08be018c00c800300461f2c028c7c70c221662011c6c90e2e013c22f806300320214001807d01b241cc1f5831f01864d4c163832903ce047418582bb00a60c0433c866920ae1c8c90d82770ce642148e587db029e0ba404980ef046e18e404c872f03e201442fe85930045)) (q (ReplayFast.packedGroup 6 0x50ac00080a326d617148ba80190d42472c077815b028a02fc0068017893a40ac81385e720490036839814300a62674006898a8023014c00580050002004430981ca802341cc002800b0002006400d87db2856028c9b585c522ea1a8419b8089020a03740e483b9003a10dc005814300a61a0c0478037036e005c05c80111a7d007600280531e5a3cd46a18ed300923c3a00dc09f0001006600280250001001e0028001210a0cdc00394730105001e83980090002472c0778695003200840c3801d000e05142168b1700360a9409d4021a0e6001400080a3004201d40078023a2ae0cdc0b98104804300040658032803300240ad8291093a00640654007800a41cc0048053210a024c8e580ef014600740a28b17000e2e0a00ec009028641cc02989b3001a0532000c00500a6002400580d3003a01d4000800500120224069401d801241cc322815b0056001400480d3006240ca009cdf5015a363a008c02f266d003e0048011018a034c84291cb00ae4d8421180f502aa003c1ba801d007a1a0c0cc8022802300240028011002600849b080d28023002400280d3066e0014980801100ce056200fc11b040235640568dd080372e140528b82803301b403f4001800a01e403e80330d72000420b841522e600b400a801f00310006002804309ba0004063844e8003001403e800100f214a429891092276006c070841b002900ce0028079008642148e58417083a03d4090403181120a42017d0bf27a500b6035825a805300140bf4027801200c2011c0050235004600280788007000c5af812f20e62c3c0118b6917fe004431c89ab16ce0bfc002808104f20344150811a804b0244a378082804704bc4d58b6705fe008c3ee9059245a00c2011d0730d2a16a40378010800741cc587820700a60014035800300f22da421690d31502175c9f487e10d9217f40658212803b00e413e4015800a008a008c15b01b20352007c3cb0049002e03180058022001402780990012002c0078077012a00ac839864500b2029c030400f802201ac017808500160014086801125be01ac02780090086026414d907305d6016c023864501c9002e002810d002201ac087804f0036003c0618531002a061400e931d0156042c188868f260a05848bc800a803b0054008806b005d005602780c300ee00540718d2a802b013c00880150186004c00480990056026a00ac09500290046027800900221ae400e802100264d8200ec0050022013c08780090d7200740138e61033e068c84281ff0fb5009e002804f002201dc08780270026030c121809b02e2194404b40278012013c00880770d72184c058401d8012004435c8077000a013c1988035003a02c475793f50f5614940a9401d80120014087804f0132004435c8331006a01dc0868e61014e03fc0cf81a300ca0a5c11a8059058219442e780e6802341cc027801d00220014087802700160834730819e80170024097804f0132002c0098015008e02ba013c005009e009c034800a804f017489d85250179007604280d70022013c212802101390046002810f009e026475b93f50f56016c0558e8b0c5201c42b84005a396013c00280210186030469580130142002404c802a800b002404c8005009e41cc8e5813d269a04fc015864508360b5416f80e500ee013c0048e61263a3d3c0f28235026a3d6a002c005009e02640049073239600ac3228058800b013c04c8009000a03ec8398613005602a2002c04f0012010c04c800501b6004403081090055004624280112571005600980210d4d002615f90d30012013c0379073292e45b407b80f5004e00540398043005a06ec00e820d1cc244ec162819e803b0024a4b804f002a434c19480f701ea01bc839802700ee01cc021802d0002007424680d901aa02c404d8029008900b61eb84dd08fa08b48de80c0802b01bc004804f21a641cc013832901b203c486a805500120ca415f90d5069e525c08680f1011e00540ca820d00820f7200ac329057e435406c8009009e525c2e5801d01e202ec963805f011e00542e7810d22da00ec02d8033005900ee72d834d024609446f74027865245b404580b3006a184c9b580df01560132004c2bf004e002401180fd024d009e08d803d07b900268398063001200ec00f806f00f6085c01385930466023c025808d0b96022401f404b8106022400fc01f003500ee004806f057e018c0758089016d009e01380890025009e03780cd00260c6c42e83cb023600f4028400980de160406183bd01060324066800910ba1914320811b02320c9414b8537284e00ec1a1823104820d9c013403ba3ae00ea004c0c3077a002403782bf00c6012c2e58233016d012e06183bd00de0afc031811b010600242c980f3042e41cc0c58233007f0b1c05980b500960d6c0228131007e02e404340f381860ef415f806f016d03ae02981ca817f05a430c81cc800f13cc84c82a5047218643e587d10fa649b495a87230d8e1b6c09182830502198c00380be816f013c03d8329016e0d1c181808f0d0502d605a91391a15039e18780e70516098c6c440e79af608847ec40b5816a02b46c540e581d604aa071c021018100260468082800b019c080836924fe038c00480050459029e18680a680e3010c07280f300e1039615882a31b3d01c66b882211f8900ce019841700e1) (ReplayFast.packedGroup 3 0x1bc0028001066e42140018631000d000e83980050002028c0018023000a00048428337000d000e0028001210a0cdc00180078d5a10740074003801241cc0058005000e000419b815b26d6000c14882130c2600d400a93b50025000e0049073000a002c0a18007002250ac00080a326d617148e580f501de056c00b85930332046c06880ed000600f40448019093a05140064019800a41cc00590850052472c00f81d101d1000e002800b0012056c00180010146009c28f849d09d2033c8454017801641cc004800528560004051936b0b8a45d400380190d42056c00d80270a3e005a00dc009001641cc0a18005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29635 : (runProg 6 (evenMask 217) (s29635,get4 s29635 0) p29635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 58] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h64 h68 h76 h79 h80 h84 h103 h106 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29635 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4148,Z7800,(R u1 Z5 1)⟩,⟨Z1181,Z5430,Z1181,Z1181⟩,⟨Z1966,Z6068,Z1966,Z1966⟩,⟨Z2893,Z7029,Z2893,Z2893⟩⟩,⟨⟨Z290,Z4452,Z290,Z290⟩,⟨Z1383,Z5533,Z1383,Z1383⟩,⟨Z2224,Z6480,Z2224,Z2224⟩,⟨(R Z3182 u64 64),(R Z7376 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u79 Z551 79),Z4604,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1527 93),(R Z5643 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2381 u106 106),(R Z6720 u68 68),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3505,Z7635,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z970 84),Z5113,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1796 103),Z5746,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),(R Z6856 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3735,(R Z7711 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4175 u120 120),(R Z7817 u64 64),(R u65 Z34 65)⟩,⟨Z1210,Z5455,Z1210,Z1210⟩,⟨(R u103 Z2019 103),Z6180,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2979,(R Z7117 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z354 8),Z4496,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,Z5557,Z1413,Z1413⟩,⟨(R u60 Z2250 60),Z6533,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3242,Z7510,Z3242,Z3242⟩⟩,⟨⟨Z671,(R Z4667 u106 106),Z671,Z671⟩,⟨(R u29 Z1566 29),Z5666,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R Z6771 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3570,Z7654,Z3570,Z3570⟩⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),Z5133,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1830,(R Z5797 u106 106),Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z6875 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3799,Z7738,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4351,Z7844,(R Z87 u68 68)⟩,⟨(R u93 Z1293 93),(R Z5488 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2058 103),Z6284,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3046 u124 124),(R Z7169 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4534,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z5587,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z6592,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7545 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4704,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1641,Z5696,Z1641,Z1641⟩,⟨(R u113 Z2521 113),(R Z6820 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3619,Z7670,Z3619,Z3619⟩⟩,⟨⟨Z1114,Z5155,Z1114,Z1114⟩,⟨Z1855,(R (R Z5843 u106 106) u120 120),Z1855,Z1855⟩,⟨Z2779,Z6971,Z2779,Z2779⟩,⟨Z3860,Z7756,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4414,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1353,(R Z5514 u106 106),Z1353,Z1353⟩,⟨Z2161,Z6408,Z2161,Z2161⟩,⟨(R (R u60 Z3073 60) u64 64),Z7285,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4568,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1492 93),(R Z5610 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R Z6651 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,Z7585,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z920 84),Z5093,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5719,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6838 u64 64) u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3675,Z7690,Z3675,Z3675⟩⟩,⟨⟨Z1143,Z5182,Z1143,Z1143⟩,⟨Z1936,(R Z5980 u68 68),Z1936,Z1936⟩,⟨(R u103 Z2830 103),Z7001,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3884,Z7777,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4155,Z7804,(R u65 Z21 65)⟩,⟨Z1193,Z5437,Z1193,Z1193⟩,⟨Z1971,Z6088,Z1971,Z1971⟩,⟨(R u113 Z2928 113),(R Z7035 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4464,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1390,(R Z5538 u120 120),Z1390,Z1390⟩,⟨Z2231,(R Z6491 u64 64),Z2231,Z2231⟩,⟨Z3198,Z7489,Z3198,Z3198⟩⟩,⟨⟨Z558,Z4614,Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z5649 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R Z6728 u68 68),Z2435,Z2435⟩,⟨Z3530,Z7641,Z3530,Z3530⟩⟩,⟨⟨(R u84 Z1017 84),Z5118,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,(R Z5769 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z6860 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3758,Z7724,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4184,(R Z7826 u64 64),(R u1 Z38 1)⟩,⟨(R u8 Z1217 8),(R Z5460 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6224,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7134,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4512,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u60 Z1426 60),(R Z5570 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2273,Z6541,Z2273,Z2273⟩,⟨(R Z3260 u111 111),(R Z7521 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z696,Z4676,Z696,Z696⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5671,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2508 113),(R Z6797 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,Z7658,Z3578,Z3578⟩⟩,⟨⟨(R u29 Z1056 29),Z5138,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z6882 u64 64) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3821,Z7742,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4356 u120 120),Z7849,(R u1 Z91 1)⟩,⟨Z1310,Z5494,Z1310,Z1310⟩,⟨(R u45 Z2084 45),Z6352,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3050 u124 124),Z7207,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4539 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5593,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),Z6608,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3335,(R Z7565 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4714 u120 120),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1654,Z5701,Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R Z6824 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,Z7674,Z3641,Z3641⟩⟩,⟨⟨Z1119,Z5160,Z1119,Z1119⟩,⟨Z1865,(R Z5852 u106 106),Z1865,Z1865⟩,⟨(R Z2783 u120 120),Z6977,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3868,(R Z7762 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4427,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,Z5519,Z1357,Z1357⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7312,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4576 u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5619,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,Z7597,Z3455,Z3455⟩⟩,⟨⟨(R u84 Z924 84),(R Z5098 u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1736,Z5724,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z6842 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3708,Z7695,Z3708,Z3708⟩⟩,⟨⟨Z1149,(R Z5188 u120 120),Z1149,Z1149⟩,⟨Z1945,(R Z5996 u68 68),Z1945,Z1945⟩,⟨Z2843,Z7009,Z2843,Z2843⟩,⟨Z4131,Z7782,Z4131,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u106 106),Z7808,(R u65 Z25 65)⟩,⟨Z1198,Z5443,Z1198,Z1198⟩,⟨Z1975,Z6116,Z1975,Z1975⟩,⟨Z2946,Z7087,Z2946,Z2946⟩⟩,⟨⟨(R Z299 u72 72),Z4472,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1401,Z5546,Z1401,Z1401⟩,⟨(R Z2238 u111 111),Z6504,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3208,Z7502,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z607 76),(R Z4651 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1535 93),(R Z5656 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2475,(R Z6737 u68 68),Z2475,Z2475⟩,⟨Z3536,Z7645,Z3536,Z3536⟩⟩,⟨⟨(R u84 Z1024 84),(R Z5123 u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,(R Z5775 u120 120),Z1822,Z1822⟩,⟨Z2626,(R Z6864 u68 68),Z2626,Z2626⟩,⟨Z3762,(R Z7729 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4315,(R Z7831 u64 64),(R u1 Z44 1)⟩,⟨(R u84 Z1232 84),Z5468,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u8 Z2043 8),Z6245,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2999,Z7149,Z2999,Z2999⟩⟩,⟨⟨(R u8 Z366 8),Z4519,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u76 Z1442 76),Z5575,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6560,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3294,Z7534,Z3294,Z3294⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4687,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),(R Z5676 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,Z7662,Z3591,Z3591⟩⟩,⟨⟨(R u93 Z1077 93),Z5143,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R Z5807 u120 120),Z1838,Z1838⟩,⟨Z2747,Z6915,Z2747,Z2747⟩,⟨Z3827,Z7746,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4374,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1323,(R Z5499 u120 120),Z1323,Z1323⟩,⟨Z2150,Z6372,Z2150,Z2150⟩,⟨(R u60 Z3056 60),Z7255,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z459,Z4550,Z459,Z459⟩,⟨(R u29 Z1478 29),Z5598,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),Z6621,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z7569,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4719 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1658 u80 80),Z5708,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z6828 u64 64) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,(R Z7681 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z1131,(R Z5172 u106 106),Z1131,Z1131⟩,⟨(R Z1869 u68 68),(R Z5858 u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2787,Z6985,Z2787,Z2787⟩,⟨Z3876,Z7769,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4434,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1362,Z5523,Z1362,Z1362⟩,⟨Z2211,Z6444,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7335,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4586,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 Z1503 29),(R Z5632 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),(R Z6688 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3489,Z7610,Z3489,Z3489⟩⟩,⟨⟨Z936,Z5103,Z936,Z936⟩,⟨Z1761,(R Z5736 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2579 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3716,Z7702,Z3716,Z3716⟩⟩,⟨⟨Z1161,Z5419,Z1161,Z1161⟩,⟨Z1949,(R Z6012 u68 68),Z1949,Z1949⟩,⟨Z2850,Z7014,Z2850,Z2850⟩,⟨Z4136,Z7789,Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,Z7812,(R u65 Z29 65)⟩,⟨Z1203,Z5449,Z1203,Z1203⟩,⟨(R u103 Z2009 103),Z6140,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z2959 60),Z7108,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4487 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1407,(R Z5552 u106 106),Z1407,Z1407⟩,⟨Z2243,Z6520,Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7506,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R Z4656 u106 106),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u29 Z1554 29),Z5661,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6746 u68 68),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3542,Z7650,Z3542,Z3542⟩⟩,⟨⟨(R u84 Z1033 84),Z5128,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1826,(R Z5784 u120 120),Z1826,Z1826⟩,⟨(R Z2651 u20 20),(R Z6869 u68 68),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3773,Z7733,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4331,Z7835,(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z5474 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2048 8),Z6260,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z3009 60),Z7155,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4528 u106 106),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u84 Z1450 84),Z5580,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2300 45),Z6576,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7541,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4695 u120 120),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1606,(R (R Z5689 u106 106) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z6810 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R Z7666 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1096,(R Z5150 u106 106),Z1096,Z1096⟩,⟨Z1847,(R Z5813 u120 120),Z1847,Z1847⟩,⟨Z2754,Z6952,Z2754,Z2754⟩,⟨Z3831,Z7751,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4402,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,(R Z5505 u120 120),Z1343,Z1343⟩,⟨Z2157,Z6392,Z2157,Z2157⟩,⟨(R u60 Z3066 60),Z7269,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z478,Z4556,Z478,Z478⟩,⟨(R u93 Z1486 93),Z5603,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6632,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3363,Z7575,Z3363,Z3363⟩⟩,⟨⟨(R Z904 u20 20),Z5089,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5713 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6832 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3656,(R Z7686 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z1136,(R Z5177 u106 106),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5865 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2808 u39 39),Z6993,(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3880,Z7773,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),(R Z4444 u106 106),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1375,(R Z5528 u120 120),Z1375,Z1375⟩,⟨Z2215,Z6460,Z2215,Z2215⟩,⟨Z3158,Z7354,Z3158,Z3158⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4595 u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1507 29),(R Z5637 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6704,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R Z7629 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z958 u20 20),(R Z5108 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1787 u39 39),Z5741,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R Z6851 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3724,Z7707,Z3724,Z3724⟩⟩,⟨⟨Z1171,Z5425,Z1171,Z1171⟩,⟨Z1962,(R (R Z6028 u64 64) u68 68),Z1962,Z1962⟩,⟨Z2859,Z7019,Z2859,Z2859⟩,⟨Z4143,(R Z7796 u64 64),Z4143,Z4143⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4151,Z7801,(R u1 Z18 1)⟩,⟨Z1183,Z5432,Z1183,Z1183⟩,⟨Z1967,Z6076,Z1967,Z1967⟩,⟨(R u49 Z2895 49),(R Z7030 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z291,(R Z4454 u120 120),Z291,Z291⟩,⟨Z1384,(R Z5535 u106 106),Z1384,Z1384⟩,⟨Z2225,Z6484,Z2225,Z2225⟩,⟨Z3183,Z7380,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z555 79),(R Z4606 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1528 93),Z5645,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R Z6723 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,Z7636,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z972 84),Z5114,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1800,(R Z5748 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R Z6857 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3737,Z7713,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4176 u120 120),Z7818,Z35⟩,⟨(R u8 Z1211 8),(R Z5457 u106 106),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u103 Z2022 103),Z6184,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2990,Z7118,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4498 u120 120),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1414,(R Z5566 u106 106),Z1414,Z1414⟩,⟨(R u60 Z2254 60),Z6536,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3244,(R Z7511 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u16 Z682 16),(R Z4668 u106 106),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),Z5667,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z6794 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,Z7655,Z3572,Z3572⟩⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),(R Z5134 u120 120),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1831,(R (R Z5798 u106 106) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6876 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3800,Z7739,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,Z4352,(R Z7845 u64 64),Z88⟩,⟨Z1304,(R Z5489 u106 106),Z1304,Z1304⟩,⟨(R u103 Z2061 103),Z6288,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3047 u124 124),(R Z7171 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4535,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),Z5588,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),Z6596,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3318,Z7559,Z3318,Z3318⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4706,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1647,Z5697,Z1647,Z1647⟩,⟨Z2522,(R Z6821 u68 68),Z2522,Z2522⟩,⟨Z3620,Z7671,Z3620,Z3620⟩⟩,⟨⟨Z1116,Z5156,Z1116,Z1116⟩,⟨Z1856,(R Z5845 u106 106),Z1856,Z1856⟩,⟨Z2780,Z6973,Z2780,Z2780⟩,⟨Z3861,Z7757,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4415,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1354,Z5515,Z1354,Z1354⟩,⟨Z2162,Z6412,Z2162,Z2162⟩,⟨(R (R u60 Z3074 60) u64 64),Z7290,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z491,Z4572,Z491,Z491⟩,⟨(R u93 Z1493 93),Z5612,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z6652 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R Z7587 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u84 Z921 84),(R Z5095 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z6839 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3677,Z7691,Z3677,Z3677⟩⟩,⟨⟨Z1145,(R Z5183 u120 120),Z1145,Z1145⟩,⟨Z1937,(R Z5984 u68 68),Z1937,Z1937⟩,⟨(R u103 Z2833 103),Z7004,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3885,Z7779,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,Z7805,(R u65 Z22 65)⟩,⟨Z1195,Z5438,Z1195,Z1195⟩,⟨Z1972,Z6092,Z1972,Z1972⟩,⟨(R u113 Z2933 113),(R Z7067 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4467,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨Z2235,(R Z6492 u64 64),Z2235,Z2235⟩,⟨Z3205,Z7493,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z594 76),Z4615,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1532 93),Z5652,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2456 u64 64),(R Z6729 u68 68),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3531,(R Z7642 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5120 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1819,(R (R Z5770 u106 106) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2615 113),(R Z6861 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3759,Z7725,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4186,Z7827,(R u1 Z39 1)⟩,⟨(R u8 Z1221 8),Z5462,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6228,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7136 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4515,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5571 u106 106),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u76 Z2275 76),Z6544,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3261 u111 111),Z7523,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z714,(R Z4678 u120 120),Z714,Z714⟩,⟨(R u93 Z1583 93),(R Z5673 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),(R Z6798 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3579,(R Z7659 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u29 Z1057 29),Z5139,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1835,(R Z5803 u120 120),Z1835,Z1835⟩,⟨(R u113 Z2726 113),(R (R Z6883 u64 64) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3823,Z7743,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4362,(R Z7850 u64 64),(R u1 Z92 1)⟩,⟨Z1317,(R Z5495 u120 120),Z1317,Z1317⟩,⟨(R u109 Z2121 109),Z6360,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3051,Z7230,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z447 65),Z4546,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),(R Z5594 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2309 45),Z6612,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,(R Z7566 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4715 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5703 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z6825 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,Z7678,Z3642,Z3642⟩⟩,⟨⟨Z1121,(R Z5161 u120 120),Z1121,Z1121⟩,⟨(R Z1866 u68 68),(R Z5853 u120 120),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2784 u120 120),Z6979,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3873,(R Z7765 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4428,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,Z5520,Z1358,Z1358⟩,⟨Z2199,Z6436,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7320,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z502,Z4582,Z502,Z502⟩,⟨Z1500,Z5620,Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6668,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3456,(R Z7604 u64 64),Z3456,Z3456⟩⟩,⟨⟨Z926,Z5100,Z926,Z926⟩,⟨Z1737,(R Z5732 u106 106),Z1737,Z1737⟩,⟨Z2575,(R Z6843 u68 68),Z2575,Z2575⟩,⟨Z3710,(R Z7696 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z1154,(R Z5189 u120 120),Z1154,Z1154⟩,⟨Z1946,(R Z6000 u68 68),Z1946,Z1946⟩,⟨Z2844,Z7011,Z2844,Z2844⟩,⟨Z4132,Z7784,Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,Z7809,(R u65 Z26 65)⟩,⟨Z1199,Z5445,Z1199,Z1199⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u60 Z2947 60),Z7088,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z300,Z4474,Z300,Z300⟩,⟨Z1402,(R Z5547 u120 120),Z1402,Z1402⟩,⟨(R Z2240 u111 111),Z6508,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3209,Z7503,Z3209,Z3209⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R Z4652 u106 106),(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u93 Z1536 93),Z5657,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2478,(R Z6741 u68 68),Z2478,Z2478⟩,⟨Z3538,Z7647,Z3538,Z3538⟩⟩,⟨⟨(R u84 Z1026 84),Z5125,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1823,Z5778,Z1823,Z1823⟩,⟨Z2628,(R Z6866 u68 68),Z2628,Z2628⟩,⟨Z3763,Z7730,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4318,(R Z7832 u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z1238 84),(R Z5469 u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2044,Z6247,Z2044,Z2044⟩,⟨(R u60 Z3003 60),Z7150,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4520,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u84 Z1444 84),Z5576,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2297 45),Z6564,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3300,(R Z7538 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4691,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5678,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2513 113),(R Z6806 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,Z7663,Z3594,Z3594⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5144 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,Z5809,Z1839,Z1839⟩,⟨Z2748,Z6947,Z2748,Z2748⟩,⟨Z3828,(R Z7747 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4378,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z5501,Z1327,Z1327⟩,⟨Z2151,Z6376,Z2151,Z2151⟩,⟨(R u60 Z3060 60),Z7257,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z466,Z4551,Z466,Z466⟩,⟨(R u29 Z1483 29),Z5599,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6623,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,Z7570,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4730,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5710 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6829 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,Z7683,Z3651,Z3651⟩⟩,⟨⟨Z1133,(R Z5173 u106 106),Z1133,Z1133⟩,⟨(R Z1870 u68 68),(R Z5859 u120 120),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2791,Z6987,Z2791,Z2791⟩,⟨Z3877,Z7770,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z247,Z4435,Z247,Z247⟩,⟨Z1368,(R Z5525 u106 106),Z1368,Z1368⟩,⟨Z2212,(R Z6448 u64 64),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7341,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z536 u12 12),Z4587,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1504 29),(R Z5633 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6692,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3491,(R Z7611 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z953,Z5104,Z953,Z953⟩,⟨(R Z1762 u106 106),(R Z5737 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),(R Z6848 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3718,(R Z7704 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z1167,Z5420,Z1167,Z1167⟩,⟨Z1950,(R Z6016 u68 68),Z1950,Z1950⟩,⟨Z2852,(R Z7015 u64 64),Z2852,Z2852⟩,⟨Z4138,(R Z7790 u64 64),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4171,Z7813,(R u65 Z30 65)⟩,⟨(R u8 Z1204 8),(R Z5450 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u103 Z2010 103),Z6144,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z2961 60),Z7111,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4492,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1408,Z5553,Z1408,Z1408⟩,⟨Z2244,Z6524,Z2244,Z2244⟩,⟨(R Z3234 u64 64),Z7507,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R Z4658 u106 106) u120 120),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u29 Z1555 29),Z5662,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6747 u64 64) u68 68),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3563,(R Z7651 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z5129,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1827,(R Z5785 u120 120),Z1827,Z1827⟩,⟨(R u84 Z2664 84),(R Z6871 u68 68),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3774,Z7734,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R Z7836 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5475,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2049 8),Z6268,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z3018,(R Z7157 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u8 Z372 8),Z4530,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u76 Z1451 76),(R Z5582 u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2301 45),Z6580,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3313 u124 124),Z7542,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4696 u120 120),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u16 Z1623 16),(R Z5691 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2517 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,Z7667,Z3615,Z3615⟩⟩,⟨⟨Z1107,Z5151,Z1107,Z1107⟩,⟨Z1849,Z5816,Z1849,Z1849⟩,⟨Z2759,Z6955,Z2759,Z2759⟩,⟨Z3854,Z7752,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4403,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z5508,Z1347,Z1347⟩,⟨Z2158,Z6396,Z2158,Z2158⟩,⟨(R u60 Z3067 60),(R Z7271 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4563 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5604 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3395,Z7576,Z3395,Z3395⟩⟩,⟨⟨(R Z905 u20 20),Z5090,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5715,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6833 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3671,(R Z7687 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1137,Z5178,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5868,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),Z6994,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3881,Z7774,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z281,Z4447,Z281,Z281⟩,⟨Z1380,Z5530,Z1380,Z1380⟩,⟨Z2217,Z6464,Z2217,Z2217⟩,⟨(R Z3179 u64 64),Z7362,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4599,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1508 29),Z5638,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R Z6708 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3500,(R Z7631 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z959 u20 20),Z5109,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),Z5742,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6853 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3725,Z7708,Z3725,Z3725⟩⟩,⟨⟨Z1172,Z5426,Z1172,Z1172⟩,⟨Z1963,Z6052,Z1963,Z1963⟩,⟨(R Z2864 u64 64),Z7020,(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z4144,Z7797,Z4144,Z4144⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R Z7802 u64 64),(R u65 Z19 65)⟩,⟨Z1184,Z5433,Z1184,Z1184⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨(R u113 Z2921 113),Z7032,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,(R Z4455 u120 120),Z292,Z292⟩,⟨Z1385,Z5536,Z1385,Z1385⟩,⟨Z2229,Z6488,Z2229,Z2229⟩,⟨Z3195,(R Z7394 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R Z4607 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1529 93),Z5646,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),(R Z6724 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3527,Z7638,Z3527,Z3527⟩⟩,⟨⟨Z988,Z5116,Z988,Z988⟩,⟨(R u103 Z1808 103),(R Z5749 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),(R Z6858 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3739,(R Z7717 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4182,Z7820,(R u1 Z36 1)⟩,⟨(R u8 Z1215 8),Z5458,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6192,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7121,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4506,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u60 Z1417 60),(R Z5567 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2256 60),Z6537,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3246,Z7514,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z684 16),(R Z4671 u106 106),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1580 93),(R Z5668 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),(R Z6795 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,Z7656,Z3574,Z3574⟩⟩,⟨⟨Z1042,Z5136,Z1042,Z1042⟩,⟨Z1832,(R Z5800 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3813,(R Z7740 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4354 u120 120),(R Z7847 u64 64),(R u1 Z89 1)⟩,⟨Z1307,(R (R Z5490 u106 106) u120 120),Z1307,Z1307⟩,⟨Z2067,(R Z6291 u64 64),Z2067,Z2067⟩,⟨(R Z3048 u124 124),(R Z7172 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),Z5589,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),(R Z6600 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7560 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4707,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1650,(R Z5698 u120 120),Z1650,Z1650⟩,⟨(R u49 Z2523 49),(R Z6822 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R Z7672 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1117,(R Z5158 u106 106),Z1117,Z1117⟩,⟨Z1858,(R Z5846 u106 106),Z1858,Z1858⟩,⟨(R Z2781 u120 120),Z6974,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3863,(R Z7758 u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z218,Z4422,Z218,Z218⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4574 u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1495 93),Z5615,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z6656,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,Z7589,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z922 84),Z5096,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1723,(R Z5721 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z6840 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3679,Z7692,Z3679,Z3679⟩⟩,⟨⟨Z1146,Z5185,Z1146,Z1146⟩,⟨Z1940,(R Z5988 u68 68),Z1940,Z1940⟩,⟨(R Z2835 u120 120),Z7007,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3886,Z7780,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4162 u106 106),Z7806,(R u65 Z23 65)⟩,⟨Z1196,(R Z5439 u120 120),Z1196,Z1196⟩,⟨Z1973,Z6096,Z1973,Z1973⟩,⟨(R u113 Z2934 113),Z7083,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4470,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1395,Z5541,Z1395,Z1395⟩,⟨(R Z2236 u111 111),Z6496,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3206,(R Z7500 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z595 76),Z4616,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1533 93),Z5653,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2472,(R (R Z6730 u64 64) u68 68),Z2472,Z2472⟩,⟨Z3533,Z7643,Z3533,Z3533⟩⟩,⟨⟨(R u84 Z1020 84),Z5121,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1820,(R Z5772 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3760,(R Z7726 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4187,(R Z7829 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z1228 84),Z5463,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2030,(R Z6232 u64 64),Z2030,Z2030⟩,⟨(R Z2997 u106 106),(R Z7144 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4516,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1440,Z5572,Z1440,Z1440⟩,⟨(R u76 Z2277 76),Z6548,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3263 u111 111),(R Z7530 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z715,(R Z4679 u120 120),Z715,Z715⟩,⟨(R u93 Z1590 93),Z5674,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),(R Z6799 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3585,Z7660,Z3585,Z3585⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5141 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z5805,Z1836,Z1836⟩,⟨Z2734,Z6896,Z2734,Z2734⟩,⟨Z3825,Z7744,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4363,(R Z7851 u64 64),(R u1 Z100 1)⟩,⟨Z1321,Z5497,Z1321,Z1321⟩,⟨(R u109 Z2122 109),Z6364,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),Z7235,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4547,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1475 29),Z5596,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2310 45),Z6616,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z7567,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4716 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1656 u80 80),(R Z5704 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2528 49),(R Z6826 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,Z7679,Z3644,Z3644⟩⟩,⟨⟨Z1122,Z5163,Z1122,Z1122⟩,⟨(R Z1867 u68 68),Z5855,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2785,Z6982,Z2785,Z2785⟩,⟨Z3874,(R Z7767 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4431,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,Z5521,Z1359,Z1359⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7323,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z510 u106 106),Z4583,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1501 29),(R Z5621 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R Z6672 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,Z7607,Z3458,Z3458⟩⟩,⟨⟨Z927,Z5101,Z927,Z927⟩,⟨(R Z1759 u106 106),(R Z5733 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6845 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3712,Z7697,Z3712,Z3712⟩⟩,⟨⟨Z1155,Z5192,Z1155,Z1155⟩,⟨Z1947,(R Z6004 u68 68),Z1947,Z1947⟩,⟨Z2846,Z7012,Z2846,Z2846⟩,⟨Z4134,Z7785,Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4167,Z7810,(R u65 Z27 65)⟩,⟨Z1200,(R Z5447 u106 106),Z1200,Z1200⟩,⟨(R u103 Z2004 103),Z6132,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z2950 60),(R Z7094 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4475,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1404,Z5549,Z1404,Z1404⟩,⟨(R Z2241 u111 111),Z6512,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3211,Z7504,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z4654 u106 106),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨Z1552,Z5658,Z1552,Z1552⟩,⟨(R Z2482 u111 111),(R Z6743 u68 68),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3539,Z7648,Z3539,Z3539⟩⟩,⟨⟨(R u84 Z1028 84),Z5126,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1824,Z5781,Z1824,Z1824⟩,⟨(R u60 Z2642 60),(R Z6867 u68 68),(R u60 Z2642 60),(R u60 Z2642 60)⟩,⟨Z3765,(R Z7731 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4326,Z7833,(R u65 Z66 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5471,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u8 Z2045 8),Z6248,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z3005 60),(R Z7151 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4526 u106 106),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u76 Z1445 76),(R Z5577 u120 120),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2298 45),(R Z6568 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,Z7539,Z3306,Z3306⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4692,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),Z5679,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z6807 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,Z7664,Z3596,Z3596⟩⟩,⟨⟨Z1091,Z5146,Z1091,Z1091⟩,⟨Z1845,Z5810,Z1845,Z1845⟩,⟨Z2749,Z6950,Z2749,Z2749⟩,⟨Z3829,Z7748,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4379,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1329,Z5502,Z1329,Z1329⟩,⟨Z2152,Z6380,Z2152,Z2152⟩,⟨(R u60 Z3061 60),(R Z7264 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z469,Z4552,Z469,Z469⟩,⟨(R u93 Z1484 93),(R Z5601 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z7571,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4731,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5711,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6830 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3653,(R Z7684 u64 64),Z3653,Z3653⟩⟩,⟨⟨Z1134,(R (R Z5174 u106 106) u120 120),Z1134,Z1134⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨Z2794,Z6988,Z2794,Z2794⟩,⟨Z3878,Z7771,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z4442 u106 106),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨Z2213,Z6452,Z2213,Z2213⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7345,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4588,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1505 29),(R (R Z5634 u106 106) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6696,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3493,Z7625,Z3493,Z3493⟩⟩,⟨⟨Z954,Z5105,Z954,Z954⟩,⟨(R Z1763 u106 106),Z5738,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2588 49),(R Z6849 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3719,Z7705,Z3719,Z3719⟩⟩,⟨⟨Z1169,Z5422,Z1169,Z1169⟩,⟨Z1956,(R Z6020 u68 68),Z1956,Z1956⟩,⟨Z2853,Z7016,Z2853,Z2853⟩,⟨Z4139,(R Z7793 u64 64),Z4139,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4172,Z7815,(R u65 Z31 65)⟩,⟨Z1205,Z5452,Z1205,Z1205⟩,⟨(R u103 Z2013 103),Z6148,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z2962 60),Z7115,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4494,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1409,Z5554,Z1409,Z1409⟩,⟨(R u60 Z2245 60),Z6528,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3235 u64 64),Z7508,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4659 u106 106) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z5663,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z6766 u68 68),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3564,Z7652,Z3564,Z3564⟩⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),(R Z5131 u106 106),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1828,Z5788,Z1828,Z1828⟩,⟨(R u84 Z2670 84),(R Z6872 u68 68),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3793,Z7735,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4336,(R Z7841 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z5476,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2050 8),Z6272,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z3038,Z7165,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4531,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z5583 u120 120),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2302 45),Z6584,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3314 u120 120),Z7543,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4702,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1628 u64 64),Z5693,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),(R Z6818 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,Z7668,Z3616,Z3616⟩⟩,⟨⟨Z1108,Z5152,Z1108,Z1108⟩,⟨Z1850,(R Z5838 u106 106),Z1850,Z1850⟩,⟨Z2769,Z6956,Z2769,Z2769⟩,⟨Z3858,(R Z7753 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4404,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,Z5509,Z1348,Z1348⟩,⟨Z2159,(R Z6400 u64 64),Z2159,Z2159⟩,⟨(R u60 Z3068 60),Z7276,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4564 u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1489 93),Z5606,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6644,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3417,(R Z7577 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z906 u20 20),Z5091,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5716,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6835 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,Z7688,Z3672,Z3672⟩⟩,⟨⟨Z1140,(R Z5179 u120 120),Z1140,Z1140⟩,⟨Z1924,(R Z5871 u120 120),Z1924,Z1924⟩,⟨(R u103 Z2827 103),Z6998,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3882,(R Z7775 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z282,Z4450,Z282,Z282⟩,⟨Z1381,Z5531,Z1381,Z1381⟩,⟨Z2219,Z6468,Z2219,Z2219⟩,⟨(R Z3180 u64 64),(R Z7369 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4602,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),(R Z5639 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z6712 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3501,Z7633,Z3501,Z3501⟩⟩,⟨⟨(R Z960 u20 20),Z5110,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,(R Z5743 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z6854 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3726,Z7709,Z3726,Z3726⟩⟩,⟨⟨Z1173,(R Z5427 u120 120),Z1173,Z1173⟩,⟨Z1964,Z6055,Z1964,Z1964⟩,⟨(R Z2865 u64 64),Z7027,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z4146,Z7798,Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4154,Z7803,(R u65 Z20 65)⟩,⟨Z1190,Z5434,Z1190,Z1190⟩,⟨Z1969,Z6084,Z1969,Z1969⟩,⟨(R u113 Z2927 113),Z7034,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z293,Z4462,Z293,Z293⟩,⟨Z1386,Z5537,Z1386,Z1386⟩,⟨Z2230,(R Z6489 u64 64),Z2230,Z2230⟩,⟨Z3196,(R Z7396 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R Z4608 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1530 93),(R Z5648 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),(R Z6726 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3528,Z7640,Z3528,Z3528⟩⟩,⟨⟨(R u84 Z1016 84),Z5117,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1815,Z5752,Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6859 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3756,(R Z7722 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4183,Z7824,(R u1 Z37 1)⟩,⟨Z1216,Z5459,Z1216,Z1216⟩,⟨(R (R u103 Z2025 103) u111 111),Z6200,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R Z2994 u124 124),(R Z7127 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u8 Z359 8),Z4507,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u60 Z1420 60),(R (R Z5568 u106 106) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2264 u12 12),Z6540,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3258 u111 111),Z7515,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u16 Z686 16),Z4675,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1581 93),Z5670,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),(R Z6796 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,Z7657,Z3575,Z3575⟩⟩,⟨⟨(R u29 Z1044 29),Z5137,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R Z5801 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R (R Z6880 u64 64) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3818,Z7741,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4355 u120 120),(R Z7848 u64 64),(R u1 Z90 1)⟩,⟨Z1309,(R Z5493 u106 106),Z1309,Z1309⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6292 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z3049 u124 124),Z7203,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4538 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),(R Z5591 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2307 45),Z6604,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3333,(R Z7563 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4708,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R Z1653 u80 80),Z5700,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2524 49),(R Z6823 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,Z7673,Z3639,Z3639⟩⟩,⟨⟨Z1118,Z5159,Z1118,Z1118⟩,⟨Z1861,(R (R Z5848 u106 106) u120 120),Z1861,Z1861⟩,⟨(R Z2782 u120 120),Z6975,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3866,Z7761,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4426,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z5517 u120 120),Z1356,Z1356⟩,⟨Z2197,Z6424,Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z7308,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4575 u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1497 93),Z5616,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,(R Z7596 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u84 Z923 84),Z5097,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1735,Z5723,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R Z6841 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,Z7694,Z3707,Z3707⟩⟩,⟨⟨Z1148,Z5186,Z1148,Z1148⟩,⟨Z1943,(R Z5992 u68 68),Z1943,Z1943⟩,⟨Z2841,(R Z7008 u64 64),Z2841,Z2841⟩,⟨Z4130,(R Z7781 u64 64),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4163 u106 106),(R Z7807 u64 64),(R u65 Z24 65)⟩,⟨Z1197,Z5441,Z1197,Z1197⟩,⟨Z1974,(R Z6100 u64 64),Z1974,Z1974⟩,⟨(R u113 Z2939 113),Z7085,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4471,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1396,(R Z5544 u106 106),Z1396,Z1396⟩,⟨(R Z2237 u111 111),Z6500,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3207,Z7501,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z601 76),Z4619,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1534 93),Z5654,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,(R Z6736 u68 68),Z2473,Z2473⟩,⟨Z3534,Z7644,Z3534,Z3534⟩⟩,⟨⟨(R u84 Z1022 84),Z5122,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1821,Z5774,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R Z6863 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3761,Z7727,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4188,Z7830,(R u1 Z43 1)⟩,⟨Z1229,(R Z5466 u106 106),Z1229,Z1229⟩,⟨Z2042,Z6244,Z2042,Z2042⟩,⟨(R (R Z2998 u106 106) u124 124),Z7147,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u8 Z365 8),Z4518,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u84 Z1441 84),(R Z5573 u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u76 Z2286 76),Z6552,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3293,Z7531,Z3293,Z3293⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4686,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5675,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2511 113),(R Z6803 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,Z7661,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1076 93),Z5142,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5806,Z1837,Z1837⟩,⟨Z2745,Z6912,Z2745,Z2745⟩,⟨Z3826,Z7745,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4364,(R Z7852 u64 64),(R u1 Z101 1)⟩,⟨Z1322,Z5498,Z1322,Z1322⟩,⟨(R Z2133 u106 106),Z6368,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3055 60),Z7240,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z455 u77 77),Z4548,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1477 29),Z5597,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z6620,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7568,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4718 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1657 u80 80),Z5707,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6827 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3647,Z7680,Z3647,Z3647⟩⟩,⟨⟨Z1124,Z5164,Z1124,Z1124⟩,⟨(R Z1868 u68 68),Z5856,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2786 u120 120),Z6984,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3875,(R Z7768 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4432,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨Z2210,Z6443,Z2210,Z2210⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7332,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z512,Z4584,Z512,Z512⟩,⟨(R u29 Z1502 29),Z5623,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6680,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,Z7609,Z3488,Z3488⟩⟩,⟨⟨Z934,Z5102,Z934,Z934⟩,⟨(R Z1760 u106 106),(R (R Z5734 u106 106) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2578 49),(R Z6846 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3715,Z7699,Z3715,Z3715⟩⟩,⟨⟨Z1158,Z5418,Z1158,Z1158⟩,⟨Z1948,(R Z6008 u68 68),Z1948,Z1948⟩,⟨Z2847,Z7013,Z2847,Z2847⟩,⟨Z4135,(R Z7786 u64 64),Z4135,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4168,(R Z7811 u64 64),(R u65 Z28 65)⟩,⟨Z1201,Z5448,Z1201,Z1201⟩,⟨(R u103 Z2007 103),Z6136,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z2958 60),(R Z7106 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4476,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1406,Z5550,Z1406,Z1406⟩,⟨Z2242,Z6516,Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z7505,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4655 u106 106),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1553,(R Z5659 u120 120),Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6745 u68 68),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3540,Z7649,Z3540,Z3540⟩⟩,⟨⟨(R u84 Z1030 84),Z5127,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,Z5782,Z1825,Z1825⟩,⟨(R u60 Z2645 60),(R (R Z6868 u64 64) u68 68),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3767,(R Z7732 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4327,Z7834,(R u65 Z67 65)⟩,⟨Z1254,Z5472,Z1254,Z1254⟩,⟨(R u8 Z2046 8),Z6252,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u60 Z3006 60),Z7153,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4527 u106 106),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5579,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u45 Z2299 45),Z6572,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7540,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4694 u120 120),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5688 u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2515 113),(R Z6809 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z7665,Z3613,Z3613⟩⟩,⟨⟨Z1095,Z5147,Z1095,Z1095⟩,⟨Z1846,(R Z5812 u120 120),Z1846,Z1846⟩,⟨Z2750,Z6951,Z2750,Z2750⟩,⟨Z3830,Z7749,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4383,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,(R Z5504 u120 120),Z1330,Z1330⟩,⟨Z2156,Z6388,Z2156,Z2156⟩,⟨(R u60 Z3062 60),Z7265,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z477,Z4555,Z477,Z477⟩,⟨(R u93 Z1485 93),Z5602,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6628 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,Z7573,Z3359,Z3359⟩⟩,⟨⟨Z883,Z5088,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5712,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6831 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3654,Z7685,Z3654,Z3654⟩⟩,⟨⟨Z1135,(R Z5176 u106 106),Z1135,Z1135⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5864 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2796,Z6990,Z2796,Z2796⟩,⟨Z3879,Z7772,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z4443 u106 106),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1370,Z5527,Z1370,Z1370⟩,⟨Z2214,Z6456,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7350,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4594 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 Z1506 29),(R Z5636 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R Z6700 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,(R Z7626 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z957 u20 20),Z5106,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,(R Z5739 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z6850 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3722,Z7706,Z3722,Z3722⟩⟩,⟨⟨Z1170,(R Z5424 u106 106),Z1170,Z1170⟩,⟨Z1957,(R Z6024 u68 68),Z1957,Z1957⟩,⟨Z2856,Z7017,Z2856,Z2856⟩,⟨Z4142,(R Z7795 u64 64),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4174 u120 120),(R Z7816 u64 64),(R u65 Z32 65)⟩,⟨(R u8 Z1209 8),Z5454,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u103 Z2016 103),(R Z6168 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2965,Z7116,Z2965,Z2965⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4495,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1412,(R Z5555 u120 120),Z1412,Z1412⟩,⟨(R u60 Z2248 60),(R Z6532 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3237,Z7509,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4666 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5665 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z6770 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3566,Z7653,Z3566,Z3566⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z5132,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1829,(R Z5796 u106 106),Z1829,Z1829⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6873 u64 64) u68 68),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3794,Z7736,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4350,(R Z7842 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2057 103),Z6280,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3043,(R Z7166 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u8 Z376 8),Z4532,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5586,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2303 45),Z6588,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7544,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4703,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1639,(R Z5694 u120 120),Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R Z6819 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3617,Z7669,Z3617,Z3617⟩⟩,⟨⟨Z1111,(R Z5153 u120 120),Z1111,Z1111⟩,⟨Z1852,(R Z5841 u106 106),Z1852,Z1852⟩,⟨Z2778,Z6963,Z2778,Z2778⟩,⟨Z3859,Z7754,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4407 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,Z5510,Z1349,Z1349⟩,⟨Z2160,Z6404,Z2160,Z2160⟩,⟨(R u60 Z3072 60),Z7284,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z486 76),Z4567,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1490 93),Z5607,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6648,Z2329,Z2329⟩,⟨Z3422,Z7580,Z3422,Z3422⟩⟩,⟨⟨(R Z907 u20 20),Z5092,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5718 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6837 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3674,Z7689,Z3674,Z3674⟩⟩,⟨⟨Z1142,Z5181,Z1142,Z1142⟩,⟨Z1930,(R Z5968 u68 68),Z1930,Z1930⟩,⟨Z2828,Z6999,Z2828,Z2828⟩,⟨Z3883,Z7776,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z283,Z4451,Z283,Z283⟩,⟨Z1382,Z5532,Z1382,Z1382⟩,⟨Z2223,Z6472,Z2223,Z2223⟩,⟨(R Z3181 u64 64),Z7372,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u79 Z550 79),Z4603,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1510 29),Z5641,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R Z6719 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3503,Z7634,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z967 84),(R Z5111 u120 120),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1791 u39 39),Z5745,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3733,Z7710,Z3733,Z3733⟩⟩,⟨⟨Z1180,Z5429,Z1180,Z1180⟩,⟨Z1965,Z6060,Z1965,Z1965⟩,⟨(R Z2866 u64 64),Z7028,(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z4147,Z7799,Z4147,Z4147⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29635 ok29635)
