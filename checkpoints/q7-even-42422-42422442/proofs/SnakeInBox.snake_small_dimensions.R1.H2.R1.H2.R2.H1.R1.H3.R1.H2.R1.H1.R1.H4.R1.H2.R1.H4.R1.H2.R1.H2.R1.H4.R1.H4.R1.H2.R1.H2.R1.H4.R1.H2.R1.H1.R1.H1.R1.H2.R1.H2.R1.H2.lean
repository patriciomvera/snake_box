import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s33130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 9372026965513663807564) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 96766553161742) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015240155303) (lf 117659421818926) (lf 105015240155303) (lf 105015240155303)) (node (lf 1974473) (lf 10403037198) (lf 1974473) (lf 1974473)) (node (lf 13503584176538450182190) (lf 8707754997987748134934) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6420178585566483398790) (lf 1144021517400522768) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258007) (lf 138553498501216) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549304248956272724) (lf 130853696135278) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905641205941) (lf 1107994367903711288) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220745) (lf 1144008874291871788) (lf 1220745) (lf 1220745)) (node (lf 4228309039) (lf 9298239971626505338924) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 82472499068936) (lf 843843) (lf 843843)) (lf 2056427))) (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 127554490237064) (lf 7822320286348798918672) (lf 127554490237064) (lf 127554490237064)) (node (lf 13490495625) (lf 137997836550152) (lf 13490495625) (lf 13490495625)) (node (lf 16175145161) (lf 107761669537806) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490004101) (lf 3342697) (lf 13490004101) (lf 13490004101)) (node (lf 97318524526737) (lf 139650057355316) (lf 97318524526737) (lf 97318524526737)) (node (lf 8929188018558074372242) (lf 10403086356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718383) (lf 8781541981979301953572) (lf 17114718383) (lf 17114718383))) (node (node (lf 82814444134824463330082835) (lf 12886237248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136309) (lf 8264925058224903012382) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827027) (lf 138005084799032) (lf 1827027) (lf 1827027)) (node (lf 69826975260727) (lf 8781695123058330501190) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 86441664369572064459407374) (lf 900827140743299136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9371810785588483047582) (lf 9150539919346505515054) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990819) (lf 129751499767816) (lf 1990819) (lf 1990819)) (lf 14093884496544902529086))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 95668115193886) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 1130494775330652172) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 96766955814932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42332338626565) (lf 3424633) (lf 42332338626565) (lf 42332338626565)) (node (lf 12282405043) (lf 131954281152576) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 96768030367780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175177905) (lf 8781541983078813581350) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295408773) (lf 14362001475) (lf 14295408773) (lf 14295408773)) (node (lf 1548443) (lf 9150485867354883948574) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1062958374113345606) (lf 8389369933) (lf 8389369933)) (lf 140204310323383)) (node (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8855337975369133785142) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 8707908114877520871436) (lf 15638241445) (lf 15638241445)) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827015) (lf 1130485979371716622) (lf 1827015) (lf 1827015)) (node (lf 130307497500845) (lf 134150351650836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401540) (lf 3539327) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 136353133035596) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 1130533259983028262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867061) (lf 1044943977013116998) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 17046986878) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 9297969755648862617644) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 1130537662727225452) (lf 17114603743) (lf 17114603743)) (lf 66528306077753)) (node (node (lf 125906229502117) (lf 136349106503696) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 9150503900445091135552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 8559964868217642598414) (lf 7986798631) (lf 7986798631)) (lf 3162383)))) (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 11208532105) (lf 8855247882485865283600) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 9372062998708729348180) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 1062946278613024782) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1188959098322862084) (lf 3473761) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403519221903) (lf 138550143057966) (lf 131403519221903) (lf 131403519221903)) (node (lf 1974417) (lf 747682760227078164) (lf 1974417) (lf 1974417)) (node (lf 140203907735783) (lf 127553416003606) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 149534722342920) (lf 11544059948) (lf 149534722342920) (lf 149534722342920)) (node (lf 93696104730989123407855638) (lf 139654083887216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1441819) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 15972810808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 221203) (lf 1144009973803499566) (lf 221203) (lf 221203)) (node (lf 8523341871) (lf 7822239238048180518958) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (lf 14020088513050675216444))) (node (node (node (lf 1597587) (lf 3359023) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 8855355968876922372112) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1062934733338279944) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9076689875064563744782) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 116560447045686) (lf 16174686383) (lf 16174686383)) (node (lf 7852433477) (lf 138000521674774) (lf 7852433477) (lf 7852433477)) (node (lf 1657386792662171752) (lf 127554355527716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 13423108168) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732695606) (lf 7084360459103108497438) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728715) (lf 1269816) (lf 1728715) (lf 1728715)) (node (lf 136905775538391) (lf 9076870049835984470086) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1302673) (lf 963880284506996808) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702584) (lf 9372062977818008420398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 78074720927756) (lf 7852597349) (lf 7852597349)) (lf 1148555360443678942))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059428) (lf 109961766567966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980293) (lf 85221546852364) (lf 13758980293) (lf 13758980293)) (node (lf 139104396091627) (lf 11812372500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887797121270128132100) (lf 3375485) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 112163608428616) (lf 16308953267) (lf 16308953267)) (node (lf 5839052823) (lf 1130537657895387172) (lf 5839052823) (lf 5839052823)) (node (lf 7986913395) (lf 8707908129171172032550) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 9298077834343338311710) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 13288824902) (lf 16980353237) (lf 16980353237)) (lf 9372063017957968363702)) (node (node (lf 29140078338053) (lf 86871082516496) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 7822338321638029361206) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 5534689832924518449166) (lf 16443547845) (lf 16443547845)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 117659287601196) (lf 25841409253391) (lf 25841409253391)) (node (lf 1958031) (lf 96767426281486) (lf 1958031) (lf 1958031)) (node (lf 8855504637150434525356) (lf 7305658333195195957270) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81604190059559036492267526) (lf 734173610343907344) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098977826827436180) (lf 123159530176596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798001593970114710) (lf 11141341222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434528969722038816768052) (lf 13288996934) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429708439) (lf 1008895937332641822) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 8855256905078282829868) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 16846274670) (lf 2089183) (lf 2089183)) (lf 136905775554793)) (node (node (lf 30239724199943) (lf 7379409277394614468624) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 792723703900438542) (lf 15638257863) (lf 15638257863)) (lf 3457297)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 15637733513) (lf 7896026197850478526480) (lf 15637733513) (lf 15637733513)) (node (lf 7047028745) (lf 9372081028500401651824) (lf 7047028745) (lf 7047028745)) (node (lf 15638257865) (lf 882783596854050830) (lf 15638257865) (lf 15638257865))) (node (node (lf 1188989885118226438) (lf 3162467) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7010555477762724118670) (lf 109963242962996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174882961) (lf 85222083723284) (lf 16174882961) (lf 16174882961)) (node (lf 140203907735727) (lf 96768029556772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187983) (lf 11677491246) (lf 1187983) (lf 1187983)) (node (lf 135801968320663) (lf 6420241643651337650206) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007711) (lf 107762541953080) (lf 1007711) (lf 1007711)) (node (lf 9298276040563618382004) (lf 8560181070686570725444) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1269899) (lf 1144013272338382900) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 9371765740242601426990) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 11812274184) (lf 1925351) (lf 1925351)) (lf 139104664527037))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8855391997673941401616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 9127026696) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 127552879132686) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 136351656640566) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 1130512368188047382) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1107982276497424422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243039678052057092) (lf 13690830915) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 499739) (lf 7379562407478526738462) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1062957274601717828) (lf 1663131) (lf 1663131)) (node (lf 140204444672183) (lf 9003074085033454960744) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1581201) (lf 1135017070347386952) (lf 1581201) (lf 1581201)) (node (lf 12953575601) (lf 9150485879449511854132) (lf 12953575601) (lf 12953575601)) (node (lf 7315693637) (lf 96766418944012) (lf 7315693637) (lf 7315693637)) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611405) (lf 1130537656284774412) (lf 15906611405) (lf 15906611405)) (node (lf 130307900154029) (lf 107762072190996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 131954818023496) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 138000521805862) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662515) (lf 108863462883384) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 9371909846634584522782) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1130534363923857512) (lf 6510338135) (lf 6510338135)) (lf 9372058511608756486326)) (node (node (lf 10773348927598900822020) (lf 100065222246416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 9150548930943806783542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 7305577264003856629774) (lf 7449944167) (lf 7449944167)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 138550008840236) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14966907023) (lf 882790748645785614) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 891809493309505558) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 810737552788455440) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 139652204838996) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272585) (lf 16845766712) (lf 6510272585) (lf 6510272585)) (node (lf 136905641320629) (lf 15839133804) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985488019) (lf 878297596391964716) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 7896107278036934131756) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818524) (lf 16846340214) (lf 193520556818524) (lf 193520556818524)) (lf 136905708437736)) (node (node (lf 10847144907794593103878) (lf 7084324422609508073488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 9150666034429723279432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 747675607227482126) (lf 16040911015) (lf 16040911015)) (lf 3195157)))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1138823) (lf 1138823)) (node (lf 15637815433) (lf 8855301925681393827856) (lf 15637815433) (lf 15637815433)) (node (lf 15638012103) (lf 1130485978969063432) (lf 15638012103) (lf 15638012103)) (node (lf 16712016101) (lf 9529917454) (lf 16712016101) (lf 16712016101))) (node (node (lf 13490004103) (lf 3178857) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 123157382692916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 1062934734143586324) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 11006312484) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456909) (lf 12080144436) (lf 11879456909) (lf 11879456909)) (node (lf 1107986125593821334) (lf 9297933719155262193694) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 138004279394360) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 129755526299716) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 1008913531129298998) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 7896071250339426730030) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 108860778528776) (lf 1990891) (lf 1990891)) (lf 1139548160517701820))) (node (node (node (lf 2483134469) (lf 3211577) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 9372026932528314974224) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 698139315498287116) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 135249460641806) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320592) (lf 112163071557696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134704470204565) (lf 1130538756467507222) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 7305793449980110340134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147925139) (lf 14227767363) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558540946620442) (lf 9298023791147809767454) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 13154607172) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 130857722298476) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 581699) (lf 8855446060660679245876) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 11812306956) (lf 6778560549) (lf 6778560549)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 139648580960286) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 16845471756) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 9076689878363098628116) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 116561923440716) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 891803996086911014) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056519836713138) (lf 1441848) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044239291965458) (lf 16643981379) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9224227824150015983770) (lf 9372062969021915398174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 16846225512) (lf 6376054815) (lf 6376054815)) (lf 8121147497)) (node (node (lf 15369347237) (lf 116557896908816) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 792716007318929422) (lf 7986864231) (lf 7986864231)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3211609) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 105564793733166) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843405) (lf 1130531059349127182) (lf 1843405) (lf 1843405)) (node (lf 69826438324271) (lf 10066788374) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 138552827412566) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967253) (lf 138001998282822) (lf 8120967253) (lf 8120967253)) (node (lf 139104933028069) (lf 891820483057057848) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 8855392013067104190508) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 81372987424776) (lf 876645) (lf 876645)) (lf 1040507)) (node (node (lf 15503581351) (lf 9150359758868735950864) (lf 15503581351) (lf 15503581351)) (node (lf 15503777927) (lf 9371900864724097204300) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 8707610878401625505806) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277079))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 7527055287578597376016) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 9372081008709192351820) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 882802293517877262) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 123156980039726) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646737) (lf 16845488142) (lf 1646737) (lf 1646737)) (node (lf 140203907735787) (lf 8781541974282720559126) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187857) (lf 10940039198) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 139653010145376) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248285167688) (lf 138004682637422) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 136905641074869) (lf 13288128568) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10067542152) (lf 819750794189783086) (lf 10067542152) (lf 10067542152)) (node (lf 4228309023) (lf 9372026947921477763116) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 8707601867903835865096) (lf 942147) (lf 942147)) (lf 2072701))) (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 127555161342088) (lf 7896107262643771342864) (lf 127555161342088) (lf 127555161342088)) (node (lf 128106595131529) (lf 1130511267736879112) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 8560181040999756775438) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187977) (lf 3244397) (lf 1187977) (lf 1187977)) (node (lf 132503030849709) (lf 105565330604086) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 16845537300) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 9076689887159191650340) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 8855220868584682405918) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827019) (lf 135250333057080) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 9076843028238220197958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546511) (lf 1144019869408149568) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 9150548926545760272430) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 130851011411976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 98966650126366) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 96767426265100) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792429645) (lf 882802293920530452) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 137999715598372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175145137) (lf 9002902911963730853926) (lf 16175145137) (lf 16175145137))) (node (node (lf 14295670933) (lf 14362894422) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 9371846796239801221150) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 1130533262130511942) (lf 15101305045) (lf 15101305045)) (lf 140204310192311)) (node (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9150485880549023481910) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 127552744914956) (lf 16443613413) (lf 16443613413)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958087) (lf 738675560569667598) (lf 1958087) (lf 1958087)) (node (lf 139104127393965) (lf 7305649325995941199894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 846776247694688404) (lf 138552156323916) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951382) (lf 1130534359494672422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305913909) (lf 1071965574777389126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642899) (lf 17046683715) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 9371756731943835041836) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1108015261108060268) (lf 1827031) (lf 1827031)) (lf 8121131065)) (node (node (lf 125905692565637) (lf 138548129792016) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 9298077853035035983936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 8707538820807587446798) (lf 6912794663) (lf 6912794663)) (lf 3244303)))) (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 15637733541) (lf 9371756716550672252944) (lf 15637733541) (lf 15637733541)) (node (lf 7047028805) (lf 9150593984532266614870) (lf 7047028805) (lf 7047028805)) (node (lf 16175145191) (lf 1071953477867782158) (lf 16175145191) (lf 16175145191))) (node (node (lf 9740205138888510980100) (lf 3490145) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 139649654702126) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174915785) (lf 1130494775867523092) (lf 16174915785) (lf 16174915785)) (node (lf 16175194343) (lf 134150485868566) (lf 16175194343) (lf 16175194343))) (node (node (lf 149534722326536) (lf 11543273516) (lf 149534722326536) (lf 149534722326536)) (node (lf 93696104730988573316399126) (lf 138555109113976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007709) (lf 1441947) (lf 1007709) (lf 1007709)) (node (lf 134705544077493) (lf 1108019656671526968) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 221195) (lf 900818892459933748) (lf 221195) (lf 221195)) (node (lf 8523341855) (lf 7896026214343152943150) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 96766150508552) (lf 1990885) (lf 1990885)) (lf 14020088513050138345532))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 9150503874056812068880) (lf 3020251147) (lf 3020251147)) (node (lf 12175328511995280900106) (lf 1130533257969762312) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726091) (lf 108861181181966) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607919) (lf 117659958689846) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704818709) (lf 82467130400790) (lf 5704818709) (lf 5704818709)) (node (lf 202317723713644) (lf 129753378816036) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 7748434236364146507923) (lf 13422362691) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058732695604) (lf 9150404802561591132190) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2056403) (lf 2056248) (lf 2056403) (lf 2056403)) (node (lf 136905775538359) (lf 134153707094086) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1581215) (lf 1080973874818842696) (lf 1581215) (lf 1581215)) (node (lf 175926223028284) (lf 8264961099116549947444) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 82472767504396) (lf 7047258181) (lf 7047258181)) (lf 1148555360443678910))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 112160789856286) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832738501) (lf 1130512367516958732) (lf 14832738501) (lf 14832738501)) (node (lf 132507057873069) (lf 1107966880112902164) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743115) (lf 3391869) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 116561655005256) (lf 16308920467) (lf 16308920467)) (node (lf 7986667543) (lf 11007123492) (lf 7986667543) (lf 7986667543)) (node (lf 7852679251) (lf 129753513033766) (lf 7852679251) (lf 7852679251))) (node (node (lf 30238650327059) (lf 15033983072) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 8855392005370522796062) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 16845946950) (lf 16980353229) (lf 16980353229)) (lf 9372063017957968232630)) (node (node (lf 55528894341157) (lf 94567664025616) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 8855355989767643299894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 6124985643284297842702) (lf 16443547813) (lf 16443547813)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 123156845821996) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681671) (lf 138000521609230) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368015970476) (lf 91269531746326) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961448974183116652550) (lf 878288798419763216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 131955623329876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272597) (lf 16845684774) (lf 6510272597) (lf 6510272597)) (node (lf 112434676557187076642734132) (lf 1099005864239333480) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159239) (lf 1116982328389730334) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 1130538762775740532) (lf 1826975) (lf 1826975)) (lf 136905708437736)) (node (node (lf 56628540203047) (lf 9371657637358869921808) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 9298239982621621616704) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 7231862345302922264590) (lf 15638257831) (lf 15638257831)) (lf 3490065)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 8855256889685120040976) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 9372081032898448162936) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 891790796243009550) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1188989885118226436) (lf 3195235) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069563076752) (lf 137998641856532) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194287) (lf 891809494249029668) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940489) (lf 13087653934) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 7084324430306089467934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778267) (lf 138001863180344) (lf 778267) (lf 778267)) (node (lf 9150688575524852891828) (lf 8781541999571487998020) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302559) (lf 900819991971561526) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 7379562416274619760686) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 9127264264) (lf 1990887) (lf 1990887)) (lf 1139548161054703836))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 9150539902853831098384) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 10402988040) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 129751902421006) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 138550679928886) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470319253) (lf 1130531059885998102) (lf 134704470319253) (lf 134704470319253)) (node (lf 16175194349) (lf 11812519974) (lf 16175194349) (lf 16175194349))) (node (node (lf 1243039680132456466) (lf 13691805772) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1007677) (lf 7527136360068471586846) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1130533261996294212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440087) (lf 129757942218856) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843345) (lf 1144024269602144328) (lf 1843345) (lf 1843345)) (node (lf 12953559217) (lf 8265060178308352278580) (lf 12953559217) (lf 12953559217)) (node (lf 7315693605) (lf 882802293383659532) (lf 7315693605) (lf 7315693605)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 131951999451166) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 1107970729880502284) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091621) (lf 8560181044298291658772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 136352864600136) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 91269867438118) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 127555160834104) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (node (lf 1400987) (lf 9371954882630858309662) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1130537662458789992) (lf 8523620447) (lf 8523620447)) (lf 2039929)) (node (node (lf 88255274414894044026257412) (lf 105562780467216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 9371909859828724056118) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 9076464695083194810382) (lf 7986815079) (lf 7986815079)) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 139649520484396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040648847) (lf 1130511268139532302) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574827) (lf 1107982275423682582) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96216999387271) (lf 900799095143424016) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508531) (lf 123159664394326) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120967255) (lf 107763951951940) (lf 8120967255) (lf 8120967255)) (node (lf 139104664576213) (lf 15973351534) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 810742501865848876) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 9298059827641410191404) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 76974940848136) (lf 1843423) (lf 1843423)) (lf 16712122600)) (node (node (lf 10847144912192639614982) (lf 7527046280379342618640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430052551) (lf 9298276015816687157320) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 7231871352502177021966) (lf 16577781959) (lf 16577781959)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 9150449830861283524624) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490512009) (lf 1130494775062216712) (lf 13490512009) (lf 13490512009)) (node (lf 15638241481) (lf 7305793436785970806798) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731907717) (lf 3211625) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 131953475846196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 7305793448880598712356) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187977) (lf 12215148598) (lf 1187977) (lf 1187977)) (node (lf 1107989974220062870) (lf 6715398556030482104350) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 129752774836280) (lf 1810635) (lf 1810635)) (node (lf 69827109511255) (lf 130855037943876) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960965571011592206) (lf 1116999922186387510) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 9298023799943902789678) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315)) (lf 9335178535360133824700))) (node (node (node (lf 2483200005) (lf 3277113) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 9372062961325334003728) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662957) (lf 792716007721582612) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 24740152582155) (lf 3342709) (lf 24740152582155) (lf 24740152582155)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 10403102742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194289) (lf 107763280150566) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295408787) (lf 14228676692) (lf 14295408787) (lf 14295408787)) (node (lf 1564861) (lf 9371810767442782191646) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 13154345028) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421687) (lf 134156257230956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 1008923977362178134) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9298167918430513791028) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 9395699724) (lf 15906709733) (lf 15906709733)) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 698139315632504846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 108861583835156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 117661435084876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1130512369261789222) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 891820490170613828) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 16644595832) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 6715398563727063498796) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 1071986464089030764) (lf 8523603999) (lf 8523603999)) (lf 66528440295481)) (node (node (lf 12148056197) (lf 117657408552976) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 9150485886046581620800) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 675618013189423118) (lf 7449927751) (lf 7449927751)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 109962840309806) (lf 97318524510375) (lf 97318524510375)) (node (lf 1974477) (lf 1062934733740933134) (lf 1974477) (lf 1974477)) (node (lf 69826438291503) (lf 7305793441184017317910) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671480967) (lf 1080971122617221136) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 139652339056726) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120868937) (lf 138004279984232) (lf 8120868937) (lf 8120868937)) (node (lf 139104933028053) (lf 13153894456) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237141) (lf 918841537910636588) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 9298113870836938735660) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 6124994647185017716744) (lf 942181) (lf 942181)) (lf 2072827)) (node (node (lf 12282290311) (lf 9297933711458680799248) (lf 12282290311) (lf 12282290311)) (node (lf 8486466154191170060422) (lf 8855401037858544992332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8781397854696597929998) (lf 1908841) (lf 1908841)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 8855220860888101011472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 9150666041026793046100) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860044872) (lf 891809492772634638) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 40133315338247) (lf 3375457) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403519221927) (lf 131953073193006) (lf 131403519221927) (lf 131403519221927)) (node (lf 1974497) (lf 698140415546802196) (lf 1974497) (lf 1974497)) (node (lf 16175194347) (lf 9076689879462610255894) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 10603749406) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 136355548954736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272712) (lf 138005085290612) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139104664461525) (lf 15570108472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 9372080991117006307372) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14020088513050675347548))) (node (node (node (lf 1597579) (lf 3457325) (lf 1597579) (lf 1597579)) (node (lf 127555161325704) (lf 9150485859658302554128) (lf 127555161325704) (lf 127555161325704)) (node (lf 15638012041) (lf 1130512367248523272) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 8707754993589701623822) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490069641) (lf 3162479) (lf 13490069641) (lf 13490069641)) (node (lf 12953460911) (lf 109963377180726) (lf 12953460911) (lf 12953460911)) (node (lf 5704933445) (lf 738675561106538518) (lf 5704933445) (lf 5704933445)) (node (lf 1974385) (lf 108862657576996) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 9150368773764572102686) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056415) (lf 138005219033144) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 127556637229126) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12819095703) (lf 918844288233209928) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702584) (lf 8855446057362144362542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069)) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 96766419492876) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 891809493175287828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217674757) (lf 3187075) (lf 42334217674757) (lf 42334217674757)) (node (lf 16308936883) (lf 138551351017536) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 9076689888258703278118) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117110136283269) (lf 15033172003) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 7822338308443889827870) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1130534361642156102) (lf 16980386013) (lf 16980386013)) (lf 135805189939383)) (node (node (lf 1466531) (lf 1144050655733727352) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 9298059833138968330294) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1630351) (lf 747682759824424974) (lf 1630351) (lf 1630351)) (node (lf 9298240007368016167116) (lf 90170020102166) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 17043571204107) (lf 9664225296) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098981675319574692) (lf 139651667968076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108003719927611542) (lf 1130537658029604902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329169461) (lf 1098987172541661254) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546503) (lf 17047249022) (lf 10671546503) (lf 10671546503)) (node (lf 8389107765) (lf 7084369473998944649260) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 16846258284) (lf 17114587351) (lf 17114587351)) (lf 8121032761)) (node (node (lf 8412526040113556504708) (lf 139647641436176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 9150539929242110165056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 8781325797102559870990) (lf 16040927463) (lf 16040927463)) (lf 3375377)))) (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 11879637129) (lf 7379517363785671557136) (lf 11879637129) (lf 11879637129)) (node (lf 4899512329) (lf 9372081019704308629600) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 1107982274886811662) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 100067638165556) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758963857) (lf 96767426330644) (lf 13758963857) (lf 13758963857)) (node (lf 132507192058031) (lf 7305658340891777351716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731956877) (lf 11677319203) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 139654620758136) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 1441915) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 16375513144) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 8264961095818015064110) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 882802293115224072) (lf 1876163) (lf 1876163)) (lf 114852565098911132447113276))) (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 7181017131) (lf 9298077826646756917264) (lf 7181017131) (lf 7181017131)) (node (lf 1679563) (lf 1130534357481406472) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 8707908115977032499214) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 12953460909) (lf 123157516910646) (lf 12953460909) (lf 12953460909)) (node (lf 7852433429) (lf 137998776074262) (lf 7852433429) (lf 7852433429)) (node (lf 202317723713640) (lf 96768163774502) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 9297978755151535980574) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1130512371275055172) (lf 1728667) (lf 1728667)) (node (lf 140204444672231) (lf 135253218738246) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1843359) (lf 1117002669690388552) (lf 1843359) (lf 1843359)) (node (lf 175926223028280) (lf 8265006135112823734324) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149)) (lf 1148555360443547838))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 116558836432926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906480325) (lf 1062934733606715404) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639757) (lf 9932570644) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 117661166649416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003799) (lf 16845668388) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896691) (lf 134151559610406) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 16107044899) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 9150539910550412492830) (lf 1466539) (lf 1466539)) (node (lf 1135030266232471756) (lf 1062977065811017832) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9150697582724241866934)) (node (node (lf 10773132750418740527108) (lf 95667175669776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 9150539923744552026166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 792714907807285262) (lf 15369543845) (lf 15369543845)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3375437) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 131952938975276) (lf 61026049810447) (lf 61026049810447)) (node (lf 13624729743) (lf 85221681070094) (lf 13624729743) (lf 13624729743)) (node (lf 9298226494919463764140) (lf 96767090032662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961448981879765196806) (lf 774708755769425936) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1098981675319459988) (lf 136353669906516) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5839167561) (lf 11811618843) (lf 5839167561) (lf 5839167561)) (node (lf 139104933028083) (lf 1108013063494090856) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 1144003926154002462) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 7822284272944942678060) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 16375832692) (lf 17114587295) (lf 17114587295)) (lf 136905708437736)) (node (node (lf 10846928735012479320070) (lf 6641602564839673528336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736542807803314182) (lf 9150548940839411433544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 7305649321597894688782) (lf 16577847527) (lf 16577847527)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 15637815461) (lf 9371765723749927010320) (lf 15637815461) (lf 15637815461)) (node (lf 128106595147973) (lf 129752774959212) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 1044913185855307790) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731907719) (lf 3228003) (lf 9731907719) (lf 9731907719)) (node (lf 8781442908838841073806) (lf 116560312827956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 1130511268542185492) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 11812503588) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731940489) (lf 12080021539) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161190) (lf 7527046288075924013086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 138001997414456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298262528114529304756) (lf 108864805060676) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 34636696838159) (lf 900827140072210486) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292335) (lf 7527136368864564609070) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 8707745983091911983112) (lf 1892547) (lf 1892547)) (lf 1139548161054703804))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 9150666003643397701648) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 9127813128) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 9076870019049658892302) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3539313) (lf 13624270987) (lf 13624270987)) (node (lf 16174817457) (lf 139650191573046) (lf 16174817457) (lf 16174817457)) (node (lf 134705007206597) (lf 1062934734277804054) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107185) (lf 891803990382542886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981059645083369476) (lf 14227767331) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516139) (lf 8855301933377975222302) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 1130534361507938372) (lf 1810525) (lf 1810525)) (node (lf 136905775440055) (lf 134155988795496) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843393) (lf 1080976073842098252) (lf 1843393) (lf 1843393)) (node (lf 106115624304816) (lf 9150539922645040398388) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 1044931879969292300) (lf 7852564549) (lf 7852564549)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 136350046027806) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 1130538755796418572) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823917) (lf 8781541973183208931348) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 138551887888456) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 137999849816102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 134152230699064) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256632915856606773254) (lf 16643981347) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056363) (lf 9150666011339979096094) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1130538761970434152) (lf 6510338079) (lf 6510338079)) (lf 66528440393833)) (node (node (lf 12148121765) (lf 109960827043856) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 6051207674188580175886) (lf 7047274567) (lf 7047274567)) (lf 3260681))) (node (node (node (lf 10134610055) (lf 3539277) (lf 10134610055) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 98967723868206) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1071978770662473870) (lf 1130512367651176462) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856929839) (lf 11812388886) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745239183) (lf 900809545336029200) (lf 11745239183) (lf 11745239183)) (node (lf 34638441930791) (lf 131955757547606) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120885321) (lf 138001864065092) (lf 8120885321) (lf 8120885321)) (node (lf 139104664576181) (lf 16376004724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 864785697394393132) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 9371846803936382615596) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843421) (lf 78074452492296) (lf 1843421) (lf 1843421)) (lf 16712106216)) (node (node (lf 12282355879) (lf 7822194185559232315408) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 9372062992111659581512) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 7305658328797149446158) (lf 16577781927) (lf 16577781927)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 127555161342116) (lf 9298023783451228373008) (lf 127555161342116) (lf 127555161342116)) (node (lf 128106595147913) (lf 96767426232328) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 8560172033800502018062) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731907717) (lf 3260777) (lf 9731907717) (lf 9731907717)) (node (lf 11879702701) (lf 136351522422836) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 1130537656821645332) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 107763145932836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1450129) (lf 12214362166) (lf 1450129) (lf 1450129)) (node (lf 9076653868811560468630) (lf 7822203200455068467230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 138004547862584) (lf 2056413) (lf 2056413)) (node (lf 69827109511223) (lf 134153572876356) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551960982613777399830) (lf 1144014371850010678) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 9371810776238875213870) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283)) (lf 2089087))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 15771984011) (lf 9372080975723843518480) (lf 15771984011) (lf 15771984011)) (node (lf 51132458639373) (lf 738675560435449868) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 7305649324896429572116) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42332338626571) (lf 3252619) (lf 42332338626571) (lf 42332338626571)) (node (lf 3691421747) (lf 117660629778496) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 16845553686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175177961) (lf 8560181054193896308774) (lf 16175177961) (lf 16175177961))) (node (node (lf 117110136283283) (lf 14362001443) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 7896107270340352737310) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 16845930564) (lf 6241820749) (lf 6241820749)) (node (lf 135805995245751) (lf 135255768875116) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 352291) (lf 1117010368419266646) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9371810780636921724982) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663175) (lf 1130484879860072462) (lf 1663175) (lf 1663175)) (node (lf 139104127590605) (lf 8707908119275567382548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 123158993305676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1130531060959739942) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 1044942877501489220) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256777044239291965446) (lf 16912769148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575925) (lf 7084360466799689891884) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1130534364192292972) (lf 15101321431) (lf 15101321431)) (lf 8121147449)) (node (node (lf 15369412773) (lf 123154966773776) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 9371846814931498893376) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 7231799294908138962958) (lf 7449927719) (lf 7449927719)) (lf 3195149))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 112161863598126) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679505) (lf 1130533258372415502) (lf 1679505) (lf 1679505)) (node (lf 110621361578709332567834670) (lf 107762206408726) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 131956428636256) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967241) (lf 129754184507500) (lf 8120967241) (lf 8120967241)) (node (lf 139104933028021) (lf 1044943972181000248) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659209) (lf 1080971124496269356) (lf 10134659209) (lf 10134659209)) (node (lf 4362592287) (lf 9371900847131911159852) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 7305586267904576503816) (lf 827427) (lf 827427)) (lf 2089211)) (node (node (lf 15503646887) (lf 9371720687753653223440) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9150666036628746534988) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 9002758783581515202574) (lf 66528037642313) (lf 66528037642313)) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 155655) (lf 155655)) (node (lf 11879637157) (lf 7527082309176361648144) (lf 11879637157) (lf 11879637157)) (node (lf 4899528713) (lf 9298239993616737894484) (lf 4899528713) (lf 4899528713)) (node (lf 13282196226605860028488) (lf 1044931880103510030) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 40133315338245) (lf 3408225) (lf 40133315338245) (lf 40133315338245)) (node (lf 105015240155279) (lf 136351119769646) (lf 105015240155279) (lf 105015240155279)) (node (lf 1843345) (lf 1130493676355878932) (lf 1843345) (lf 1843345)) (node (lf 132507192090799) (lf 108861718052886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 149534722342924) (lf 13087522846) (lf 149534722342924) (lf 149534722342924)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 138005219508342) (lf 778333) (lf 778333)) (node (lf 139104664461493) (lf 15838576696) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 1116988376039227438) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 7084369475098456277038) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 7305658325498614562824) (lf 1892581) (lf 1892581)) (lf 14020088513050675347516))) (node (node (node (lf 1335443) (lf 3522861) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7822338300747308433424) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 1130531058946473992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 8781541969884674048014) (lf 7449976939) (lf 7449976939))) (node (node (lf 1646729) (lf 3211631) (lf 1646729) (lf 1646729)) (node (lf 11879702673) (lf 112162400469046) (lf 11879702673) (lf 11879702673)) (node (lf 6241820741) (lf 1130494776001740822) (lf 6241820741) (lf 6241820741)) (node (lf 62129856946281) (lf 8707908128071660404772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 13422362659) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262908980) (lf 9371729702649489375262) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1826971) (lf 458779) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 129755660517446) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8191210140077751713934) (lf 954873085252239432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 9371954891426951331886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 135249057988616) (lf 7315726437) (lf 7315726437)) (lf 115457101795695841518534718))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 105563719991326) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12249124504285601103884) (lf 76969572261900) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016382146554406048989228) (lf 1098975076034707476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 139650862661696) (lf 12282388627) (lf 12282388627)) (node (lf 7986667591) (lf 1062939682415673380) (lf 7986667591) (lf 7986667591)) (node (lf 1990771) (lf 108862791794726) (lf 1990771) (lf 1990771))) (node (node (lf 954862087049461892) (lf 15033720928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 8855355976573503766558) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 1130538759688732742) (lf 14832804045) (lf 14832804045)) (lf 9372063017957968363734)) (node (node (lf 1351717) (lf 1144050657881211000) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9371846809433940754486) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 134149814779916) (lf 15906676901) (lf 15906676901)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 1826959) (lf 1130494775464869902) (lf 1826959) (lf 1826959)) (node (lf 9298240007368016167084) (lf 792724803948953622) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603766799) (lf 13087408144) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675319574676) (lf 117661971955796) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553853078) (lf 1130538757541249062) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187077582258228) (lf 1107994371796418630) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282224791) (lf 774708756708950046) (lf 12282224791) (lf 12282224791)) (node (lf 8389107757) (lf 7822239236948668891180) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1130538762373087342) (lf 14967038111) (lf 14967038111)) (lf 13872496543863466164280)) (node (node (lf 1368103) (lf 7084261372214724771856) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9150548936441364922432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 82472901722126) (lf 16577798375) (lf 16577798375)) (lf 3408145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 7822239221555506102288) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 9298276037806919712880) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 11812323342) (lf 16712016103) (lf 16712016103))) (node (node (lf 1188989884648439812) (lf 3539297) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 105565196386356) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079629) (lf 138000521658388) (lf 16175079629) (lf 16175079629)) (node (lf 17114734831) (lf 91270471270436) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 11678277678) (lf 11879456911) (lf 11879456911)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 2056368) (lf 778315) (lf 778315)) (node (lf 9298276040563618513076) (lf 16509747256) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269907) (lf 1116991674574110772) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 9150404811357684154414) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1044931879700856840) (lf 1876131) (lf 1876131)) (lf 139104664527069))) (node (node (node (lf 872488965) (lf 3506479) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 9371864802941729341456) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 1130538755527983112) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 9076842997451894620174) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 11879686289) (lf 131953610063926) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319301) (lf 1130511268676403222) (lf 134704470319301) (lf 134704470319301)) (node (lf 202317723697256) (lf 891809494383247398) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 46732801122323) (lf 13691543628) (lf 46732801122323) (lf 46732801122323)) (node (lf 499755) (lf 9371765731446508404766) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 1130531062973005892) (lf 2056395) (lf 2056395)) (node (lf 140204444672215) (lf 8781713156148537688168) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15101075615) (lf 1135017068199903304) (lf 15101075615) (lf 15101075615)) (node (lf 175926223011896) (lf 9298023803242437673012) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852630117) (lf 91268860657676) (lf 7852630117) (lf 7852630117)) (lf 1148555359906676926))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 117658348077086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758931085) (lf 1130533258238197772) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639725) (lf 7305793440084505690132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 96768164585510) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 107763951239224) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832446984211) (lf 16107462768) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466523) (lf 9371900839435329765406) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (lf 9372063017957162926262)) (node (node (lf 10773348923200854310916) (lf 98965710602256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 8855401025763917086774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 7231790287708884205582) (lf 1892455) (lf 1892455)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 136350985551916) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 137998239203342) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 882802294054748182) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387275) (lf 878297594512916496) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 138552693194836) (lf 1499191) (lf 1499191)) (node (lf 8120885333) (lf 11812167736) (lf 8120885333) (lf 8120885333)) (node (lf 136905641320661) (lf 15570698344) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429905047) (lf 783720904101576748) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 16846323828) (lf 1843297) (lf 1843297)) (lf 16712122612)) (node (node (lf 10847144912193109418018) (lf 6715389541134645952528) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 9371954905720602493000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 792724803412082702) (lf 16040911047) (lf 16040911047)) (lf 3358995)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 7527136352371890192400) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 1130481580922486792) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 1107963581578018830) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1122439) (lf 3309923) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715651726) (lf 117659824472116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 1130512368053829652) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 891802890870915108) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187981) (lf 12080930868) (lf 1187981) (lf 1187981)) (node (lf 1107989974220161174) (lf 8855211861385427648542) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 127553751547960) (lf 1827037) (lf 1827037)) (node (lf 9298276040562678857908) (lf 127556503011396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882882575) (lf 963877534855512118) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292319) (lf 7822284274044454305838) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 107761266884616) (lf 1892515) (lf 1892515)) (lf 1139548161054572732))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 9298239956233342550032) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 16845438984) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 134149948997646) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 109964048269376) (lf 16174686353) (lf 16174686353)) (node (lf 121510330671253) (lf 1130537656955863062) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194345) (lf 11140530214) (lf 16175194345) (lf 16175194345))) (node (node (lf 1243039680132456452) (lf 14228414548) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 417835) (lf 9150449838557864919070) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1130538759554515012) (lf 6510321749) (lf 6510321749)) (node (lf 136905775308983) (lf 135255500439656) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 123158188507280) (lf 1135019269370642508) (lf 123158188507280) (lf 123158188507280)) (node (lf 565315) (lf 8265105214304626065460) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1062946278478807052) (lf 7852564517) (lf 7852564517)) (lf 3195139))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 138549069316126) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 10403020812) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 9002902902068126203924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 139651399532616) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 1130511269750145062) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 135251742343224) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777031044682629126) (lf 16644333688) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056347) (lf 9298239963929923944478) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 15570526312) (lf 8523604055) (lf 8523604055)) (lf 8121147509)) (node (node (lf 11611185285) (lf 112159850332176) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 9371954895824997842998) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 6124994650483552600078) (lf 7047274535) (lf 7047274535)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 100067235512366) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679561) (lf 1044920335231418382) (lf 1679561) (lf 1679561)) (node (lf 69826572574767) (lf 891795194289520662) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671480971) (lf 900827137522073616) (lf 10671480971) (lf 10671480971)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 108863463579718) (lf 6510256201) (lf 6510256201)) (node (lf 134706483601589) (lf 16510222454) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 900827139401121836) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 8707529810309797806088) (lf 843877) (lf 843877)) (lf 1024123)) (node (node (lf 11745419399) (lf 8855211853688846254096) (lf 11745419399) (lf 11745419399)) (node (lf 14430036103) (lf 8855392030659290234956) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 8560036925811680657422) (lf 15503777959) (lf 15503777959)) (lf 3162391)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 1044931881714614408) (lf 9371810759746200797200) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638012101) (lf 138000521560072) (lf 15638012101) (lf 15638012101)) (node (lf 16712081641) (lf 8781532962685419290638) (lf 16712081641) (lf 16712081641))) (node (node (lf 1122437) (lf 3309929) (lf 1122437) (lf 1122437)) (node (lf 106114751783085) (lf 138550545711156) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1130538756333289492) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 8560181053094384680996) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 7895990176750040891422) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 138004682096696) (lf 1810587) (lf 1810587)) (node (lf 66528440148023) (lf 135253084520516) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960982613777399822) (lf 1144021519950659638) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 9371846805035894243374) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 9003074032256896827400) (lf 1990851) (lf 1990851)) (lf 14093884496544902529118))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 94568603549726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 747682759690207244) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 7305658332095684329492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217674763) (lf 3277175) (lf 42334217674763) (lf 42334217674763)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364884) (lf 747687708499165220) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856689) (lf 8707755006783841157158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925125) (lf 14362632278) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 8855337962174994251806) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 1130531063107223622) (lf 8389369941) (lf 8389369941)) (node (lf 140204310323415) (lf 135256305746036) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 1117015863829921888) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 7896107283534492270646) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 108861046964236) (lf 15638241477) (lf 15638241477)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663119) (lf 698140415144149006) (lf 1663119) (lf 1663119)) (node (lf 139104127590573) (lf 127553281785876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573461) (lf 131955086458956) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 1062940781927301158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867093) (lf 13154779204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546515) (lf 16912449603) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 7822230229749414133804) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1099008061853302892) (lf 1843423) (lf 1843423)) (lf 8121131113)) (node (node (lf 99517413499013) (lf 131951059927056) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 7822338327135587500096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 7305586271203111387150) (lf 7986798663) (lf 7986798663)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 116559910174766) (lf 131403519221931) (lf 131403519221931)) (node (lf 1843401) (lf 1130538755930636302) (lf 1843401) (lf 1843401)) (node (lf 13503521126143666995246) (lf 8560181045397803286550) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745353871) (lf 1144003925214478352) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258023) (lf 136354475212896) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054145634376) (lf 138004548419692) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905641205973) (lf 1071965570347876408) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237129) (lf 1135014320024813612) (lf 1237129) (lf 1237129)) (node (lf 8523358271) (lf 9371909854331165917228) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 8707538817509052563464) (lf 942183) (lf 942183)) (lf 2056435)) (node (node (lf 15503515783) (lf 6715398548333900709904) (lf 15503515783) (lf 15503515783)) (node (lf 4899528773) (lf 9298239989218691383372) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860044900) (lf 9076545759876487626766) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p33130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0c73f8e631c7a39da771c2ef000a3b4402d805d00b2015c7d68dd788ca375a768c0850206017402f805702f63b447718f9503460404010802308d205e42628fc91d8d3eae255800700023eaa7e4c057000e000410285f50bd6081c7e48efd1ca63c8c74f84ab0eba0b4c7c9c1351f26140a7e4c009000216ac3fd8f291d42395477f875b05a612ac28181d11f4b21e474bc8c710111fee3fd8e971e021d644084e3d8eb620423fdc7650ff620442558e3c9f2b021402e805f00b2015c6fa8dd11c26070410284ab0be217ac71387fb1c453b8e042810300ba016402b83c11f5a1174232846308c2319c6328dcb1be237ec25587fb1bee1b0c20c8f949da3017402f805900ae3e3c7028eaf1c8a3b4423481c1040a12ac77185eb0ff63b827c7cfad0af311946f74005800a021402d805d00be01642bc8e091f4a11942318dd71bca083c1038de11baa376c3b288118ba216ac00480011f1e180c06188a1039e1f163e288109c1305ec2bc80b91c123f147e4805d00be3b1a7e4c08500be016414282831c4e374470984ab0ff6083c7114fc582f60f1c042810300ba0164041805707821174232846308c23e9c6f88dcb18ce37ec63284ab0ff637dc3618f958bd20fec26284dd09aa37fc299875d0aea3e5421c84929f4f0f040e0827b0bee0fec103816300aa00ac720c191016d38260bd8579078e02e402e805f00b2020c7d3818d01fe057c7048e41084d38261e3808500ba016404180570782117423184191c123eee0e0827b016e081c02a802a9f4f11fc749c103036d38266f88dcb1bee37ec703c4ab0ff50a06140827b06b115e602d805f00b21f2c0bd808500ba017c02c800b000e00042bc87f31c0a3abc7688e4508d212ac77187fb1dc2082c74985b905a63e9c1e747fb801600042d585d10eca3eea3f9c0850206017402c805707821174232846118d631a46f78e011b9a17dc25583fb098a137426a8e0d0a661d742ba8f95087210fc2498e090fe61af4703457982f6021402f80591c1615e43fd4e0b801600042328463083238046e68e071c161d9425585ab0ba23eee3018f8d079d3eae2818879118e1fc40984fa59bbe0a0c7344e41841e37d242cc8ab10f515e6061857890070b5c5da47f38b56002c0038001079e215c42d87b90f7e21e43f9850302621d9472047fb8016001c00088031c891f7e0eb802a8f7b11947e245b19f761fea253c671052d00167d281ab1f56021400284a7087210fc152838f0b621ef453145b180b216c23dec38f087b0dac1da4005836a3e940d58fab010a016c02c8005087210fc21e87bd159e29242aa818703321f3e3fd87cf0fb722142b847bd80b20a941c785b1810615e4240841908ca118c7048297047608cc11285c70cd115e61e3805b00ba017c0418009000e00047388eaf02f6391421384ab0262082c3f98e930f7e16e440681ce800b016402d8fab03560a947d280850172002c002800101921f6c3ef87b50f7a229442c83cd0aee15e42d585b11f92298c5648a4906d6061c0cc8f7d0ff6196c3e78ad1115a1aba7e4c05900be0a941338fc90d421a0470584651dc53e960d58fab010a030c2538fca8f9739c42328dd8894f1de402c805b036a1f2c52484a7159d1f2e0da87ca900712ac0988fa507951f2e3bc805b00b211dc56e8a4b094f154c0c381990ff6200c3e787cb110a237c2b887a3094e1c743918f949f970e3c7e58faf15ad3f3629d8ad49f973f243508569071e3f1a7e4c47715c93f1e3be87ae9f8b118c14b4ddd850637727e1c77d040a17c42fa87b09f6707041024fab87060de47d58fb31f8306b45234fb39f56040c7d981b69f7f08cc7e04fb386f20e047d58a79010a0e141bc8fab1f660ddc7df4fc1853a0a5a7dfcac714c208cc14e86a11f7b03fc14b4fb381863eca7ddc8d711093ec609d814100553eae1c183811f560e0c1c28fb106ee3eba7dcc233052d3ede2a384bc9f6b3e742b84fb3957211dc55b4fb1835629627d7c77d0ad21a843d74fad838217dc1024fab835629027d4c8bd0fbd3e3e2e88f8e9f4f04d47d2c85b1f4722ac3f948a3917a228a7c9cf930fe13e863bd87989f3f231c42b487791ae21da411c8cd10453e7646588869f333e6452c4f9b854a0ed27ccc1ab158d3e5e42e8883101d3e5600580010796140c42b8f93918e21e27c8c6230ee51eae3be87aa9f1f002c00085ab079a180c7c6c857118e226a5c9c37f07122e4a7c5c6e106ca1e2246ac8d50d553e2611982929f0f179c3124f858bda1d2246ac8d511ae22b2458c6ab0f931f244584f839e9223227c0c31d069a0a6a7bfc1c3038a0d627bec23304c13dee3bd83730cc61e6a7b3c3791ecd3de67b583a69eef213c08387eb8f961faa7bac1d506de096a7b9c8491063233441848f787860f1429948f591ee23d40154f539ea61aba7b8c2c11ed93dbe1b08ad49edb08cc1b783589ed7232c4244f6986de07541314f67857a0c227b2c5c907c93d8e4038f61918a204a7afc0b9020d3d767a183ac9eb72384428c3a70f9b1f34428482d916620b2414c8d710513d6624b84be9eaf076c1104f558d561e2c7a9c8af119723344654f51908e3d3e46b87fa9e9b237c7a5c88d10053d2646b88d49e8f0dbc12e4f4587563d0e46a88d7108d0ebe0b3874c875b0ebc19683ac9e83061c2aa837d0339) (ReplayFast.packedGroup 6 0x40c02f805703461fcc43d84db05060404234845f08ce00840c8817b02f20c44187830d041e19f47948f211a8a3bfc3ad84d68cfb083c3fd8d15192e19f469f47fb841e135c45287590eba3bf233eced1040e331226bc103001200041ac83b309ae083c10387fb1e523c847508e550cfa3bfa3fdc8a51e4a3c0c2ec8773001200043fd8ea50b5a180c44d87b91012074416782d505a6395c72785c90d9e12bc38948a59e0239647918ed1040e3a8a43dc0b7010a017c26d8103050611a426281c102f605bc7e48e9a8fe702cc145810089b702dc02f8ee885030b241ac40b7816e017402c805708ca37c4140875d0eca37fc6fb84dd0af10a0605b805900ba11940bd8dcb000a021402b84db0af20a023d8c7030ee115e61e084190bd20fea140c05900ba118c6fd846108ba37c46328c670782020c6fb82211c0e37cc20980530b9a38f43da844b094614cc14084af05ae37f226dc0b700b20174232817b1b9615e404281030106131426d8fab1be6117463744d789ae14ca2bcc0b700ba01642bc468186c20eaa33ec5d31dc5140e74b8838850f1efc43d85028503001c0008df9064d02de2fb808500b2015c1438465016e0a047d6820f040e0f0402b817b02de0fec23184131c3e384470e8deb1da2373a140c0b702060a1c02c80570cfa0c3423285f7078205bc0b383fb08fe104c6398c7105020ecc0db467d850e015c05b8103000a021405c805901063eec55240b7850e11942fb81c10782015c34083fb08ba118c23b84190f623eb41888207078e021405c80590106015c0bd81610fe6015433e802b032202dc11a877311232b840618a6e8fe738bc70b8e351c0e374a3d8c287054a3822340c2870172015c340816f1f591a061f98fc48cfb1d743ac8e1489ab1df43d842878bee0f04002808502060164041805708ca31ac63482871c06104c1fd845d08c2137426a8e0d0a66112c7ca8e3d02de38043ae82250c3e2f0a143c059010a17dc1e08057050e0fec0bd8e0a850f0fcc0bd87f2801722ac41d400585de021405c805b00ba017c02c805700120004002800b050e377c73d8e711cd20a0c0e082050b0e16442e785f50bd6081c7428e7f1cc639dc2d6875b0c06226c3dc8809039e09041228f131d010a1e17780850206016c02e80591bae06961e0805b00be016402b81c10bee3eb40d2841307f61174232846308c21f2c6308c5f1bca09ec1078207055202dc6f08dd51bb63e54299849f0056014433e82d31b9106966ee8e6e8017069400282ef0206017402f805900ae386c75c8cd91d5e37d466d83bf0346002c080845f08ce05ec00980211c7e05e414386c3083e16fc7ca8f92850f131402e805f00b237d4233845f19b6336404182870a66125c34087b5877e3e3a143c05d00be3ad475e8765077e020c225828707ce1a062e68220850f021402e805f094612d463b82d71d85002e02e805f034a386c75780591bea09f414381a319b63364177810300ae117c233800b02f2049c09483590a660ecc26bc575036d002e0d2805d00be016470d8df5000a3ae475780f908ce117c1448ec104ce0efc66d8cd9010a040c02b800b001200040bd81631c7e3ad47e78e8d05a619f475e86c3083e16fc7ca853309ae125c76283df0bb2113475f8627048a16cc0e788070f6a224445285850e421a027e7c3bf037e014c0154f9387ca3a0e24b85329c37069400282ef010a040c02f805900ae002400081c11d0608142c385910b9e17d42f58e9b1c3638147148e23040e37b470985ad0eb6180c44d87b91012073c12082451c4a3c4e2268ef98d8219a274dc1c100ae08142f585f10bea068c080846702f6004c010817909be125c7c98f131db63c447278ef9040e3b4474d4f938b2a161c7c7c3e708ee0f92741c1a500be01647418e05050a389c02f80591ba305ec6e88e13010a017c02c820f040e388c6f68ed185a619f2741c05f034a0a0c7744df9826a1fc441c467d801200042e887650b5a3b420d2c005010a017402c808300ae19f41778fad02063e3c2328df318ce3194230846308ba104c1e082ef1be231bc1fd85930be617a46ff875d1bf214cc09484a1095e05e43b881a517da1ec43918bf49bf3112c71e822098df104c6328c6707821354299844b1f2a38f436182208cfb31bc002867c88af171422b83de8cfb099c1e082ef010a040c02e805900ae15e42328df31be2104c22e846308c237ec74183fb0b0e17cc2f48dff1bee1d7433e8df9089a1b0424983e3035a00540bc4e838826319463384d50a660aa47ca4c798a8e14ca63bc00700023e4a3f8c8c70fe131be02b85f70782001408180591d060a0c154820f18de31dc63c8e1d08263e541fd8fa788ba118426a853298df015c2fb80b90206001474182a9050605ec1e08059010611742308fbb1f4e0fec7ca84d51f9e31bc63685329f9f1d9402c80b9020602140028e830bee015c0418fbb07820fec26e8fce9f771174152828302f60f0423f841318e23eec0af81b69f9f083c1f9877315a53f2e23c81b69f2b15d422584929dc716b41698ed18c06074474b889a9d0701642328e0e9c7b173402983e28cfb176400580090b4e1a9c313860311321ed444888a50b0a1c8433e485d91062172002c00505de021402d805d00be015c7688ee31ce239a40e082050bea17c42f582071d0a)) (q (ReplayFast.packedGroup 6 0x158c2714ea1876e16ac75044b787723fd2092c1250a6512c625b84b0a00306ec13781f0879f0edc1e74fff837607ca7ebc1bb0bae3f5a780c1bb1f7609bc7804ffd820a0232102c07b03820c441024ffb8b521d7c7124ff98062023a7fbc0f900553fd626483ee9fe702c42994ff18baa3b02709ce130fb13fbe350830c9f8b37b404744d989b23f12238c4710a65229e1e0807d09ba0fea449c67f0b0a229c46388929cab019c72a4fed8a8e12fa3dfc5530f7d3fae2168532917b0be440980928fc323143f048a9917a22a241ec8d7107a0ce23fcc7f911561f527f4c4ab007a04d213fc27f06b13b8e2648ee29fcf16ec31486b10cd13f963ec884510d20faa771c3b91dc53f8e1b882e29dc7178c7718fe185ee3c8a7efc0670bc23952261c7370631130626085190985177e03585de9fbb1cdc27243e5877e0f92771cee307dd3f6e294852309bd1fde46287f69fb301240a3457d8afa15dc7ebc2f703e53f5629484de8bbf177c77180929fa712b437440938376024a323c6270c8d3f461dc83031d023c8c771cee310cd3f2602e808e9f8b134c2994eed8ac614ca6efc7f91156377a430c05d1bf63bb44304fbb8bb60fb27d7c04901b5215e46388571d713eae39385a29f27017c2ef4dff83760174049c5e11bfd024631486688003024400080929f1f0edc01a83ce9ecb08ec1ac4ded9bda215a7aac2cf028d3ca601a8eb89e4706ec2f181f29e430ee40dd85e303e60fbc789c2ef098a1d32780c8671dc607c22efc3b90bbe131c1f74eff80a2060a450c8a110393ad675a808e9ddb23143e8808e9dc7220c40d4ed18b321a8a762c5a70c053b0e3018ec187da3afe6eb88989d730edc2da84a9079d3ad63ec884510d20fb21f5c3b907d5377e1dc886507d5139e1e084171bbd1396272852109cd3abe24b84e29d471b342e485a29d4312ac1e74e9b877e3d920adc05b02b6000c0474e8d806a023a72bc3031cad228642288a10bfd3a161dc83ef02ae38fc4324e818bbe133c1f74e7b9c4a017c73bc89f011e1f5e44187d6863717cc03983fa86330c641a2831a9b9f06e46e74e578376395a731c1bb05f207cc6f58604902f205c3f1c8bd0fc539660dd81f11be6023a72bc5d700ce07ca72ac1bb023e0bdc0f9815b1c9f206471fc8ab0ff10bb60ed814505d30bb419e82e89c6b061c3bc855307161e8c7a6819c9c5f158c1f984de975f05a42b384e296c315a434787a896bb0e747d747178e2e2ebc1b38b5c8e2f0d841ae835f16c11c4628e851707321eb2042c731010919be38b858b0e2119ae33785890cd51ebe1a1833b0f5d38a63bb8541018631bc322824d1c4f233c412c8b31049209e42988269c4b17543014e23845209da70fc5cd03c912c625885329c3b1b343874e1b872a0c4a70bc5870b121a8a70ac0c315b9384e42288a0839f06e401c8245039d3846057810081bb02bc06e474f8d9a1c4a3a5c74b0b261d3a461c1c1040b17d41024447871e111a421c8e10672214c4214835918620d2705c25d04ca08d406d4e098e921d1c18884e09c0f02bc06d4e058322036a45bc4990db1136e46388b689af135c26d4e03838608d40154de580be37926ffc2f903e537f600e85a29bf7178c1f6c3b907d937e640688b9915622e26fbc2c106b137d60e085f10b4537ce7b087d09be30d042994809901237b646387d29bd73d8444c4de587720fb40468de390c223143e84c9d9a420b4c64e4de18eee3d526efc04707c937762d1877f0da614ca460c37b074d1f1e3e388c09bb714ec3c243cd876e0f326ebc8c510c137560dc81ce8f0f1ddc3c347858eee1e126e9c77706ca1e1a6e8c77f0d9e14ca6e7c2d30b5a00ec0e84dcb8b56102c3014813864e204c46288369b931c243cb4cd982d2159c0d340e18ada0e7c3d740df81be004c0704cc58efa15943a187ac98ef0e4c3be87270f591a061bd868098e71c1437985a298df0d9c322878a98cb0d8429d8c618aa2317e2b888a587561426445888d109d111e119829f052d110e2218509088d21ee3bd85490df61e6a41dc5410c7a3d52408c3930f5d1e662a587988ff710cc3c085690d2a1ebc1a386328feb1dec3cb87990d9a170c2d147f385561b123e5c05107c11ee63e987b7801e1ee43db47c38efa1c9c3d685210db11efe2b887a50cfb3d2444244db9da61d7477644d78eca1d6476b430d873a13520d2c5bf07bd02de2d681ce800b02dc02d800500be3a1a042c3990f5500263e187f4800b02dc02d805d00b2375c00280b700b6016423284631bc9001605b805b00b20c34107800508ca135a002c30d034a081c10780b7000a0214081805b00b2002400084651bc237546ed85d10b5a180c44d889d0f721efc404883b039e0ca4120824507460ae43608de2834b0c3405b805b00b20a0c0d2820f09af37843b28dda834b0c3414181f5061a02dc04281030172016c02c81a5041e081c6f088111ba90c3605b805b00be01643e540b7816e017402f830d1d8d12d625784b50a650c3e2b781b6861b02dc02f805900ae07041868e0509ae389c14285f1041e081471183111c2638a42e9875b061d135e05b805f00b20c346e88e04861f017c02c8e05041e388c00280850206002400082071bda384c2d68603113622743dc87bf101220ec0e78329048209141d182b90d823892186c0b7010a) (ReplayFast.packedGroup 6 0x16163e08584a187195432585a2a12f155c84b50c186fe1e8a844c3650dca1e22457c8d50d56143c84488aea13b15141b9856107323e843d68fc70c9e4272850c373214142de06890b6a17f08cc15080f50d420e7414b50bd83aa0b8a85dc5eb0c4942e633b87a4a16f032c01550b5855e42ce0ea821aa1633de43c450af8e32052418c50ad9ed61e2a855c5450f2d21164228440a153050c25f50a783ce0c1a852c3830ab2054438f81a10612428e41a87fea1431514846509f8b920f8a84ec5ed0fe9426e24d812aa13303cc14850978e361e8a84ac1d505c9424e24b84e0a12301dc015508f8cee2352846c6591f41422e06a826091ab23543d2508990821112713ce270491421e1c587a31e9a067a842c34d04b9420e24b84baa1030d1c12e507f8a7e1b7c3c4507d8a1e111283dc645160d41e67c18788a0ef1c8c3d15075870a41ce38e87a2908b211446848cf919e21ac2224f01897e12ec0288f00a0e3052438c8316a0df07d4148506d8c8a3712734c0c301ce067c6c3c1071afb1fa44004d7b9cd235f403580691af535f67348d8700ce35f2734c05b00ba017c7344de380ba101c2f1808f1bc60fba7e0c41d1f813e5e82282d50a053ae601f90451f2e3ae2835c5e303e10a3e03b828ea0a3414404750698ac21eb2833c0351f8a3ae26f6c0311ff237b475050658bae1d946e55063907a20841265061885a0f8a82fc031081a40b282ec2d30399413e2e6904e901320240e8505b8da20b3282cc7d70111415e02683e0a0ab173402983e6a0a718c411f4ffd805e01647fe5051800a0002827c05307c93fee7fd81d0a04f09bc813504d88264122825c5bf083e412274dc0511d35412602688b288e316fc81e446d88da11c2822c2d52089411e2dc83cc811b17740178105011941162db81d0a087100c1f650418fb2023a81fc14305cd10be2178632a0530b0418b45038a060c9a7fdd029026937ce7fd87d0811b09bc0468df303e140f620a83e2a07700f416981d0a073019c17b8ffea06f0b041ca8316a06b145c271503382863d62818c16302553bb624b8eeca05f00fc2dc902d05a6217c3e281d0a05b12ac1e7502b868e0982143c4b709920a1c43250299f462032813c5d703e10f2e01e83ca851f0a3c2f88fb2896f01a425b50258dda168a811c2c105c5408616485b2a03f08ec2d1501d89720f9a761c5d50b563b0a80dc56b034d39662f183b900c606ec08f803d0f6e039472c43cb89560f2a80cc39906b1405e2a287929faf019c7eb50138a8612f2808c605200f22647fdcdd71bf53f862d5876503e53f4609e812a9f8716a43b0860281d715ac1cb81a6801f003c0754817808e1f8e2df83e281db205c076400f8fc6003a303c3e307c2172425f46058c0e15dc3024e9b89723a6a714c75b1c513f060398e7a9f7715b40d34f8b886239027c0c3951f013d9e2d58600902f205c0f64f218eea1b343b94f018b8a0f8a771c0eb102e07c2751c8691d0b20740f84e818bee0fea73dc5e907f5398e0358f209c1317d47044e5980d23a12714c5d71cc5372602e8e5898df102473d483b8eee20ea46bc5d7200d176e2ed8f00919b017445e48c780d63b8a462c3671c5122fe0e08fc291670efc80948ab880a3fea2bec0670af9225e1df8ea2912b01ac7e8488d87723a02445c06b1fc102de0dc80b691071ddc637487f8ef6372243ec1b51f8106660c38198833f061c0cf478d8eee1e320e9c1b903a507360dc81cc83a306e40e843cb876e0f2a1e8c3b707a121ce18f8f668343061c0d0419d830e06720cdc187033507b60dd81ec87df0ee41f741f1837607c20f7c1bb03dd1e863bc87a08f4f1de43d347a38ef21e8a3cfc7790f3d21c63bb8f8a8f131ddc3c443f187720fc23c5c7770f151e963bc87a490a7102c808480590a620123f6c8530fd921be446888a908b223443947d9908a1f62215c88308551f0644187c090cf220c433486b916621c23f4c8b30fd11fbe46687ee8f7723343dd4841919a21ba28ac8d70a29048646b81209067235c419483f915622fa3eec8c70fb91ece46287b28b0b225c2c2481f912a161228ac87d0a291fbe43f8514885721ac215433990820ce23ddc83f067108c640f823082431fbc090400f8f76003a3d9c7b3001d1f063e0800e9f2701947dd4f2380d63c8a18dc3c10635387e2038f92916f06fc70f45b38efe22da0e7c5b3039d2d863be8b609bf701ac6fd47af8ac21eba66cc18d19b11e663bd87988f970efc3e548118efa204222bc3bf08ad06961df81a48257063c09546d98efe1b6211fc1c3047d1ea63be87a88f5b1df43d641e5837e07921f0c3bf07c10f9e1df83e68c671e0431947978ef61e5a3cac77b0f291e4e3bd879287f70f041fd42cd838a0b32250c3c50941069e0c681a68f371dec3cd43e3877e0f8a1efc3bf07bd3fbe2b48fee914f17cc4534cc587323312070c77d01c13eb603f8fac9c7b0efc71e4f7b8a963dea80ac5d704c9404e22783e2a01b0d341a38314a00b125c26f4f8d82be00aa132c40b1f1907ce2eb81bb200a07ca12fc25f067e0992440c515067240344404ea188163a82808c03d1d41403e31486649ee30e547b8500d911a210240ec845103937ae6f58600a0171594186500987460caa7c6c03d1b963e3475050078eb6024c802cdeb0c05400e29484e89feb))) (q (q (ReplayFast.packedGroup 6 0x15c68d82f71fc208546a6458187da07b466385b9006a015c008818f011e1f4c7cf8e97079e40b40e884a31eaa32621f6c3ed081a30a21f6c1ed00e60ffc6a041ed83da35346808d310816160462681ed1a9a25c43f08d011a620a0c63d83ed103a30a21f6c3ed1a0234c428f852d008612f464c84ab15950a0e0c8818d05050fb66808d310fc216044b881ed1a9a06440c688f5050711940808d41050617542008cdf00d60fb247acd011a6207b46a6818f032231ec47a84011a820f042318ea3005523d66808d310fc216044b88c4d031e064447a81051852084c0c08d1b198e40bc64c4d0183da35340c78191077e34040158ea11d46118c6a0840512513a8e63d81c119be0d4c1a48d5b053609bc4874ea18b0225c43f08d0103da35340c8818f077e00ac0e08cdf0bae11946a0806b080a0fb2680c581189a1f840f68d4d008e30a46808d4108ca31ec208881c9a0307b46a68581189a1f844b885d50812017c1f68c7b103b04144ea43ed83220634080826705060fb47518cde8fc33b8c2c0c11703da353442a8d310b0200b40258049198e326475088551a62217c3e2881d1a3516060f68d4d0b0235042318d5b0ba20f0442a8d310b56063c0c880d9226600ac232824119be06fc63d8cc700c609bc01f87e08b0307b46a688551a6216ac0c885811a023f2c21c904101b209041288cc7208700fc823885f0f8a3752820cd0110aa34c42d5802d00820f34614885f00be41027e5c5d510aa34c42d5819101b6037c0168041009609046148cc700be37547e5880690ab013442a4d01881210046148d31008221562278e048b0307b46a69043089e34c42009043089e34c421c83e903da35341a983410a4e14b40c888551852010406c817f04ba32d42708d010b0121562d585d5006a21541e6504386a60d040c880db01be012c12e485580be21547e5cdd720853b8e08e897083db452c0f68cfd209634c401a818d023208546638d1b0b722074407885d1dc60ab482f8c9900923f2c7024ee3a09634c42dc81911dc6036240ec5b90322375481d82411932012406c41ed989a25c440e8d4108ca118c63d8d5b015644e4614810500b2083c0f68cde903b25c46268191031a083c66f806b0bc645346fd8869023a20743ec81f104ce040463d8ffd22954536203914b985244e610c8d0aa267063c0c881c100fe00aa771c04920be32623f0d1331ba916060c78191227107b613785dd1dc503a60dd87e11ec207c40f680e90b02052c3d951498ab6067a8a3c5a70c012096412884ca28b06340db5143880e231a8a0c4c91bc544fe2f183f0a27b178c72a513b8b1a163c0154c698b8a011c2108c68a27306fc022802aa26f1bb436c50878ab6421a89ac31f1a5144ce7b181f0a233013c88c5131828e060a828c02f20a144be02f83eea25b0b840a3512b8c5237d2680c4c9135133de2e28c6899e718a47e34cc18ba61d643014c8d83be096a634c44d07c5310e02f808e983b16443364979898e378a4b8c97119fa310c6468cf3008e30740298cc1005a25e42038cf708ca31a402c81051a0125e60238c1d00a633040168979039d32366218cfd12e214c428f852d078e10fc22d912b048a33040278c8d097a12ac56c512b8a3e14c41e3845b188633f421f834106a60984532505988ca31ea7e7c05b011134060e79059101d333e21f840f079925e640787d720a125c67e7912b06820d4c1308531031e0d2428f8191031a33f46218d01198225e4122845b077e00ac0e08293199e25c41378c6908fa0402895c34106a60984298818f0a3e064467e8c431f9e3304122897908b60efc01581c1199e118c0e78cf7100e178c0358f6103e206344b3846908fa31a407388ec92f33304122818f032225e421f8cf3077e00ac0e0858f07c6108420f821e9f9f310c67e8531031e147c0c881bf1f9e00ac22d8cf3087e24ca894c37d075125e60c7819112f225ec0154971831e06444b8896f005521fe2a4837110fd449e0a18182944b13dc27c8a24a24b0f141e084e0a24717142e184ba860b0de41829121875220d4425511f8f0218be3178532a23b070c0e08290a237125c25e511985c2441a88bc239052d445632986490b45444e37a87070b4544462c985870e2541ce1c29072a21f1fb4447424f8a52148c271424b849e0cbc125510d9e923d3c1c590dd033e19c40718474a007158c8018474a217125c2b183f31c5e138438c81491c692cee2a9855516754426216845a81231acc0484d8b9d9e10346c550cb86be432a84cc33f067607dc84c51078b960792882c1f70435440e0fd821aa203158c1fb847485331cbc2b287ac852b0a641a38294a1ff158c0b184e296c31cbc5b050fd8e5e3fba87dc6351f4143e60fa8318a1ef1a4487750df8e86437a0d0c14901c6068287ac1f521e7403414950f18ac243be1ce8fc6a1db3d0c3d150eb905209c2874c53b10e1439e11488c4a1cb127c0954dc581863712871c36d1f41438633b90dca1bf05bc18b50dd8716156c3d250db8aca204286cc4351c813b462c98ed0a1af15043c548438ef21c7415e88430f45129e07184a6a1ab20f44108248a1a720bc13b50d18ad22042867c7310f5920be7a5882ea19b19dc3d050738aa641ca865c2290499220e2a08882a19307dc01550c78dfa1e5a078c43501e23902862c2011c35) (ReplayFast.packedGroup 6 0x42161608167062d41de3388272a0df0f4c260506b8b4641741018314a0bf0d34131505d8e561cd42d1505981860932823c277208720a442346858d0a1a2c2d150418562029c81ec1d504491a361f984e48d0f1a1c34685a29cd30e1c734503b8712423a816c05301b103b603180ec8f7f1de43df4df18a9637c21e7c401079d04d601d8134a04f175c8a34c43880e310a7f0c40b1fc13b0e2008ec2a03b0e2485c48819d8222023aac5a90ea921562db88549ffb0e6486f4ffb893e43fa7ecc09722053f3e0188fce9f970dbc84a4fbb807641727d5c05d204d04860c48120846306f4118442b877610aa750c55b1d4139661c28e589a370dc468d4c998ad232627aac06b20d53ca615390989dc714fc8444de5881a3ca2446c06911190b7e2b58de482470b7c09148b38b9222ca760c3c12265205e21188169d0301fc74048b780a622da6f8c77b089a11246f88fa09d6b0e2c7a78f490ab63a840ce87190292138a751c5390ae13a861c587a29d0b0dc40a1870905cd398e0fa8e1a9cb3155c83b4dfd8ac20e643d64ded86be0e926f5c55b1e9e3d240ce82fb0f4537961cd80ff034d03ae0bb80ea9bab0b041b790bc85ff3d243d287a10a260bfc41e4d7d833e35f408444478aaa1de42b887bf110a19c47a7844701c6067a6b1c67d0f45357e1ca906e9ab70dfc8474d4d8ada0e7c3d64d418e0642a2698c167072e0c4a68dc6fd0f29340634780e099fb0d3419e81d504b933de1498297015e4242663c36f198d337e1b781d5198f421484a4cb586c241fa64cc69b0e5a1ea263dc72f0edd313608387e50fce3d3c420907d033d30a603b88c2982b198c3cc4b3d8d2a168a511c7cf033d28463968faa941b0e7c2b680e10f5a1a247d549e9873e3eea4b8c2f104e123d62e1912a879f00d42d585d5011e31bc3e987d11f3e375c1e784ef225d23ce01985ad18dd04d625682d90269048e091905a9167014480e441d9f82158c20e85bf09ce205c2a384971fd522062df8415207a01fc1f28e7b10c7151c2168eec8eab174c3aa860290ab0b640e848539bd607c240ec2f703e51f8637d87968f6f113433246bf80ea05e22edc5b92085160603585da894b00fc2dc8dd48877007c6fe42bf883e33da141c66501ae199a0f6c5b92075065e7608fc2830b104c67b40e9882602da05fcfb50f1502de2268e3c812b1afc2dd8668811b063c0c8913a810f063c0c8859b0b3a00aa01bc037012a02dc6a080871a620234663803f006e0ff46218037010602dc04384271a8234c40468cc70b7200fc1fe83410a3e1f4c3e88f9f1bae3ca41e78e1f1abe128c6b185bd0d9a1da407440b7810e34c40468cc7007e00dc1fe81ed011e07b41418c99011a331c01b84191a9a021c69885b9007e06e41db83fd182a063c0c2818d0fa63e7c74b83cf079a074405b84a30a7a12941678363028e3f640088c4d12e2090c061843b017e1edc15f846518f604744e4819702f632d20cbc195032e22021f6c4f914a90a0e01b84191a9a021c69883fd1bda07b602c9058811b021c698803707fa0234022804f185232640f68d4108323534429828310be1f640004283811a01146148011009625c462680871a62040c082828318f507b6046804507d200440258971010e00dc10a8426811b021c698803707fa02346a68425083230a46a0803500be082c0478df319bd03a67d0870c811b00dc0468095814e30a2046c0871a6216ac0df803707fa063c0c88035011a35041e0802b00ae37b464c808f0fa63e7c1e78f29094644b46af408d810e020c2fd803707d2109a043c087189a045c42a4087806e1084614802f0826350402f841f1a9a17541fe8eb4806f07b4046803718f601e4036808680df16dc16c8ffa806f02340f68037196a01bc03e80879852101c6a0403787da34c40f6801101d200dc6148033005e331c62685cd116500de0f6809501d223cc04683ed1a62040c04388551852313401b87e081d302341f68d3103da03a40818855189a342c0828c2900e608646a084051a9903a60f6809707da34c44318855189a02ac0a480e30b02337c0f680571852020447a87d1103a03a247ac1ed00ae0222479c1ed00e616046a0814919be149c1a4834f0a5a138468d831309920bdc508481d84de20722c0c08d03da01fc0388d41185210246a6820f19f9023643181ed011a01fc6a083b900f632d403b8c7b0b0230a41f68d3100ae063442a8c4d005e04147fe80ab13d223cc3e981fb0f6e052c506408d8b0230a41f68d3103da337c0468c7b022201e403a88551a8232d4626802f2281023666f858118520fb469881ed011a32d403e8d410bc6218c42a8c4d005e04146f2408d81c6337c2c081ed029202040468863823a33f2046c58118520fb469881ed00ae2154626808d103b118c6ad4581831a07b402b85270a5a01b4038807300de046c63d8cdf1a8232d427085e3099212dc59e8a2310d2039c74243ed99fa0fb40f685270a5a04742c08c2900da01c4039806f18f6337c6a08cb509c2178c26484b71446218c72c87e1830232622c0c1ed0b02337c01a83ed00ae023c3e88dd703da01ec65a807f1a8212dc2ea820f1a99160601a83ed03da015c68d8581011e32d43e987d10fae01f47cf8f611bae227c6a08f29012641946af8d631a9a179c36687691cc516061f6858103da)) (q (ReplayFast.packedGroup 6 0x3d3c07391570a22067a11fc133239e11bc11f8c0d16060b041b88103036e0e540c681671a620d6414589e8847f11bc09991cf23a2474c581810305820dc40db8399031a059c070835913d218c411f51d38266473c23791d116060dc416081030732252c4a3914506b208dc0db82c11a6235342fa91131f9547460998b00a2f723dc3fa4c0d96ba3032237d17508dd19d60ed82e888df11bc08186750572261657f898515590a3e8bd828f2275465e384906e8ceb11bc581836f0266040c580894b128e30540db80e11a9a15b41cf8493051e1a6c34a9196845f08bc33a8276a39f1df43bd8c0ca39b1a3c8db51cb86e20ac40ea86591c1633f48e4c13f05c5471e32b879888df040c0db8d0116050bae1758e3d098104ce099846f02064612099c46f06c2040c099837f238b0eac4238f49155a470e72c8af319be06da09bc6230ee904ce5818b5d08dd000e09b8003026546fe75091bd9e9a06728d7d18314a2156c838cea120e206728d6c5190a52116a8b7caad1cb2337c579516b82860b0c8d7516582fe27a40db5159838a4592875c37f2359129e86e84a72291337e0b482de96431a848b5446f9506337c23786811092232c4238f4906f645641b08afd160619dc87587a1155a45bc38c876f1641456654191bd06fe11bc1b083ab108e21244658f49020645648b78fcb036e0d841bf83ab108e3d2442488cb22de46540e2834505860dfc1d588471e922ab44a58e5915e645f466c516f8db645bc3c48aff0a0e41d455651bd88de2c0a66fc46f19be46f48df51c1872e34c40b381e704e2038c80d51bf96062a0c875c37f06c20eac4238f4f229e29441b0837f0756211c7a482c1072e34c40b381e7062e1c643d1854f034e038c87551bd9506337c2379158a3671e0411b8358a2bb0dbc0f0870105c945661bd83610756211c4248f4f1e92232c581915d234645628aec2c1072e059c18b87190f46141c3c486db1f95455e0c38f4f1052457441e514f8ab6453a17fc2ff04e5337e66f91568fd71fac08451ad9192234c428cdeb10a1469e1b09180a32718743b85159a29229428a9c1651f19337e54183610d022124465915302862ba48ac853f22de1e2c31a8cdea3131c643b751538d022124465836106de0ac40ea91ac88df11bc8c49152a2b71cc48bb51539d260e7c5418947237a0d848a991a507562124465846f155a2c848b782e9038e2bf44118a6b208718fc11482489643040c15c8aff130b0c8c76c446f88de26141608ffd16412e968d38a82930b0e64160836f0efa1e0c0c68d3102ce46cc7bf835903ce27a4338823501c603ec0ea82e3208604e409f8985005511be749856d073e038423780e3034e33640bd869b22b60dbc6a681d50e9a0b14171446f873e15b48d280e1051e19c48a9836108de2e941d5884d0fd21f2408486ad010617ec8c9446f873e0dbc0c6877d1efe11bc8ad91bd827204fc8b1894b22f9456e8a983610756212446591bc88df038434d839f0ada19c41b7818d0efa3dfc8a983611a9a0eac8ad8847109233640b48829119611bc07d80f704ee089c1ac82c3237e1b6c8ca9125005546fe1b0878922b214d477651bd86c245bc8ddc1d505d1469634791a4a0870dec13c90430d01456e8ad874ca3731c043098774a36b078438082e8a3130b047fe918916432c841b083ab236a2a0a8dbc5691f8d46d64238f4f234d46261608d3102ce079c4f480e3231143ae8758a6aa3670dbc1cc82c10efa063489d81671efe1cc439d89e903aa3f2c1718139027e050c8be858d0e19455e8a98361075621248ab91b188f62b728d7c15f213545f607d917ca35b0b8c1748cfd0db618d43c351ab874a46a67a8819ca34f294486f8af2a347468c54151a581c23a4a8d1c0e714a14686283819f14a1467e23d9154a33b0ac467e4337857620f2183c33704d60c1a8cdc387033d3fde0fc916081fb03f47fb5199831e0b0c7b65197814e0754110861b0b460b143668fcaa32b077c09f82e8a327075411050df81ce0e1c86f519181c627a28c7caff06462ab28adc2c50d9a0d641738227028609dc8ad882aa31b0384341894b128e283211fc0f7047d462e36d8788a31329ac54190eb86f61a0411490eb108d461e3988772a30b06dc8c1c16705bd46067a883aa96430dec1be8b20a2ff05a40db517d81ee00aa8bdc205117e01dc4f451798c2e1c043b8428f851e22fc03d81a6a2ef15a43d6517596ba2c0a1a9c34d067e0d4c80f5173869a0cfc1725171858a1b628b7c6db0e061e2429f8ae8a2db1e2c85cd0b911a545ae1ce916981fe3efa805c72f2015459e2198632a2cb0b0c01551638ada457a8b0c36f1eda3dfc16285a2a2bf05ec0d3515d84e20bf40cc512f8e8244ba3f5c7eb109d456e465915995fe32d4574501f9efe407c1ac515386f6454a8abc8cb110629aa8aac54115b9454e1bc8b8c9f730e747dc5151858a0d628a7c0e7033d453682f82eaa29701341f346d38da6168a8a3c5690f5144ee2b6839f09a944ce34e85a2a25f1cec2d1512d8ce21ab282cc64520b1440e11b842ea1ff0de47bc50df8ab2067a86bc697085d23161b08883118a234c19a90b98f9a0eaa854c39706b1410615881d519fa0b8a310c621208142660a890958ab206727a9c63d1ea6424631e90d6a11f050c2604cdf8562337a844c7190ee1) (q (ReplayFast.packedGroup 6 0x19d291ad23524522c0a91aca8307122c048e88a6b06ce08a40d58a51229e1ff44119059236107ae1bf83aa83d307ac0f48584860f0e047a48833060e20f2919c731062d48c61148777155a0e0441e522f83564842913c61d0ee920be4178132a19b43348b98aad01d62bca909c5fd0d5d48362b38177034d477e2f9874892e31de44b8482f835620ba5ebc38107122f5a417c82f241a251c4a590c48a9f0e1c7a78829033e09dc2a791dea41b48bc54183692422471c6c3cb53160629448d18add229e030c6c350c5a18a43425d2c5f50e9120be0d5882e8f731ee4047482f905e1b6c906921305823ff49178b0106ce2bf45d2863f0ffa232c3c352138db62a0c528922f160208a41c38aad06ce0a2c57e88c90c7e1e1a908d21314a120be1b482b5150648ac8d19227071a48bc1148b5316062944908914f03ce20ba913ca8323462ab49178b01056a29443bb8187244e3b624b8c971229d489e1148b5306ce489c4b8c7fd10021eec4168970a45f4744535522d8e321dca915c39307692d4e1c3838916a548a61c991cc905f20bc138522794a2453c58152258a2e12f2911c52b0a3a12f290ac233053a0972457c3890cee22ba862c6952429384670880111c0d05ae0b590c4a4431dec6a680e10ada17b48bd521f8cb2420684083b4a19b0e04866521d87ce4154026825aa4370a7c1b79219871e0ed290bc5691f8e1eb434a912ea42b1a6c889521396060e1c8ce8afca423156c1c582c1062a47ec8dfc719029246fa907c6590d89477620c8474a3a347748e8838f07363a4a905c67121b9480e38d9086a3a304cc8ee838d068e0d141b78103240647440ea8f7504ba482c171520d95fa2c0c54191e714a1482e0ea84551f5e00647d981810bd608928e8d20323ba0d141b791d0a413127439486f122e1481e86191670b4547460ea91d1043548160bf8e74a4070ec48ee52018d420a6a8dec38b0ab646f486e48b18c6a22c28ffc29f07693d361c58f4ca3fb11cc27251fb85820c4a310c6211b2147e60bf821aa3bb477409951f7a2fa406a8eed1dd06de0ed28fac70d05c947ce2168474a3e30aec3dd51ef8e3a421a8b0d1611b7547b62f38748a3d717f43564b3d8ad2326459e8fc6a3d315641c58e5902a246f28f3c387233947961c49096a3c71b6c3b851e185821cc418a51df8ce23f1a8c2c5fb23094776156813382662afa7b8cd0b1ee13d3611982911f12038c3388f4d2291476e84391d981c61a4c14b51d183020b8a185d0a30615471601580cf0cc9470e1fe8602a3831dfc2d151af844a087403888c282670e8c099519d8cee453c7a6cf4d21b91c461ce8710a31f1cc46a651858c6a1aba8b9c5572039457e15182331f7b0e6c7de51178e6e05dc18b506b858245747b8877f20d5434e6fc86e8851f15b41cf828ea1970d843c450bd8e8613527fbc29b040e0a5a6adc67721a5176e42383ac826704cc2ed8d5b1fee33f41bf81030756211c7a78f49217a2ab41608395235d3fde67e837f07563fdc42382c11e9e20a457e8a8314d6453c33b822914a209cc0f38d309fef33f41bf87790756211c4148afd150629ac556867704520bfa7dec6931f79356e0818d5b230a04cc2ed8d5b19fa3fda6adc5db19fa4744099837f02060eac424882308f6037c5418d5b15ba29ac06190cb0c6a346c56e80c3231e36ea6adc37f19fa0eac4238f4f229e20a41608a6b14a208a48e04cfd86be29aa2edc5db23a21bf48ca8f7b06e2040c6ad823303aa3f2c14e8345058a33f412d865f0c9e036c7038025222e37d414850bd9e92470a7fbc37f020647127b4c71902921a326add1d10bb6261437e919502660dfc0ea8fcb05d245cc0e2834505820b0c4a58a83155a2bf433b8f690c6a1aac6ad88ad0ab63fdc8be8a509ed33dec541837102061e6c7b485170172381c7fb87e5020e457c8d14ff79e9e3d248a78e5914a2336457949858cb2346a2edd1d106e21dec0818985027e30548a281d50bb608cc14e825b04ba036c0db81810cbe193c012839b1fee086a2edc1d50266176c8e88371182a261409f813904820b3c85e82c11f96467431a864f1296251c5418afd222607f46ad8d3123af156c52851cb950619dc57e519d82063e8428b894b128e06dc0b3839722fa069a85ed18f02063a640c0817b1b2639e402d8033039a203c3eb808f1d9f0ff42494d8b82f60b7a310cdb9020a383a2edd1d10cb2261409f813906e2176c0ea82b11fb209744a58e028bb7090408181d52396188415884391ef63a6c8c78e911d9e06046c585da930b47441b88985058242f24c2d19d053a26128ced1d102660dc40ea82e3233a2ab48c7837f075a211c7a48a8315fe2bf4866c71d2199467632c919c860f0c1c3d0506b85823dc41ca878120d5473e38191a582860ba28b1c5ed0ea1417e1b7905f05c545860828d9299e73f9c3ba47118d3a1a5c8b0423f8e621c443cb4133960647441b8823f0dfa04cc8e781031a361e5c28b851f0a96475c8d28cf3027204fc0db80e1073e458c3148f7f22fa16343344cf385d20b9c2e3834519e619a28ebd1d1047e1bf41b887970a3e346c09991cf0206197c32781b701c235341cf85ed0e4e3dfc4a585a2a3ab1c040ee82e8941b03843418a0ca3a708ec8b34c4d8a7a3132606c083030518c621986950c6511be0738e0e8517) (ReplayFast.packedGroup 6 0x153c2b487e51f8e1eb491c869b0d2a2b742a587f484f30e1c6ad42478bd2168a0aac15514d5062636d827882ab06ac17f8a83157e34041bd822902662a641b18b030ef2055455682bd063e0a34423883d048e040c623847b01bd05561bd8133153205541928aff0312091e23d8e148313187c0b38397045204cc54c8363128e252c80d80e3020e1f943f38829104609c412381e7038e34c411082c7013e45f20aac167072e0bbc3bc837b045204cc54c8363032637b442388491052406c071827704e21e1c33d81891956019c0aa8e4f1ffd418e37d87749ba71bec3c942ff835604cc08182b905fe2a645418abf1ba63e06192831f15fe463c5564dd3957e0dec114813315320d8c6768cef1bda211c4248829107a0af4556816723221e1a17fc13305fe2a625f4cf4920390bfe0d5836315062c0c57e8abf239608a45eb87790756211c7a4882905fe45cc13b8aad15e6038c0754bd786f60e245f44ba78d9a44443a44b8d8a921c4a13fcbd7171a0e145d3422f83ea3e0205dcb0104fe02ec11791b09057211c6f6422f94d608bc5ae8a6b045e0e3c15a8a51160607a4415861f076a1dcc19f871923b520ae5568a5116060e2c2ad813315320d940c38aff2492210c926822723b10ce61b29290845f48a45288a83070e08a48d1813315320d940c387771606453c3fe88010f7620b415d82bd04e22ab40f3838d062a1c6492640bb84fe02ec5ae822e8517188c111422f820606dc57e8b0314a202ec1178aad14d618fc0998a9906ca0a941c78d0b02ea4264464852b0a3a1e0467f8ee30cce495c2e284bb15d108be53591750ab60e2c0f4925f1e9e3d240ce8ea102921c6487c41e9872a07d415281e91e96237c75090dd0e3219c487941e9854a0e2c2ad9149033a038c0a492311abd02ee5358afd0c7e04cc54c836514a2061c4a489450eee2a0c8d18229070e48446e98aad057a0a2c19c87bb21aa418c4648f4b1056072c0e480bb2342066411782710f1a052c0f44dd3873215a41c38365030e1ddc8678aff0dc2374c464883d057648ea948c61f056a1dcc3ba87190db61e9c948878ca2b70e648ad52918ce218d43625231869a398a13fcb01035646c413f478784520dec13887bb03ce0aec698450d8e322eba16dc2c71cc509fe0d5927714d62afc57e863f04fe2bfc19286e1075a3dac6e9427f83561e1c5359277157e2bf455682bd063e0d9435a88470c7e2124465878b0a1a48c454185071e920de409983751db20b6c13f87190f462c0a3c3cafd14d649dc1b28abf0c7e463c58181eb24be21247a488cb0f161e1c28386db23124302947c49b09320b32146c3791bd902ce14680b2a51b0114883528b83ce09ca36ec2150ee907a636e81e8a5130b1c1ac528785921bbc2d94fb98d423ee213dc27b20194a162fd877285b74a046e94279838e0b6a13ac279066a09d221ec38d08794a0e2e0825ea5031b6c3b7527f871a0ed2890d12110e549f62de8714a4f71bfc3ba51b1957e29ac46291b0894f0e2c253509986ca05d48f488c915e642447718add10c62ba2144c383213109fe1cd827f01c2353414486d513d2057c16652798bce1d42851c1510ab20c24851819ca4330aac90c4f73874a3dcc16d527782662a6293ac31f1db149ce1c791fea4e31bfc2d1526f8046005c06d526d878a0efc25d5235809601241714c0b8e3a1c8c60546eba46a211a373c6eb0af61b9a935c56b21b223dc015424986be0922899c697226549a623a83f30925499e87683aca4cb0b9c02782e49f370e3c7cd51c983b64722931c55b07160672930c3710e1215243cd4deb871637aa8a4c38b2291497e1b3884703d62afa13fc18d0efa09fc070525d8ada03fc16f86a11fde482e8f98477114d1ad61bc83a4826704cc90582a50d69496e33880e30529496624b83d31f6d495e2e18666a4ab08e486c525383860704149525188663bb2864c0fd05224364864524f8b8e199a905d24f02653d963c08f648d3f1a6434f85a282eb3d2490587790706061c7a78f4922920c04071883d044e0a5a0b8c17502e200aa927c36924321ad2180c3850ab63a84180819ca49b2c0c8438a50a2a31dfc8a8524b8092012c174524995fe2ab438e8b02a48f0dc48634e838a8e3a0a829ce1514d502ce0599052a48b152c3cc864d2441490e24f8532a4833d0c91fc35f075548f62b191f2a4773d3c414819904e205240f38312a0ef079c83b52398186041a88bc397222d41c62ad838b1e9e3d2483850cf8732433a91bc2e30b960b9a8f8c2b91db1474638c84e8a1530b048544d87989a453a6adc0e71ab6453a626cf4b067122be10e822500e23eca417c0e7210d1ad60998a8323a229ac8f88371105e21fc3ca879715d218d428b854b15ba030c35a88af102218a433481dd05ca0b045568381189a06ac52848afa3e220bc1b887970a962b7435a8afd0a6a1e5431a8a831606474453580c3115d1ad641791f106e21e5c28b87950d6a47c441783710f2a1b048f8882f06e21e5c2a58a8323a229ac1da83911b0d31360738c4ca46b3d2475046b5a4561ad440851f1a3e204ca917c1e706290bfe1c4882905fd47c60d5922f246a2bf454191d114d62c044178a51234615a41c3818707260da43bb83670452153c40888210ce2410c13b81c7105647c4172522fa46a48bc5414675827e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc7df82910c5207dc16f817f02be05ec11286190cca1134228805524d5048e14e828306e60d0c1ad833d04ae048c0934283873603fc88e412781fe049a13fccd90ea21dca093c29d04660e6c14881f71f7e19c40c681030ad60b7c0a4817f02be08943118aad04fe049c06d802b08a623da093c2330522079c09980d7024e2eec5dc883b1765049e15e812684ff033c249412383ea34c2014c0bb0092048c119829d0052096c0df918303b20e6c4a5830480530634024839b017608cc141877b06b20aec091864b053a04cc13f865f230600a407f8fbf0522079c89586d505be052466c8ef7024e302c5d54283809202ec14e82331f7a01241cd818d01760a7411987a712961e7c90a80ff1f7e0a4431481f705be05fc0af82250b760a0c8e2479f8176012414e8123031a0e6c3d39183129608cc0ec83058ffe3efc14881f904160c141cd869f0daa33643cf883598163bda3cfc4d717a90c161cd818d1eca47041ac412380920e6c0c680bb053a08cc099879f0ef60d647bf81231efa096c327865f03ae460c01480ff1f7e0a4441a8df4824704cc0c6839b04661dec1ac8103230600a47bf829d01fe0a440fc81230c9e197c2d186ed0daa1dba093cabf155a0d7418f830482470a74119839b052206343bd8359242a075c105820902463dec06d8021059a1b543b84123a0b6048c09381828f3f252c3cf80bb009208cc14e825b03ae07640df8f7d073606343ff8fbf052244ac41ac2cb21911ffe07f80488f3f02ec024915f00920e6c0c680bb053a1e9c4a5879e8f4f343c7bf479f80920e6c05d829d04661e7c07f8fbf05220a7416f869902fe1e9c90a82250c3219923d3c1d904163c8434f479f809202ec14e823301ae033c36842cb8efe0b2c1ac46d187360b7c07f829103ee3e32014c59f00520b3232dc021002a036a325c049060e02ea19cc4290a650c867a78f49094d0c1e1b58f9a84ff48543ca8fa103b21b445c6415d8ce21e7a024cb03017609fc1b980490266057454c8a8315fe29448d18b5323ce453c57e87ff1e9e0ac432c8835108e0c1c55f830986ba236a183caff153249fc8718795155a492428c85170a920af41909111214a0c2413c8af3029213a42328e0c82bb09fc02480bb02062a0c5a981b7150629448a78f4b11be0dcc1568c15060e187c907867102b90c1e541914f1e96237c08191cb02ba188c249427f809209fc5818a8324ee2d4c5808aff14a2453c8f387fd15fa232c8cf887084ff2c0c0998a99009202ec5418103036e2d4c1568b0114a2156c8a791e70ffa3d2c57e88cb11be187c0ae86710d8a196c8aa833882bb156c91687a680932c0c54181ab00922afc325827f02662a643bc835d0756211c7a48aad15fe0af418f871d060e144c860415982ba001c0ac464b95062c0c0d58bd7017601240998a99157e2bfc1ae832511b63b6442382b11e922bf48e591e50f422bcc38c90cd02ee0c6407181e70c952eb63bd8549092e11b4270404980922a0a4ccc6fb1ef50126581916f009209fc05d8133020642641b98c151a4e0ac432c861f0f2a1b145d686db0dda1be470581c713322a641ae82bd063e3dca4ccd17513321a12693c77902662a6455691cb06ba0af418f83a91a4e3c248b9884702d2118c183871909c942668b78049031a02ec099909905622a648d0d275155942660998a9916022ab457e91cb06ca1a0418f883b108e21246958add1e92232c84c519186ca424284ccee31cb24264574516f83562afa024cb0300922a0a325c35d0756211c41491cb04e901268b783970c9602ec02486590c3e1b140b38bb6809302ec325837322de06ac5eb83970ef606347bf8133157e252c8c88167072e483488b84c321aa0d341638211041645f40c1804904b545be05d82b103562f5c0998abf02ce45bc8c8ca9922e70d741d588471e922bf48b98af2a2df130c10790d4a17b059c80d464b8c962c0a5d6c1d7013e0892325cbad017642f430f816722ea0e5c8b7894b0c9545d60df81c1043945be5db86c4a1e7076438a464b8c96195482e8772a1ab1cdc3b950bd872e059c5418afd0cee3bcc5dbc46920352eb65818a8302ce06ac05d82b1072e04cc85e8bbb175a2ee43408677108e406c7a4882901c645cc13a8bb703ce130a85ec1ab17ae059c05d82b115fa19dc5808abf0d02211c4248f49119615ac8b987a11dc62bcc38c8eaf15d11f862a487e0a14f010406d509990c62bca812c2c7062d3fbe33b8ef291b70dfc421c325075102ee05d8a6a82ab1c7442140bb820602ec0db80bb157e04cc54c836302aa40947c083ad108e20cc46d8fef1559414e4f48cd902922bcc38f88729fdf0b7c7f781490e3221ca812cabf16060dfc1d588471e92460c8b74cab9e9e3d248a490dd01c632aa7bbcf7707590a3618f828c9c9f2844623c54b188d385610e928d0445356e37d876e995719c414d48dba3060552421c38506420af40c3855b1d42421c42188db01c6089c41a90a7052102ee0aa80bb06da3e6a13cc6cd0e9105565358155020609e40db4c478cba25c637c87928a9f0e6485e42ff8a961e643cb864d0cba409213cc155017604cc081836d04f2471c82980df14a22a6454191a3056a061c1c38363045249fc9148aad160625c46d8427981760db40aa894b14a2251c54191a315fa08a413c8b030726) (ReplayFast.packedGroup 6 0x4b1e7a4907296a3154c2aa855116a14b162a9855513d5466e073919aa587221c2b852c18ac613828b7c52122dd4afe03e83faa57b3ad43ed45b18b6215c295dc5f70b454ae61be923e8e77116439d514da29a0f82903c5a3046e481a95bc55318bd4ad62c383faa56714a428d84bea5630dc43cd4a25944a237a6b1cd630ae14abe2a990c0a17b0e5c85e52ad868a0cec1724fd59faa11d2955c55306fe4aa61af8c5ea54f154c1bf8c5ea53706fc94d52a586fe1efa925d24b1c0d4a8e29d89e29fa3126c7e852a18a72275a908c2c5242142a60c690a8a53f1964930529d8aa615c294dc1c304b94a6629c853717bd4a5e1b081eaa52b492c06e5031893e40c2949c37b247d1fe63fc8156a5230d7c0f5528f959213f4570528d94f613f454352779c7a0f7c3e585c905d149d62de85c105c949c62df83e497cf1c743918be6a4d70d7c537526986fe42e292fc3792171495e1c6838f1f59493629c853715b14536029914ca4931c745555245858605e291dc37122261e6a91cc1bf038208828a5c1bf2295066e2aa87cf033501560ed8054a4630f8c00b85a281a7034c015522f85820e641894fd185863f42916c58f0b3a19b2818c2c3206130762c38c1ca4570df41d552218a7614e457152118dee16ca906c01300220402902c53b0a6e2bba8fac36123cb2be48edc4f31615476627984f915cd452e0e0821a8b8b17141ef473b8b8a452a093c3990e76049a7d7d0a71f5e060a8e5c35f06c229c22d8c5b1033947160618a4aa3830bdc7cb50198efa0b0480c51bf8346060a8d8c13f027245f28a6c36f009a01448a64cc783c216f466351a382d213828d0cb9905122e1a8cfc53b2195463e24b8eed08ba13825f1c53b0a722f8a512c86f0ae128865128a3309fa28828c6c1bf038a463285cc3612172432a8c6c5a10b1e47d27bcccb506c23de25f2c55506fa288a5eccbd917ca13dc5ed4bd989fa13e45ec5173911e1f341d645db86fa067c7a785daa2df14a423a516186be0d844fd44a79e923d3c11982a1072a129a8a7c5190db1448637792709eb70dfc7ad90969f030e7c7c0511d8a9215a43fd87931f4231cc19d869b1f8d374e2a48dd29c9f32642b48e4f0c9a1fea727c2ff1c9e0cec3d650cd80f61382864c54918e61e5a852c1b100522772851c1f501ea0a4284cc5bb0b861db2829c5cb0e1d38de70c87631c6d00960a980250b4540360fa900d1abd3efe17b92048d7f006c35f4fbda2c23862439c37910e501060208e068037008400d81008da723dc3698532804b10ec01281009f1b197c37c87949f0306343be8f7f24893dce0ed809f04353d7e15e838321453d361698e9485b7058416d4f098e0640fa767c3890ab6039c6be4e0d8712453a705c36d0fc137d61378eb29bbb158c75a4d4d86ba0eaa693c3610f153056394849d09bd302e394873321852f5e24f812b06a214ca5eac5f31bb92eee11483630f751e361b2878c9767158c93449458e660fd427246eb872a07d41c5855b1cc646fc18a42718ffa20043dd882d057648bc13846d186e63052182c1d7060909de1b986ed0f2d04be7a886b481770dcc1ac402980522d743758103036e02ec09786eb00520dcc36882b104ed1b466a6871901c22afc541837b06e604cc54c835b06761b44556887302922eda439c31f224104be3758103036e00a409786eb157e04cc54c8f811db109de0998a99157e09dc4398aff064a3b62439d18f231a187c147883383b2087213bc13315322afc36891a084eb187c111412f8dd6040c09781b682a7008c00e8100825f09dc05d82b10dd600a4099839f128a252454c8a83157e0dec7c0835d074a211c424884d106620c43f48275155a0af460a8add02a62bfc82980e3020e042406080bd000a2ecc57486e305ba04bc27d87b882a700a4375813315322afc7c08aad15ba0d741bd83a5109a1fa44238833129225141cf810305323534579871910e605240a9814f13d2038c0838109018202f476787b884eb2afc0998a9906ba2a0c1bd8f81074a211c414918f15fe059c13a874315e62ecc5dcc4ef15d12ece2a4879e9757193c32f912e84eb27a407182748f3f0e7c3be818d1efe1e7c7d04275a27609d418c48358e5e3aba13bc6eb020606dc05d82b10dd600a40998a9915062afc5808afd06c20dec1d58847109220a441988cb1dc642445748add106a09dc5564b8d8ee22d4e2fd86ac906b0ac4368cb01157e0d8457e8a8306f60eac42488cb21222b7442687e902662a642b6818d0efa463c57f81670dc20c944f48f0d01c63d7c36842778a8e0e042b6839f031a1df40708d4d0ce21c64439814913d2038c13b822706b24a3c7f547ff86d648aa3d3c36b055a0ed23cfc64f24411bae01480bb0daf0dac156922a887b0ab421e46d58ad2168c897869b09a91b46337842d0a8e14cc6e884af0e1e170c22d427583ce19c413a464b8e863aba182c0d704b500a60148b0285071b5c24f82cc84ff1c7437540298c9600a4749412785920c52091c29d03ea0e547a64049853a07d41ca8f888053012405d829d04663ef40148049017603fc14e82331abe0e6c66c8aad0e9620d2014c04901760a74141864b00520e6c1198123024e075c8c187ff052207e4105827f0b3e4364368412781760124325802902460a74141837306860e6c0c6823304be)) (q (ReplayFast.packedGroup 6 0x340e780ad031604d4107840d1b11073e20a84231b3104d68a5876901160ff430f800d015a062c30c85e70ea60f04230840d1b1204d461b8da518663a0403f8d850952117426287290e6e134c461803f25ce41142d185330d3208ec3de8783101a114419d866b10b2096c280856f022e124a0c5cebb041e3b7a056c7530ed2022c00683fd015a3c7476f8219042a10546cb8e9d1e2a00cc4538f9705ee39f2056c00d07fa10341ff80ad114e366410c8286815b10340c580ad042e04820c5c769081a369410c8ef4818f0b5406340ad8ea6022c254840d015a0b540638d81043239d2056c0ad1b0904d610b820b1b11048610a8d90818f0bdc1938837018e3d842be40c7907220dc26d8f6125e900e61a78349062500361df83fd0c32179c825800d08ca031c01c834b06861dfc1aa87811906118c2d192311ad206fc0e0844d04c63334675829b1aca0914137896e8073031c00683fd114e022c3b48753007235b465d8111110233a409091391865048617b802f1f2e342c10a8cca82230144064c047030500e61fe800d0192220401c40c9801a10741fe88a71dfd031e82580c71b5e083c6dc40c7a096022c1fe800d114e36ac62b87691b8e31643a981e705ee00e401680531f2e36b201cc461114e18643b485e707ca0f8c15f844b089212c47ac8579003a118c0e7400da096003410c8db9001a08646f98eb3001a085c10c80c700723a52063c00d04321da404580c71dea1d4c7df8f96818f085c056c2191d2900363b4808b209638640068135005e02b43f58814815b00348258135005e1d4c3b48619011637cc70c80c7015a0bbc7cb86be818f00bc064805d1c320ff41f2904f00a21b4c13482d50b6e4114406880f11721f5c0448103020a031c13381f10afe3f4a063c407085e38ac0d1920c815b003482581350ea61da430c808b0c3e37cc06480c7089638642518111025a00bc02e81bb0fba085436982d50b6e41147cb8807101a0bc417a82f7001622e419586e70dd21ddc1b085830d960eac42381210f66062c056883c8223128c01787691c32022c3a98f5904d20b5c08885770afe1ba445d87c50d8d0446017805d207207c413384071d0e202c0448105022238aa405c02f0fa61fae74b86c7a08a1afe36982150fb909a62038e5a826b101c6df40c79c320efc1fe85e7034a0f8c71e84a3005a01443698f97208a11c495985b705de201c406880f1ec222e43eb86e90afe1b1c06392308193101c76340c7805a01740f8808904ce040c249855f25be1d4434a80e1241a11d2006c7691c321d4c30c808b0c3e37cc82583fd186230d461b8c331ae636246cc8d91042a1b4c16a85b70072204c0e882ef05e20bd417b8807101620346c08f611f523e8c00588b91eaa0cac133800d034a0f8c25180510dce4acc1b08681023a211c7ca883d1dda09a40888d74801b00e421c844d1b42091400680ab019100362268da1048a112421c8c33186e35d40068d7900a20f9423384b0801b00e425681350dce003434087eb018d044608881a30d7d204e4098f229be708441078df29c3336942038f2a9be736443eec4071dd11b4e6c284071d4911c616982d51cc110be7958ec723823a1a143c2871dd1108e2068f14882b0ffc2038d96850f0ffc76f41cf8a8e3fb47ac85210a561264369842f069a0d1c1898fc70ea1022e04583fd25f61da47868619039e0144029804d008e393474c8d9310aa101c4078f030fae229c2388fcf1cf1073e97c8d93080e3c0c826818508ca36ec2388f071c3200bc02c80890fa63a5c0e792fc8117022c6c9828702fe39e2143cd2b25f634a40458d93083a3c0c30c87691e1a108c6f9875304223adc2f1828681171f746dd9051082a39e40458f030992016c7f247dda0964bea045d2fb0116412c238c08308ca3ef2045d2fb0106105473c8eff08e210e402d8619209a06142328dbb1e0e386401780ab01161f4c3ee80c7048a4bf674c82151db137ce25184ad07ca01447264415a5f637cc7818415114d37ce97e8df31d6d4bf61078ed89be737cc02f92fca5f74bec76c52fd82f63fe472652fb9df61da478692f91b26379442f87d9006a4bec1078fc91d6d4bee77d840d1b264be610c8ed8a5ef3c0c1ff8efaa5eb1ba42bf9038a5e700fc82252e7807e12a416a92e7208937e66fc81d0a5e30f2477d50ed86fe155c8769296944b154c51290c0a5df3b1c1ff8eba8cfb15542b8867d1d414bb62ae9092a5d70e14974c5531ac542061b59080a5cf37e437352e59d4a0ffc74e52df8a863d6281fc2c1207d42b61b0863f215a48fa951c6fd25614a8695192a10a6e276496f89e10df61dec29a92e513b6125c25d844d10f60d0443146578cae374a972d2a108ee4b8e27889d4a5c313cc4ed52dfa54211dc27e89d4a38f0db48e352dd89e6278296dc39d0f553d6e1ae83251eb54b66326842ea4ab1974382879aa4a70e2c84b484386ba210a907c2b3241d465e0a19196879f017c1e74c438066310a7c6c3731f19435e11d90d6a2ab14ec8aa4855807621528e9c0f924a91a6634c91d2888f0e2c2234cf7a4a633da886c55b221902fe29d80bea5af2b6c96ac4eb15b12e1e1c28b868597063c16552d386fe0dec1bc8b90a5a30d9c3c452cf82de3f72875d0eb11054b360ef82e2a59705ec18c52c987da2932818c1392061) (ReplayFast.packedGroup 6 0xfbc699457b869e085422585f9116e0944627802f011204142328c7c885f1d6c2e982650d4a0ac42bd86050bfe103c20485a701d234f421788b681d3335c66d80e919c115ee3ad8899113a227c7b0800b0fae37fc653805b05f60c9c1f782cf116e335a0f2c2090256099467581e5096f01742088e28885f0b3c466415b8ba61d6c2ff815b00ba235a0adc89f0fae22643fb8ca705f6132c0ad41e58eb6174c352834f03ca33846538ce30b4e12dc30188991bae223421744b7881210be2318cda869f1e043bd834e83cb01740498f611132206c3eb875b0ba62334167841111ae023c8288ec50b4a00b40f2825304a2313a132c215008a309c60d8c190eb609942178415185a17bc6128405112910be72b8f611132206441f82f90eb6175c2ff857b09961c9220ac7810ef61a943538c2b069f094c92742659cae3d8444c85d7008a1e043bf81bf0896308c2d584150bfe30941e085a30b8e30ac353846318590826095821506a20d2c18980450efe1df41048265184e306c60c8c2f0bae3f5c2f98f6108961d2444c8c230ea6372a132c3c10f0214bc1ab85250a3a06fc1328cdd194e339c02d85f317aa112c2e58cd719ca10bc1f7426580ba09942e785f31aaa32e47eb881b1ec21f5c44c8411069d0fbe2078e8c84cb01741e087810efe1df40df844b0b4616942e58265096e16d41f787508b6b32e46b5876110390fbe2eb805d0efe14943be852b09c61d243a9881d0c0632bc65b83ef113512de1328d2f20ce354a217c7d307df3e7c6f24265882210346974209825608541a8834b06260114132844b041235ec3bf877d07de10bc6138c1b185e308c17b87490b561d4c0f9442f87de12dc21743ef8efe1df46598cb9196232bc22487510e9213143a983ef1d7e105225bc2f7096e222c7eb8d3e896f1dfc3be8819103638fc3eb815b011e131401a87511a6d10be3bf877d19ba336c6738cd70e9216ac01a875318dd09960228d7b025608542e7826519ba306c6538cdb081212dc21787d0896f1024828808f188200c41288c8b223233947e18899085f375c25b42658b9e01146bd812b042a09942f68d55185e32e46a384091fae206c7b087d711320d3e828808f1f8631540188d6b04a2446464f4265808a35ec095821506a20d2c18985f904ca0bdc65e42658a4a14ac27085cf1ffe3d8444c88190016161c10a80450f021dec3be874b0ea6352c1328267053a0aa4333834f085e309c6168c2b0b07169c35385fe869f173c022834f184e3b14615434f8b0e173c6e4834f064d09963be874b0ea6173c7ff8f611132206c3eb8819001638fc2c38215008a32f413286a50562160c2178405184d10be0228409064e10bc16788b68b0701143028c27064e023c1a7c2cf005a0792132c26507fa231a132c77d0e961d4c3bd8265069e30b46a8840902b60ca45e290ed178d0d3e3be834f09922f4a1a7c67709922f3a132c4c9171504ae1a8834b06260114292852b037e088c2e0812b04ca173c307860b0bca17a4274834f185e34946738cb92286351a1a7cd7b06960d441898cf119f20d541a582930efa0d3c6538ce305f6133c2c18bd30cee2f3a1a7c0931036219c1a78ca88b072e3c5c5871b172115fe69e8403186d09960df835106960c4c02282230b8204ac3c0877f089609942d144db933e265c38d899a89a733546568d15112a3492132c3c106a20d2c189820904ca188c26d8c2119aa32b468a84d31a25136e292852b078213a426d8ca719b6339c26382fb132d136e1e082090a4a14ac27484db1972177c65844db87821df417b899f132e266c38d8c2f1a8e34dc269c03522810996292852b078213a41a8834b06261df44ca89a913661c8c6928ce705ee32e2104c2091846101c696420987fe1034612412b8f021dfc292877d0bce1d4489285a2808b084c13284d3008a04ac2f9844b081633d2095c40519f101160bf84d304ca082410b80450a4a14ac274844906a20d2c18983fd09b610148278d1519b632c46a3857705ee132c72a8bd1192e12e43b84045841205fc2698265008a06fc1fe80730a4a14ac27183fb0b0e173c1e083550a5e0d442328181025600ac7209049081634dc6578cd71a2632542658e548afb1d6c6b845778eb21d9469244db880a102c69644d38426085c67d4265842e084c67d84d304260824132441b8be613743a842659ec20d2c1a88cd119e2175c7eb8ca908360c5468382f901263c8c0f7806319f231ac6788d070eb601143be826519ea173420b847307c62f1c681867708f62f02132c26502fa323a20dcf6119e23f5c6548dd71bf633e420d88a689a7084c1048217113233ec6688cf10bae41943b28cf51d8a31a467f444b8f021dfc0df83bf0b9a168a224c5d50bae336a217cd3f1a5e100c61344238b924b7a05fc63d017d107620e8a370c8a28a220ec6410c7e28b220ac5ab080238921f8c4a90b6a1ba21e8c5d70c050d3e03484cf07e10cae3b48e1c85eb175c42942f188ba3bb215fc6770f7d074e07381d2850f0df42aa8c5e84d30d9c31f80be83e31df438841d38aaa14ec511418b86e21514863413586461ad208dc42d18f102b601d85b703a5003604587690ea60ff430f800d015a04d410b82111d763b3474785b509524bbc01f90451f82203440784c510b2217428083d10ade10e408d8492826b))) (q (q (ReplayFast.packedGroup 6 0x602280010416017410485f70896017c205840d184d017e61184111a5d017602e81f3032e017c0008207041606fc06e85c70b9633ec12381e519fd091e01a8cf11a0a1d8430288571135079635384631a05065e0f2805d0002081c0df8196841301740f9c001040e33e20cbc5cd19f203763c0877f07824aea02fc001040e011460f405d8002081c0228c1f0002081c1058cfb0002081c2ea840900be173422585f501ba01742be8ec50c0a1a943c0877b0f6e33fa06ec001040e33c202fc1970002081c0f28d050b5600d402f877f0ef6172c1f78c6f0fa61d4c7cf870d094603720f2c001040e33d20cbc4090baa017c1e781971a2504ae3bf877d0bea1d1a08cc77f0efa477a06ec5ab081e3e3a000c0011ab20374695852506960d4429581bf042a170401881190c1e179c30883150256137c1a1834b0efa0ed40f281f3178e2efc38d8d7083e71df41918bdd17ce35c20f2c77d17862fd45f687231ae104ae0df85c10062101c67c4119837e1704018821501ba34ac09587810efe112c2d18d4b0a4a0d2c3be83510a5634f42018119062a341c0f286231366265439184df135107963be81e503e61d744e341f38a4a14ac391871d09be26f20f2c35106960c54292877d0a56137c26d41199a7a100c28e852b02321da431184bb134e12a46b741198efe1df43a3816f0e9103760008045184e085460f40318f021dfc1e08246800334ac09580450062000460d8c2301ba309408c806308ca305a08cc04501ba30942eb877f0efa419444c8f6101263ffc61782ef08350376832840100d63fc2000c031008a17ec11182650002017c76184090baa017408c860480bb102402f8ff08003099401880450bf6088c695812b037e000466b8d2d00ba175c06e8dff1ec222642318d350b0634cc360834e82333b14352834f1a650376696877f0efa34dc08c84dd0be6229c2d2875107fa0bbc0f9400184ca16ac20780011f3e226c30183d10ba211242318ce2800334ac1328001081e16ac0f287d7113e0f4406e41e59a560994000825101bb37946724001881e16ac01a87810efe1dec2e582090ba6180c44d8899113e3e7c7b087d71f1e0f346ff84a308721c540ed81d50cda33840f2808f0002310402c810301ba319a104c5cb081e16ac3c0852f0efe0d5c292851d037e08241e085a317aa173c301889f0fae094a104c40f0b5600d466d83d1113e1f5c10442658eca34aa129cce704a301741f741198f0214bc1ab85250a3a34dc69683c117a903a67e28f8e806334ac3b28d2b008a17ec11180e904ca094c01884090232094401784150b4e16a46b082f51f9110560178c6e84a700c425c84b684a301142fd822304a6112c3bd85a70b5231446b0825108b23072129cd2b008a17ec11180e904ca00c408c8409200e0f4208cc409089604640178c4104a222dc88c8ce51156226444f8dd70fae387c0008ce7020617b46718f9318ce113c94a4119885e31bc12985a922323392018c40900be0464645876500623fe421782f58fae0d3c44f86a50c090466204844b00a6105401882f50232094422785df01ba327c62e85ed0b02326a25bc40900be112c2e785cd00a61dfc3bd83e7209e1c3438a848b0ea60b3c0ea82e1089e113424682f5085e023c6e487d504ce002c80482b8885f33842d38c6e882b102443042f5805e00c461d426581d201142fd82231a56306c022844b080a1d942ef8c2f0bda30b420a901081d3011461b8d4b04ca34ac02285fb044603a42e683bf0f0214bc1ab85250a3a06fc5ea82f504a622dc167857719d623346b842f599c212dc79e42659a5601142fd822301d210bc22585ef0a4a17340df83bf0a3a1e04297835717aa169c2e782f50eb609942ff889f08221f5c828904d18810bd62d3844b0b9e339c6b3805d082215dc76282f5113e09bc3eb8c7f20a200042698c54885f169c69580450bf6088c074844b0b9e336c1328d470bda35142178899113e3d843eb8fab18ea104482880011896134e0818251015e40b2217c411204d09963ad88a11bfd03a622586a5069e03a466d8d4300ba169c3538d450bda09946a340e9889617341df87810a5e0d5c292851d037e2f542f780e91ace1a9c79e40e9889617bc0748d5d19c6169c02e82658822235a074c5cd078e1a9c0748dff209a206c62787d7005e08262088fc882b71aec351412b808a0d2c1a88313025608540ad8c2119aa3464656805d0bae0994692842f09a6344c2bd85ab0efe1df47b386030d4a1d4c1a78f85041234722bdc89f0fae0fba269c0451842085468c842f00ba1e0429783570a4a14740df83bf0b9a2f5468a8ff10a4a06fc1df851d0f0214bc1ab85cd17aa34540228c21042a346421785d70efe1dec4558d2109a6075412990531a3a1d4c76244d38a4a06fc1df851d0f0214bc1ab85cd17aa345488c8c9300624502217c40f0812344c68a85f308950996022815b1842335402e8cad0256085468c8e5710363d843eb889904ca10443aa8d2122323fe46494265825608540ad8d19008a30841298d1d0822169c66a8cad1cae3d8444c87190bae134c300846304131a9c68f41e5805e169c667415b825608546ac812b041209940f2842f069e15ec67085a70d4e10440ad457b885e0d3c338875b0ba6099438c805d1bfe206c7b087d71132160c46682cf0af6) (ReplayFast.packedGroup 6 0x3334695803305de07cc6b785c91a7a103c74084c506961dec3be835102de32f418b82530e6e1f545fa8bf30016216419485050a7649a203dc075038201e46a580dd1a5600046668583186e00cc2de85bf1ade34f4822880f10ba379203cc07500f235641078d0e80f30fa403a8001199a160c61b877f0a4a0d2c3be83510a5601e418b88f30ea6382203cc001199a160c61b8075062215dc479407585de00046668583186e0d2c1a88ceb062a0c4c453807880af00046668583186e0d2c1a8805705de01d4675831300fa01e66a58f230112206a03ac1fb00af34ac2c18c370f021dfc292852b00ae01fc03d8d4b197a01d46b884e905f6133c5df81ff0afe102421d85bf1ab101d603f8d4b186e000466687810efe1df42fa843b0e9218643a988f31ab1015e00f8057003a34ac3c0852f06ae149428e8ceb00f235c403a8d4b00fa04645ea8cbd0c321dd42e482f71ab23f8469e407580f235c46758d2b0f021df42f181a710363d5481c8267197a01d4641826f1a1e35a42f6815a834f00046668583186e02263eb8c4280f333ac02b8d2b0b06024c40d886700f201f40d38d4a80f334ac0008ccd0b0630dc0198ceb00ae024c40d88670fae0be404481a71a960fdc03c41a79c3e30da03cccbd19d6015c0008ccd006606e41aa8525069601e464181a708c635a414d826f13062c6c5c5814d01ca1f022c1c5831a1d175e3bf877d23d9160e6958001199a1a3c1068ceb043235642eb8765080a102c6a58d3d08c631a46b48d650c0a160a347c68f041a33aa347c68f04323562347cd2b000233342d685d70eca180c302c89b11323a5c7b08dcf1fae328c0be8cbc8b731a047a88e0c8b3f007c130825d015e1f7a2c2c233072a12ae685835889530fd480143cf869a0cfc17140d3803e033406943c1803e171c8954127803e049c899425194d6190457e401f84a224b425483c1003e120c0db43c5837216e401f8584878312ac1e083cf12b50f061e083c509e6134c4a145958e3643022c6c23305420a5a21ec5610f51007e0d8801e882b0e34814429f8aa64072048c389057d007e20a8595003e0244347843d1f65024620a82ad0356024420a829f0b1a244a2cdc3930c0916362ca859b0b3e16340488415053e0094360ce0f1bea3bca14fc38f053e3e2235fd02b07691a3e18384148b9f1c6c33e44678c3a1dca20ac68f056a06c420a84a912961afc0d585cf08ce23ac1c388ee8d7f024486845cf8b9e119c4778901057e23ea347c1b1082a166c2ca858d0b3e06ac012890711ce11bc4894601830e1de41c58d868b9f4a84233c91312a6241c8f38964882b0a941c78d0b082a12a44a580911f360cfc0d5829721a2119c47b8535120e25942aa83210fb516d6320903a882b1dec3be84a90b9e09444a5841508ee25dc4d885b5136510563bd85cf0b36163433384151ac9173e240847b04a21dec4d889770b36163433689a50c8a35922dac55304d226aa048c4ab0ce21a3c04885b5254a2494048868f0ce21802048c5cf012118060d586008b9f173c4b246bb870a1efa347c47b0121106e6cb841b1b31043e0878d0a885f10bc3af87571e6d10be7868f3f0eb63cd220dc4011b39105621789c312fe19044db43bf86f60eaa048c59b0b2a09442548091077e1a8c4a58965125a120c23b81b70b6a10548c1891e877f12a41e7809108d20efc0db839f19b2256c20d8942877f0944241892c8123094404884771259024634786bb0b1a0e4c1df836d127615247d087a701210efe35d893b0952252c1e7895b0b6a0f041e283bf0a2e13cc4a184d309c205bc48381490786247a1dfc3cf0b1a167c1df83c5097a49b40a1870e8d7712a44a583cf09f2256a347c67112ca06ac2548601129518161b683b48c0316d43df838b120d17fe1b09090825f0c7c1ae812f051117e629d8361050d177e43588888bab0dcc7d045cf8b9e0e8c2b78d01091206da2e9c39f0531173e2b4868f0902204412889a08b9b47e418945b58a7224ca2d8c397210916a6381908e8b4f0dcc32c87948b4b0dcc84645818a921964871457d9ed644a22bdc6fd0ae70dc417344dd85820e6491944db86c242c2269c567234512ee1c68312897315442b844b787324782255c4a912950f3e12883cf125912a623f82511259112638a8774885f10bc4da864512f910be31e863f12f50d3e2ae84e084a310bc254844907820efc1a784b71e2a102c0bf81811e4a3a1c72d8217042212ac97292ef04a20b4c0f682f709fa140a25bc3c1077e0ffc2028f1702fe06041088e7d1ca244f497744a987820efc97b442f88920604217425187820efc4dc8251137511662038411081a3c42225c5650a6511261df83c1039d10be1df83c509e213b44a590131275106e0d684f3129510561e28553070a15c44428f491cb21e8c2868942878715541c185b0869f0d3c1e0841507860ffc6a44415869e0f041ff8d4a87870f0c1e285750ae614ca1f8cf6320890fbe0738e2083a70e1c0e943d186d248621e7c3c1077e0f3631180a7084d0d3e2ba83bf1a7234f42b988f685eb161c2c8866884cb16dc01f8df907e1094e02d8033011d094624b92252125091e384903e84130d9c31f853b0f15081e25e909f097d07ce3b08f9683cb17cc44b41978e66137a02fcd2b0eca356202ec0530b9a1ed2022c4e10e95)) (q (ReplayFast.packedGroup 6 0x11c43b48ed91cea3acc77b8e4909963f7a238c1bf05d21dbc0df808b001a262c2388e9487230d9c05f430387220c0c3e28e6c86070c0c3e88eac87233b5c3e88e7282fb05f4333833b038a06fc1718181229505f633383911206199c1c7838d07260e440e0801d037e008c48f8991133a26248a583a5020223fc0738de91bde380417b8dd905a605f46e6491f925a199c1c68917123606c43bc81870cce0ddc15e89330ffa383448f88ec9267199c1bb8bbb121124b6333838f121d249633886c0923f0af40c3877917761ff470681b111c5199e33383430769244e17181432319199e0e181c50cce0db425546679212452c33381131b7206fc1228e948227005c011811301b1241e4ae86e112ad199e2ce858f1de2199c23d922c9203070c0e2836b095523ee4df898d0dc2270247cc66306e64a6a47bc39106da3dfa47acfa71fa923be4ae863f12110e96051914a803f007c4ae81b5122e24841d288ef11d523ce18f83ac91df0d741be8d4d1092232c4a7909108f224ba1d2c917074a23ae0d68902874b0d940e0837d074a25842ad9297108e3d3c7a492630f46052438c831912360c7c1818eb6874b0df43b0891b063e0e944238f4f05122d8449f44bb8382071425d48d786fa0dfc4b648bba142123c45cc909018624ba00fc1ad120606cc00f88e2862b005c01180d90da249ba00fc917035a0c542c2835d08f211fc2cb85a10b3a163c00f837d038a24bc49483a5108e3d3c7a488bb117224fc2ac90df05120674487891b0292398a45dcd5b25e224da45cc7190e5e3a844b04585836a248218ac903122e0c543b088b8862b06d446b81b3122e1dec0e2831521420dcc490831f06fa246c2c288ba916f30e41698c3c862b06d445b81c1038a0c4c18a817f0a8a16742c781c1037e088430f87690f26239e23c866891af245c0d981b5090a0ddc45b8761072a22ee4a7896111c6467448748b9836a22de48d831f1241130e0b784c291571bec7ac48358aca20d2450c1c1037e22841698ca505ee32fa450cc8905ee32122c2c29d0b091d1e2cb81c10b420714189831907321d1a44fc9ad13161b844d7450385a6140c6e7489d8e3207040e28d3112ce3ff40b789811c3620bc4b7489b86760c4a44cc72d0e4e09946e94897863e3d7a3eec73f0fb9225604f81d70435223634884d491171c248194881818629ca20ec41d13e627dc31e89fa90d70a5c21d829090cf0424887857090c300043c0877f043a45d40fc811690bb006400880da90b316a471e91ce90af0df48c0919a90a738ec2648e44907f08ec96c48378a720a1a40ec1490331206e08c87ac82e7127c0b984e290331cfc39c8116901b118c272480b8aaa466a3fcc36122d91fde0a191ba8feb0fcc960458d8e5e1bb43e987dc878308cc2c682a105223df41e0825a8fd7188c3d847df87a62f023eec5650f5106162a2855d1ba61bec96f9083212601440c247d786e21e5a3eac5610a8a1eb408c8fc68fa71a6c34a81168fa30bec17b8eb08f8b39cc17c8e668f8300a447c47b78ad231da04cc0a1013200aa314c7970a2e147c3d68f7f099d17b61b982771f1a3e843278116823317b47d0862902311d863988dfc8cdb105c31486f30cd91d6e31485ef022d1d563f08dd3067a0cec3e187ab0d12099239dc36124551c963a690190e8d1c46026873b07ce1ba62e4879a803f007c91846e7803e481a36ac01f24751b4e00f91588d97007c8d846c7803e432234fc01f1c9d1a3e00f911c8d0f007c8904685803e2eaa0b8c01f02e1181e00f91528c0b007c36a4603803e302a17fc01f05fd178e00f869e8baf007c89945ad803e1a122d1c01f1679160e00f91f68aff007c8624577803e485a07ec01f01f914be00f917c83e3007c0f84525803e407a1a9c01f06a5147600f8a0c8a0b007c83544e9803e44ba273c01f19ed133e00f8a108877007c8954417803e23d2204c01f21850ca600f8686862f007c82e4285803e3ec2132c01f2229094e00f911283ff007c85b41f3803e42720d3c01f1c05056e00f8c728233007c3fa4117803e168a015c01f0055037602d811f0ff2094a044c5650e5e1ea203fc04700e6105c1fd84e710c60f8a03dc04707c10116292877d0a5604640224079800201e46618cc905ae321a03ccc9d05aa0b6464940759776212202fc51d0a56181a02bc11701bd002e0008ccd1a56160c61b80570016017c03a8d590b5a01e403d8d4b114e32f4208805b04a620743eb8ceb113e230c30182250ba20a146b4407b800223cc666407980ea1dcc03a8d590016017c2c18c370002333403c88f31a9601ec0e080dd1f5a170c1128285055210446b28d690d4e2fc203dc001044101e603a8d590016017c6958001199a160c61b834306a235bc17282d508222ec203ac00b00be34ac0008ccd0b0630dc1a1835100ea35c403c8d6f05ca1dbc16a86c91762263c4668265080e33ac69e8d4b0b7e037203cc01f00ea35c42c18c370002333401987810efe16f403c85a3006217ac6a5897919d501e603a8d710b0630dc695800b00be000466681c119d60be4466899305a610346518e9b1a7901d600f800b1a56000466687810efe0d0c1a885e70bae18643b4800d0b4635bc17282d51315017e695875300be175c3ae8d70801701ec02f8583186e01ec6ac8075038201e46a580dd0002) (q (ReplayFast.packedGroup 6 0x1f1615390a28f3f0d744394605873218123ccc373243d1e461b390588d730d9c82145cd8b76331a2bec2b5076915de1b9879e86ab0e642bb435386aa0d4a186c565061a20fc40c45618aca20643d644bb8aca11c61b68393062911ae24b87f4862b206c408428d9c1606da0e2c393053105f61b986632115054e0e181c50efa0e4c1ac40bb8ef602ea013c39d06b1007e7ae90e0802f007c081877b002e0dcc0138f7f228a0ab448040278206009c1d8831502f9009e013801706e6070c0df847107361fc40a9828d04c618d44a78961121e0bf62a9903a851b040c18a4153802e0dcc08181c3037e196418a82628227039c5f240d986ba317a013c0170dae005c1b9811308e1008e294846b09bd005e08180170046036400f81030ef60a342a58153228a0bf42b5842d08f614cc25d91ad0ac21e442e680270b420b7c66f817b098212822b0c103038607141ac839b0b9912ee146854b05fa15ac081801f02a645143bd842d0a66163c00b844d0f6a12bc3c942fd88e2054e0be82a502fa0ec43bd836d1efe0a342a587970b1e070400b8153030205fc10c80a70afa12ec17e87531c160f9448d85611142245a2b0ccd31922345c80a8d108a4f328466582d31a510bf62be85270a5a163c2d087131be23eda0a9c103238e15840a9836d0f32152c3cb8c332472113423b85970b1e005c01381bf0c4a1d4c70586fd0ed2051c17e810518c631c462d8c6d081a40ba17ec1c1037e312461f8c53116e2332146c77b0b3a163c00e828d06da0ec47bf851f1df2438a146c10308e20bf408988b906e215b41cf87c5003a07040e19239051a041c07186b924020ae235cc6b91f8d11c600f8e9285fb1fc43bd818d05fa0e6c7bf835b125e14e449092a712c10bf6497890905fa0d7c49042fd924214e417e84708fe3007c4a347c58302020c2be88b902160a3649789170fd2213400f8909051a1f144a3428d820607040e281b7124234c4146891a8f8b0db42b08f9b1206243c3a3c5551cd115f60e281bf1fc5007e2c2801f02060c54850801d055206b40a988bb11d6243c0738da885fb0dfc1bd8988803f040c18a801f0b2e163c0e181bf035a0bf41b9825b053a054c4a7895711d6243c073847f0c4a24a42fe8e3085fb040c1d1857d05fa173615c801c8afb15142ce858f06e2239c7d042fd835a0bf45ae88d70756211c7a4896116ba235c00f895711d607040e290971d4224fc38c871d123605bc1ca831c803f062c00f417d838606fc1b6825b02f915860c6877b11ed13fe19191731d45136e07385da891f19dc8de43a7838a06fc189c36f05c50b768fe913a825b158487b4003874e251c001801f12ba0c4c48d812d05ba24dc29f837906c207140df90b90ff20eac36d884905ca232c1b7890911de220c4a7848f125d0e9e4ae83131236000c09682dd126e14fc38c837906c207140df90b90ff20eac36d86e5108e245c7a482e5255a4abc1b7896111de47344a742dd8e320de41b081bf239e007c48b8947063e14ec1d388471e924abc4b0872f18c224fa096c0030626246c4ae81bf025a473c94082dc88e34adc4b042dd803e251c29d8917063e0d8487f8788825b000c940895d126e14fc189891b24be2572001c31312360de44ab832305ba000c38e8961025a11c216ec3131236255c191895d06f2165c2d08749025a3de449b412d92ba255c189891b06c206fc096819311d604d44a388490a76232c8cf88710db6469448b412d91b60c4c48d8957064625741b0858f0b42240c26d870f122e241c15e857d128e4b7c09682dd1062212409a44db91b6255c189891b12ba07140df814305d20b8c36d83410b9a251c24b85650efa25743a38541023624ba001c8db0626246c4ab832312ba0de40df8d231a4a227416787c50946050c1748e4b0db6000c3f8887909fe14ec26d44ff892e128c262858f002e251c27f855d0a860ff425e90610a651f164ab895d0b1e168449b870d0f89236e189891b12ae0c8c2cb85a10e9a24fc38f8f0e913b163c2d0870f122e241c7854747864625741bc8361026a11c442492df1196462a2e6c361233e234c3e68134862725741898957113a240c3a3893f02de236c48b857d128e07040e28ffd1c36258448785b90b99236e0e081c5037e47ec19d89128afb14ec1b083250afa21c244ec1c1038a34c23a3c1c1038a1d1c69889028e8f1564262895d06260d8444e8746862725740e084c3127e071469889030ab20d84189889d82920df43e8d18103390c4e0e081c506260c641cc871921da25823e2c6df1e15044e0c681128c03452492d90dc8b9b06cc4714471926e3de44ae42fd86ba0d7c4b942d18aa61e92121c53b2171044e3be839f1efd00760e0801d038a06fc011914b08e206041d2817f0f8a044c69885cd0632398c3a3833b07321c6408082e3048622741af82fd12d6261c4e2898f045218040738de905a2380217ec01d004604041cc8377247e211c7a482fd12da4abc475896885fb3a844c4899101ce0c94700424391fa23b447488ff11e20d7c7508f4311b5044e484895706be05fc0e081bf0226246c1bc83231cda37b46768cef1d223ab46d882fd108e090c41e47c582fa2482238d1750c46452c0c0817f08e1199e76c8753038206fc73a8eb31d2a392403382f705a600ec45e8f971dee1da477a44718382) (ReplayFast.packedGroup 6 0x382c923892301c24b6c0428919120a1c6444b891c925f0fdc960490b873e3362430c1f510c1241e1ae835f1232241c485492d8236126c20444718a9211c2494c56908e123ee073810687df0fbc47d405b8822016a487c42d1dda125c0c8818f121e05b41fb9092921f07cc00e83d90979241e3848f7a87df11e41f7486d89963a821f7c3ef126121161f188b687df0fbc24289508fdf18d42d6448787c20f7c00892b488830f7c2e285c90f250fbe220843907dd11060d6890487df211449883ef12be1fbc4b1848710fe24641ae837d076e0eec47285ad16ba0eac31a89111092215c420850708811fbe23f892b0fde1bec00647ef8abe25642a183a3121e125c4458eb51232211c184475b86920d0433343ef8fde156c23f83b70772257c4b1848716ba1d6c472891107de3c523f7c18708fe0edc1de83bb10da257c49c853d0eb634ec3f787fd0366241a436c95f030e0edc1de83bb0a8a24e44b1853d0ef2145443684410c6a19042ea890a87df11941f749218c9e1a1247ec39d0ccd211647e8361076e0eec49890910c7a211248fc3d52235246e1609116922f0b047fe491387e6134a1e0c2a10781243e0c387790ab6243c46c88190a7a25044918959127247a47ad891d048e2462487c94124a62562484c63d0ff1241e472919b12221a8487849038dbe42e2480c4cb21d90296052818291ff0fcc4a048fd8a8224c247dc1b5124523e61cc866691ef159c84948f186d237da13dc1f5072a403413d829a847f0dc437e823e80ff17cc03f48e38562076430a822491af0b0491b81ff20512266119833d058e097444c804b003915ce1608572919b0ac444fc1d5235d21ce2a0929c90330eec1de87ee8fab0e5487a47d38c9a00923e0c29d1abd1d6e2a282930e9e25c41ef474f8a8a0a4c7d0879306760dc42e4874f20d10a4e22685c482bb0e341528e6321f207d41a6871902ba0a4a3aac37f06c214ec1d4875d0ec641e495746e78aa615545a746d58ae2154c2aa8b5909f22d3a365c53925390c561c9836d0a960c52363c84f10de154c29d85708b2f0e741508f88822b18f42cb4041822a01020e8c2d921a60742001c00311ad16ce00185b28d3f000c3aa43c180060f0218ac003062911c600184708977000c25d456180061582341c0030d050c36001830c8133000c04c468f80061d6a343c0030fa51a1600188188233000c08c45ed800617b22c6c0030b19199e00187d48b3f000c2cf40d38006034a093c003024d079600181e48063000c018460780061b9a302c0030da9180e00186ca8bc7000c36345d780061a7a2d6c0030d1d168e00186868b43000c3424171800605c22cec0030c0d163e00186048b07000c30142ff80060bfa2bfc0030bc514be00185d68a3b000c2d645058006168a274c0030b05133e001857e86ab000c1aa40fd800603f2204c0030a5d0e9e001851c874b000c2824329800613a218bc00310e50a1600184ce84cb000c204425380060ca20ffc003062d07ce00182848383000c13241bf8006094a0adc00303fd045e00181f28057000c0ad40258006045a00ec0030055005e256803b1199000e012801d038206fc10d83a503020e9c00180170b3a23c2001c1c1037e009410d818102fe1f043338025003a07040df821b03020e9c05380030b1e16843878ef50b3a23ec44f84fd131d1f0601291748b3b00940df8ed91e9a39220e1c35d254d000e01281bf03860074001837304b623e40d9926e823b1cbc89d4025823a00922cbc5410ff10ece1b388830c8a389a0a9cd73048a3682012c02502a60aac47e415391fe054c47b83b3129e009414e82a512ea268c2c2c55304d10f762aa826887672d7401243b18a7618fc6f041af964206da0a9c1530f81009647e82ad0049054e1ee800380061612012c8e3121e054c2d0858f0b3a165c01288fd07620ecc0d780e7120506be6408c831efd054e47b8153124206bc4a3415382a623fe1ee895c82a7063447e83b302a62584484855304d20ad44a748fd924223de1ee800291df155442b48619e923d3c2ad8861033923b61b7901891d705248e848e98c7a15041bf87f891cf14ec3fc48db9e9e3d249318861a15e3a82362c39b0175117e0ec921487bb005c471408d89620f740464353892e158c0e7c3f5032d066e34982a90c3e1b1430f82a911b61ca40cd8775090a1ccc66f85c306a621ac244838f036d066e154861f11b61c6466f849721fa158c071877511722184240848508ca117c6858533096a424c29a814902fe073c524819b210e2fba46dc61f0ee5235e1b682fe8157152c3cd400f80c202ac00748098bd2218c95f42d58b6e00cc62182d51011233608f806e8b67152437d8dd30ca619243cb876b067a18242d981169177126408d48b98c3249ea006c76f001a1dd244cc2a31ef9016e02d8e77198103a601a80e887830e54119829104021dec1b983c103fe063c94443c186e61dec1ca82331a160a041e0464b8aca192a341c0850e621a0c34486870edd1d5644c86fb0ea9008e29180228b2b154c2ca464b82de192a3e2c3950f891e6615987989157152445541738ace05ca446c39d111922de2a19082848f0dc412348a18a964952195c5bd065502b616c80ac86a70d1c1a9489d8ca2440a43cc38122ad21ce3bd917a9037158c5d647f18b8a4532373c5ad0dcd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e5408113149d1d663ac8af6800b00143dc475989fa13e45738acd10ea16bc54b83ad109a1f243ac879f01f603dc0f980a7237d1e7e85e89e9155605243cf494190e615a43da839f036d21d62a4814322d64984384865f0c9e130425f83d509321024343802522de17cc89d42779f1a17b413b852f0e5a4b6a413c35f15f62504540433586be14e4061864112b63a8c287844510ea1f34413833492b70d7c443888f10461f3419ac24d066a48fa126c0c30c8209324acc53915b5255e56d85390c85254e32f864f004925062a9893e8eb31c643ac912d227523168af81b6916717d43a848798c3e1dcc4a087751e4243cc8d74873825a2be2415c6410d5519fe08486af000a17f43dc445b90163d3c44285551d4504b622d81b50259191e1ec84c0825b116c323812d157a11e413381ad127a293c57d863715b504b60d68abd025a11e457a8a4f15b619ee1be81148cf322cc0c146478c8e121422d464788b62af457a8479035a251c08a8ada88b7116c1d1867e88b72bcc0db845b157a247457d45af952e0c9457b445b957a116c4ed85af24ba23122d7cb2108b5128611480e706f60c7c43c882a88b72bcc33f845b036e128429d8a691a024aac57d44a192ae09041b0824311ce0eac427886f108e3d242d786a5150224f46808afb0aa621cc3d187a50d9219ec33c84a10c8d116e33f845b12a6255e1bd8a8092a70d841d5884911962bd41048a6888b706dc22d867e92a30eec260445ba28a14ec3218a8115ea1df41cf856d06f6090c47381150db618d456d842d12a22a5c3728ae70a8e046c24d83bb08b6130406b894a87771df42b6811b093622ec1cf83ba92a30e7c8ca81d51f960ba4161894b82f613a24a4c6610e1919fe33f8abd1292252c155847b129f276c06f87cf1b71252e4a4836b24312526579830703562d745a88af504d229a246bca4f088e2bea454c53b0ae23e7444148a395ee492457d4833949e1ecc54042b1856220ca40fc36f031a0b040b38397217a46cc30188d68c872bd43218afa8ff3059c26e47cf95b6030c53447b38aaa1f3c405467f93b62af40d58af31502074c527464395e6024454046378ab60df408a854106c21fe485c83ab0c8618dc4238f49218243742ec86c90cfd1db630f876c8c4f189c2ec86c90c8619fe33f88a9103d0a063bf82808943228c40f43e58f66201a0cdc4a107c9003e0cd800e878b066c1e247b983361ee23d9c19b0f65207e0cd881e918b2b6c4628a68928f0df41bd8b1e8fcf0dac489479184521e423f2c0e7020e1f943f38f4f108241f48cd494386f608a48238dec912714e495547b18c3e1ec2392d1510e491e2e1b280be8c73066c1b3838b0a7615c43df8885110e3d244658ea125a21e2c36485d90b5e18e444948ef86c223ba138c38b030e1de470680e70452421c38c82709133099444c49418c3e23343b945058ad214123dacf8d0a091c9e2a58f7b085a198c29986cf235a12d42e487b50943005425045058f5a1c9c282493f86fe3d1480e46c78d8e1a0249dc37b18bd0a5e1298296927332642f6493783c20b92498c84711920ea43b1919e86030e2c3bc81871e9e3d24180883c92570b043754923a0ea3d0c09a491d8d8e4a5a489c2b324fd158624b8912851f0bbc14783028683159419d83411f8e447c2b0462f8aca125c2a4877b0f263e84382833b068215843178fc692333d3c423922a922317241ef45738dfa15ca238c56908e1243e1b685e2920f15240158792920b16348a786868f6f0e4c3db88b90a0923fe16491368f53482468d86fd03821ccc3b746898ef6491c68d83710dfa146428b86530c9218a414283450db21ea434481c091cb1c0c446c61f0ee921de2d986530c922066399872900491ab624b8ddc8d430dfc920901c8caf12748b844d18c563e821f7c65f0f350f4e3a1888c877b05a441a43bb87ae0f64343892d09d2482c89d43b98eae1e2216ec547121d066e1f7819b1291065e2b183f5032e13940d0916e857f027c16d80970039066e0cd85390a6e14ec498893912be1dec15f86fb05ba02ac1a08863128213c423b892a85bb066c29b89390a76257c15f85391262195c4a88e0b12461bec48382dd12c60dfc1d5884d0f92211c7a492af0e320cc21dbc6fb1ba60cc68c2876a85bb066c29d895f057e14e42eb8930857f25640cd8537127213f44958539126213cc1e983b7077223fc78a419b857e25042a88331120a20644ac819b12a215c444288891e9221dc3e482dd12c60a7c72c89112306247216ec4eb1272154407086710d361a5435685a30bf611a41cf83bd0772406c0a4908909a10afe1988905103225640cd895119be06ac0b4891112460dec15f89630e5e0b744f443319032256419883bd0776061c2aa8571110a3d3c28a880b0ef21ddc488896312be1a8448c481989fa13e4279892b127225041f984970ac6424c269814902de24141e1891c866323940d88923035224142aa8187066220641998286926705441e143318aaa4b0a0cdc933090224ac27884f7128224e42b18b61092e258c2a9819b11ca06a495e8904833724cc240892b09e225045b0896309ee24e40cd89110712154c3bc8497126e20641988187120a06ac62f8922926f0e242a988d90ffa1e8c4058719175e2412499c95909fa12044954919a016250427589390a92) (ReplayFast.packedGroup 6 0x158c03484e1093a14b4295851909ca098c027845108da11dc0b944518ac6242c8f980eb1f0905ce66f89670ac601a4270849d09ca1c64131804f0da2481416a873f08a205665ec84fd09ee2ed40e18c0880d315bc0db83f307ee098c02786d119be01a41f581730e32056439c896308a1056602783f700d20fac0b983f504c6119448580eb0e9101a60c683f300160fd44b3804f085a01a426c846502b1114656b85df172623845ec87cd1ede0eaa0acc0d708a205621edc0d707ea1944232815884c7259c027856f04c606dc2b184e1093e14b4295851909ca1cbc60a89450da2481466f82d508da13a423b91f306ee19c470b87bf0e2a003456b42d58ca2035c0ac91ad08d20b52131c56f036e15bc027896707b60fcc00583f7085a158c1f580a108a6098a2efcad70aa62e4c3d14263928a0fdc1f581730e521944368846504c6336220fc6190ee9098e19d834704c2098c10a81d908910fae204887487b7251406b80690e52194423281b702b3056466c42d5913a0f6c012415986760d1c0eb826280d3035c2b184e300d212741ed8157804a118c44e40a1831e490a034c94109c6442424e8650809f15bc30b804f036e0fcc0b787f5093e12747ee84c503260e5c27480a105de0ff40eb818300a2109c30d871302ae0b540ac80691bbd0b567458d811cca0b5473c415782ae3c0a027c6170ade013c4b381b701bb1fd424e852d0a5614641f984e507fa064c1958ba51f0a1d248b785e708da03dc05080dc865703841cf8bb6809f15bc0db8cdf12ce185c2b789450fea14642f6804f0d1a1cbc1f98563182a25a2027c1930fea14b429585190d1a0fcc1fe84c522de30a423680f7005a028406e832b0116107c0c1804f12d6055c4638ecd1d1e3ae475d41579e563a9475c8f1481bb35ec0168563098a177c82a805112d603741f5886510d238fc3ec8157011e047c6bc40dd9cb63a9406e8d9892d73a1c7358de31b0125a670b8715026d259e2b7917e87df0dcc37c83ee92cb13f427b8bcd07862d324b1c4fd09ee2bb24b0c96116860f0c5e349618aa615c44428eb51491257e56b85531726358a43ac875019e00724aec35d1275256e11b8260804f1df4119802692af0df4421494f890228824a3c5551445177e2708493093e177a428c37f110a214444749418a3240d21f3c3e7084d19860d188f68ca31984328802490eb21d400e493d84660a7412d49138dfa3dea21bce41049e10dc40c48d786fe0e245c3446d8812127c23692c08c2f15bc249460d8c1a185c0124459893a138a20dc459083523164318477001522c688f889c90eb069c7c548338a56137a417c23704c5209e8b792c08f9f05bc81b47b9853a075404b9104879b0fcc1e647a58fea058e0b681628f3f197c389475987e64b3a348c2c7017519fe29b85391689190e24b85471a8118ee348900a82c7058c00e45df8132109a250c87301820db425089132432128408986430bbe18ec4ed464390e60304159859a8c772bec5278a81114620ba2efc8730942169c06085779f1a1bb430f851d241d128643986d112b2030408984a116ba044c4ed88730da2256441944a18ade235c3214113835603060898485022611e40608af4845f0dcc3f040c18942044c55e80c10eb22bdc3ce81ad149e15dc4238f4f1e9245249318ea101c6052438c88a321ba19c41174577a5720eb4534832302462aaa250cadb13b621cc0898abd0182151423f818b0c761d641bf83ab108e212442681ad1e9221043e48a4f1d421c641db84a1202e3e8434c86f90dda0cec19f802503f232aa250cacd15ce0f2431a85c508863b7c14e87ce81832bd456d89db02261284060867f150103062bb8afb157a251c4ed88730226151457b879f06e6045c49e8a81149e3e8455580e70c6a0c8c06044a190e6044c55e8545031618ec250837f0f3e0eac1b98a81109a3e8433b88b08943177c57d8abd10e6044c0c589db0a8a1d8449c82b901be1f3c6228a4f150218ec54b8a6909422aaa2bbc873022615143cf857715f51e7e15c894e8cff479c0d68a4e8183176c1d68507108e21343f28f4f0fd21f2405e80c10332052c33f45df835a044e0898af28b5f3e3414243318bbe110a089c11308f62af419885af12b24aac53445af82262af4198887313b623144ac85af0f3e154c3ce8571254e221431d8f49255e1c642d888a286632af408983310eb32d7457d433193b60cc43cf4727850a4b6a2d7c9850c764a9a198cd0115f5044e0898af2839715a41cf818d0ef61c9c08d80d7019e126c2ce84e882272bd40898873157a072c534882715f6154c1bf92ab247e14dc4ac8847109a2b9c7a487c9255e1e9438c86710f7221cc3bd86fb0b5e293c19880ab06760cfc6558321041e1dc2198c6fb066116be0c680ff0ad60b7c6c5877123e641bc40441cb8b5e1b440e5463b86ba2a5a0e5c95915f6154c1bf92a70ae20d74442888f152e3d243e692af075a1c6431d8a4f01fe42f46c581cb114518ee7a7819d1bd6052481b8aaa8b5f1b444ab41cb8dfa46ea0d7c63b0396092a089caf510e6276c55e81130eb2175c3dc4113835e2bd455e8113057216bc4ed87590f732bdc27e847715991d66534833515b516be43985d7129d044e55e89db10e625043ac879f0cc62a0452781130aaa039c29b85db15ce49842d7479f92b2)) (q (ReplayFast.packedGroup 6 0x153c3a1880c88a73eb422985e9044512fe4428f4f09a5114e11184bf04350f362a680db1c0a3fca158c565117e3eb4866428b809e0dac939828b039e013c1458e0b0da23e3403b836b076a0d1c90e856f079a124a145c28b0c3e013c03b828b0ee61dd479085830e6642042e58606851701dc2b182b107e6114c24b90931c5e08140bf828a88a70ac4027836b00ee49fc31186de8563013c03b856f0926033e1b583b506960d244318563068e49fc18286df0c32183c15886e7019e30540ea86511e8d0ac62b1846908ca227460a8024819f0dac1da834b0692218c2168563038a1b9c8f98c150562194406784532102058c050821722611b9e1fb846310ea227440c8ffa8dbf1dcc44f87730eea0d642e591ae80ef0ab4027406d80ee01b411146a391121f243578a528cf306ac02746158aa6155452c42838a5a0a0a2e3cb1d07862e22295d20509d22c9c35d8b1a832b1ecc0ca87bf151513a69028f990122294a224cfad118613921edc389124a1efa1accf210891073674b81cc85d709842e3825a85ab374493e42b19da21a8c328895a850714ac141835883cb1b9c2b888851e9e202c5a780911695055e30a82b081d70d94562407f85320d14044872f00fd035e34d87dc80ff3e344828938809f035c027856f03ca15bc0db804f01ae055c68080eb009e01fc06b415781ae21943f880d681bb1b7c56140d781ba055c06b848117b1037606e815701ae11dc5ec40dd8ade06dc0ab804f01ba185a0abc1570c12013a0abc56f05d606dc33c86d1240a013c90480d7206205a40ab83db128a20cc96082d5113a13a43388377129119e62b781b70cf2185a04cc099237d19e60b4867892931efc5634679879a029c33c813691171524445491b8aca43da47ac94112a64a8a458c14324b118268dc92090c121ccc30346098ede1dcc38086090c0d20ee1bc837b13fd20ce40c841f8e02107a1f5c47714410f6e1fb83db07d5055e5d7849d02d213943b787730e0217a40ab47f18ade20cc0db474986de4102346c3df0b921fc2175c5d3036d035e027856f01ae0bac0f2c547092e07940db42eb8ade06dc02780d710761a3468080eb81d6125c1b78481028605a45d788f70be61d2413c82c505d520ee06b883b10cb15bc0db804f0a8e125c0f2c18d0ace22c424b814302d22ebc7db8fed03ca23da41dc56f036e035c419c56f092e05a43fa84928d1b15bc0db80d7009e01fe0c6849706de050c2d481691e122ebc8da88f703060d4403f460386fe0de4597417789ee2cfa075c0eb0c060dbc160839702ee439496684e88d0317a4272446d961613e4577426396160c8c55940d78ade06dc236847b08da1a34131888f0f9a22147a4804f19be1a0448580f701f60dbc8188603003a077c06b919505c6417c162866312911a0636888330d0111b62b7846d036d134e543880b14a911b641d8481107615bc346804f01bb0fcc0c6836f02d2134c06e85190a560b0407591c908d920ee463868d84c615bc346883b036d20ce419891a9077013c489888f0f9a22147a48cdf0ba6246c419847b0d0120ce48e88648d032c1c3408a848d1b15bc0db82631076013c4af8cdf0d1a1bf409b468d87e6159c0c6924d111e1f344428f490ade153448d92a5255e19c438c88330d1a068c47a483b8ade06dc131888f0f9a013c41d86170ba626144b1915f12364a5c5444963930a1a0427b8ad492372a2c3408b0e90cb2c3c14f8a889077223c3e6883b15d626148af8aef0d0229fa41dc8851e92246c2a9901d19be29fa131c86504c611dc92647058a961812131c26308ee2192131c2630e0a15c42aa92c88e0b098c43285710aa61c14027839f239a15bc0b4891701b9098e0278263240a244c92642638ade06dc027886504c611dc4b14263a53a20ec4af8b0f07e605a4269894504c5246e2e98af09077246c41d848112cd20ee1b0811510760de41bd8671156a402c53b496792be2c224b1c5710aa62b944afc72f02d21a32432c04f10ca48149268913118d219643288c792c62b2c27c8ad290d32c2c27e8ad490cb15bc0db929d0ba61e8e56b84f715e11346297830c862f134418b479f8a722a9a382cb0d09f22bc21e9c56507a51b1629d8ac48cc30d945474561a09e097a286c3730a3212743cb879f1f4112fe2e0862482b308cc362404f8ade06dc0ac85610ade06dc3d1866102b2002c0c68863009e457c24b84bf0e0a1434910895f09fa2b0a40dc18d02d2206a3d1c18d001605642b187a30a9205a48c747a38cc20564005818d10c6013c8af8497097e48845d787190f46257c27e87db83862c32382c6590a920dcc3cd87050de6181c1fa816911ed1986485815908ca19823d1ca9d09fa2a420acc04f08f60562389cee315a905662b781b7009e120425f8bd9009e340425f924d02b22b5c0e18a908b4b19646e944bf897e0d4c0278497061e2ebc39488b90c0d12fe2b784bf036d073e2b185a51f1a169c28c86ed039e181a25fc04f08f6013c25f8abb0bbf120427b8ab6897f013c25f8169128a154c9268571110a3d249578719175e1dcc24e86130c0d12fe5b08af1090213dc56b445193921ab43ed402b8a9210cc21a802b03e612fa027c04f0ade11442b081b688a315bc0db800b0ade0634431849284c714642f6417386c2278a034c7bf13c9013e2b781b712ce) (ReplayFast.packedGroup 6 0xdcc32f845e852b119414a45f584660e543484417882e17d421e476d8e5e10f22dbc36f0f6907462db81d0863b0e6426a907706391d5629a89288ca73e0c10446498dfa346c329864903fe1db235fc7551ba518a61af8286831309740c4879a872f0dbc3be86fd1a363e34327862882e308e435f40bb85820e5c0c680bb046a0dbc8d9817085cf0d3419f82e68f6b075449e47a784661f123ccc88313c505c637e915d24ca07fc0b890288eab16cc329864903fd0e961d283571ee10ee61b0837f0eaa24c44248f4911960ee495743db87b604d23c3c549224618ba3a3c37918bd1d0e1af835d13d90d4e1a985a28e1f08cc7a48ea10e3243743388f4f2292038c93181490952254c8b3845f00491c0624e91368c8b2c5c3228b568d7f0e546fb46bd93a2030c52f46b781de03cc00e40c5818a003a03bc00100ed1ace2a98a588d470d8452b468b91e6291233cc0f5078119b6320907a8ccb1914608465994e61d1c4f24651a442382c9264647a4522c32145c5390515185e0618a3e87e70fcc2944609844a38f420d46078c7a190458c46038dfa1dba2f8c6ed0049078e0ad895304c2097c11b81a703c60092294cf491e9e158c88692631d4214a447545cb939a030c52d458d910227921e2c24b078a110a2c1c549123d143624b850c8a9f063c5eb43bb831a0eea295c1410c8d14762b487b48a1f0e3447845038efe22ea274c7650a05137e1be86028943006c25044bf8e5623fa255c2330f81114e1af878688a3158c8c7444986fa46aa1f3c5c30cd901be01d806e87b73d0c83943cd86c22b8a183c371060b06fc3cb42dd8df21632164c53914f909e61bd8278856718f447342ad82921372145c8a91106191428788ce84f31914473422390ee374a100c1bf0f2907961af88c083b31f3446041cf82b63dd20cacb830c7a2e120b1c53925d103ae90487010049013e8e580eb0e2d006e027836b24e6006a03bc233040101a638e89d08037006c02781ab00d248a49628077254211444f2407780d2006c4a780770c1201a2080c71925d101de00d8077009e01a408081cf06d60acc93f89e50cb20b2436892a10f4e1e641a381d704c2381c42e8fb307b62732080c01b00d2253c027806905660dac93f8878819f17a426f4077809e48a4034406d8a720242034c04f03561e9c1bb801b00d2038c950810080d301dc02782ad003615bc23b87a700da4a841bb839300d102d63c0925080ef013c1b582ad24fe185c06783b5068a0d1c182807708a6013c1b582ad076a0e4c1bb80b4819f185c02782ad0da2033a080c947139102d600d92a1247a01a6338806880e301c40bf84488037006c183804e80ef05fc0c080970169006e00d804f055a11ec216836b076a0d242b1834b1d060e4c1bb81ab0202038c93f86d105160e8c902894709d201da0abc16d125d040600d8477085a158c027836b055a49fc145815708f611d48808fad076a114c44a83450201055e33c801b08ee002c02786d70ac60dac156927f0da20e8c16e83b506ee11ec90286710f7e14ac3d98947032a0f0c5c8410182fe060405ad0e510e901de36a8947110a2c9459392c7163501b65d98529086a124c1f987f51fb6153c0b1401b809e06ac3d38377068e01dc0ec90db06d60e8c0ab80e31c22098400d817f014e185c32c922108ca251c272871925d23e6200dc04f06d601dc0d587a7068e055c70882eb04c23dd412d920d01c60ddc93f828b0036088c036925718523ecc08085930b2202d40f284810cb238f4910870f0836251c2178b4083cb342c30b86650b8e0f9a00dc04f03561e9c1a3807706d6055c70882610d7a17ec02781ab0f4e0d1c03b836b02ae3844130801b241a0ddc0ec90db0516185c1f986110c6a038c1b5927f035609e4327890f03ca172a13cd2210c2a251c351857082af013c2b787a706960d1c1a2856306d601dc93f81d921b60a2c255817f0302025c053809f21ca209c224801d07ea10d486c8bb302ae181c824849d09c609e42d384c1079912ae02787a706d601dc93f81d90c42217425f90b3095512fe2b1925711863f52255c04f0ade076403b86210be2238c2b181ab09021e9c1a5836b24fe342c86d828b0446225430580db0c0e10d424e85330a6a12fc2c084ab09c605244b28960897f013c0d5856f0f4e0ddc1a5836b00ee49fc0ec90db05160f3425f81491d5e1c642c192e90a3a13f471b8b9f01ce2d0a2f8c5631766124c294843508ba1fd426f80db0a9f081444a451d8ca214ec60944ab8b4e171c5d341d983b21adc027836b00ee0ed41c981d90bca49fc0d5828b1c2e3b443128f8507e638bc272849703cb05240f241d9809e0dac03b927f0ac601dc027854f0d1622bc0ec851d093a12ac0bf846309c112ae34582231f66217435984aa8a9f013c03b86bf0ade385c76885f10a9e088a2f8c5f108763ecc42e84aa8d7f013c03b87fe89570dac35f42c99f421e542a491108403080425582c9040622620f2d24d0daa079444284f91e9e1d0a2e3c77b0a923bb2225c77d089507960f285c68e8719443a192630d762d5433b8b248e872e3c3d98b2a8dcf16ec94146df8a762a2225fd22112c213f43288553097e15c2328cb590f662ea22e5c18309ca051c61490b28b0709e470e860b1199010e02380430979153e05384928a9b158c16e44d38ac6))) (q (q (ReplayFast.packedGroup 6 0x2de05b84a1051e04e453a891301760e5c16492d314ee0e9c5454139844604e4290851d154114861b9809105fa14dc31a887b152904e637e919503aa46ec95681391295088e25082231536169432e422386f612844c2891301760e5c5848adf155e14e41d340b7851e088c05b89cd139e272c94988471e920a7c2f889e4816f088c147852114ea0dc437e85f114b62a2c19a92ab14fa14dc05580b714fd17c637e83710d2d14862f885211542297419a85d7152517c61b886fd0be21a5e0708f8119e6346a2f8c59714e60cd42738ae4874f1c8c9744223851e088c53a8a8514b61a242738a8b05924aaa111c28f0be20e8c11180c115360e9c34f865d89d62a521d3ca5d15424a4c4238f491cb213ac54686bf1529088e54d85d304460dec52e8aa1074e2a522f8c37b074617c434485d3248e29b4060853506be31822f8c3a30be2030432e868f8a6a491a05bc5a9239e465c05b465d8cba29b49558b088cbb15441bd86490ae2317c442835f1e92195e5398e5914bd17c61bd87a9111629b45848aeb074f0d7c2a982f38a6e317a147c2f3051e0e9c25085f114e90e9e179828f14ea0e8c38b837b077e211c7a4829f153e14ec63290ad0182174c5b1428f851e128400d836f103e107c2a892d30b5e48141d3863186c2317a1d3c571110a2c3c5f48a88851f0e9c3fc86a507460ae43188a89051e21cc2a88c6504d20de45ad428f922e05a4397828f14ed18c61d386310ba615444394631831a472c49d9221240a050c3818950874f0e9c8e5837b0756211c7a4829f161e14ec8568a7285e70bcc5428d01074f2a2448e8a8a85e70bcc25083a70be1181639592868be30dec6328a9e8b5f1c0c784903f0eea1dbc1629278883f0e7c20f8504874f0bcc250837b0b5e0e9c2f845af86f616bc2f8cc65160d16be1bd8c6508f62c3c91083bb0e0621648c9871914490eee2758aee85e70bcc4e782f322c20dec2d78a37075614ec85c88e7108e1b6c20e8f490be2174c43984eb077628c22f8ca3923124aba1d3d1b9074d16be4e589e304f216b623d89d685e70bcc54d8d01153e247455042f385e634048e583bf1092208c5368b070f222b7c2e9887309d62bac1ddc3bb0b510bce1d185ad057234346848ed923962c241df88471e920dec95787190b620bcc5c0853b250242e2179c229107a0bcc55745ad8b5a11ec8e583bf1092208c5878a730f222b922d6c5ad10e6154c8e583bf108e3d2472c92af0e3216c449d853b156516b62a9837b0ace05a48e583bf108e3d2495787191d5e481462f4397873e0e5a2cbc09105fa14d431a830c8a43154c048903b127e14dc31a835b06be21ec5af44e78a96491a19bc33720e113461cc873102c2409200ac015002205e21aac77b05423dc2163c33d113504ee163813b213501fe244807e86170544185828880ff06c403f430d86e23e82180c7190f9d0a1662387e10df6374c19e833b0f86193414280250f5617943b542ff85fe193432e84d10d0a1bd432b42ff8a964ac486b87050e0e1a7418642b7873a311c15b82ff067a0c04297883f00490c0637687c2856f164434e872680ff11f403f42758f2e3e842e1835484931974382422784524a4c4128248831320c43dd82270311099e1a2822d869a0b1443541fb84721672062c2b7014609d203fcadd157e01fc0628afd06fe045458041f183f6043e0fe8520818b2afc03f81f1045a0312010c6fd0f72043c01091ba845b1e9c0d48a51155a47a4579825115320d7418f822c84a340c4087422d8ac60dcc1bf83a9108e3ad424e870e8043008409f40c58352294413384e706fe294467e825114d62ab491f884710920c044118841045a0312273c7c5069a1baa0f8c07f035207c457e81a914a2028c2738a828a430abc1b981d505823f2c17186f50272078a273c55b06fe19dc49f90e1065e0d7446e8a99105a4a2c85a41f195062bf467e91d7127d07861b9823304ba3df41ce877d23320784273869d0d2e07c428f860486530b041b98741065206fc49b4237846e18c20c4c3730311043e1508233021d12fe27289410d1e3e8213bc5ad0fc2418c19d8fe7236d04fe09c813f003908d668d86fd0c9e16bc3b741cf873a09dc28b90ef0f5a1a5c2d7410f8f72073a086c2a104660e741b983c1021a043c7be82eb0502254c29782030b2d04d624b8786810b433c39880850a42145c34e8697097e009437c90990f2501fe55f81a900fe294457e8b0106fa4554484407f80fe2afa078c23501e101fe2f886d916062ab409a807f15fe0c8c3ee413595fa0944535835f026a2bfc14c872f01120b7419d876b1fce1e5209ac72102691b666628b028be31ed455f81a90f8114767c683731932147449c83450db21fec2f887948db3146432789530f1e16bc36c47dd855e3b623e0ca5115e62ab40978a9910fe2ba42778aff0dfa13bc57f813709da2b3a3dac7b522b62c0a3dacb0315e62bfc1aa858b0b0e16243da8953120e2ee23dac1a9157e29441288afd15fe29ac95c8721909a1f249098483159d077e0ef801c8bb30f246de41d9a1c20d7419281d8878b0dc433341d983b2238213fc723112d07961af90ea80eb0dec18f82bd00ea0792115c27f061106f61538d5e818b3d2475090dd0bb23d3c931914900c21c840a58301037a08ac1e280c301891e6e22e84d88d23) (ReplayFast.packedGroup 6 0xc3c241885901772bac27b8ad081370e5c10280b30136056c1c880bb061d13562418858817702ec241885909aa0d847b784f715dd1356910828681771bf44458c7b249a1ecc05d8483249a02443d1439187220dec2c243918dfa31ec445867f012229620adc56f08fa06da075ca3f0412295a04dc397040a02cc52384ff0f222f8c3938be3072240c41c385550e5e15c444288891e9e1f240ce8149128a13941fb80eb02b603c409f801d0136060a075c72f0cd61354338869501d62e3226ac72f0ac6482426a834506760d1c8b380eb004a49d43b847918dfa222c63d92990e4f024456343918aaa006c3938be30f6627c450b839114391c9e00d83870dfa222c63d92990f6627c450b8139143d13fe23e872484030dc43fd8200872f081439283970e4e2af41c3855509fe47d41d5884f10de3a8c23e8ada89ff0e5c3938abd0aaa2bdc8ec80b7048e2b6c27f8aaa8e4f08141cb87250e4e1e3c3c887a68f6b22c43d5c00b0a991e9e58284fd09062b423c8c38708fa1e4427e848310d20acc564479195c20acc585478f958613f43a2c483156d1c9e39387248e8314dc57547279116120c463410f855e075405190b31fb2043a1cbc0b3149e02cc1028725072e291c36b8a5286af23141ab854c8daf0dec23e858594960acc52b43978166222c964420594ea029605280b3040a1b5c0d88a410b0a12841b484eb0e4e0e5a395c2c11e11161639585850e82290217ec36905fa3c223a0c5550d4a296c545890d0c71161639587410e562c44593858516451cae5208a8915161e1c29b867d0e32180a36bc2050dae081405280b3072606c40e28745025a47342a8872a8e8b1d143c3ca891c1629fa3a2ca41038a1d14544823f14ed1d1629b893315011c9e1608f0914fd1aee0ea91ce869b028c85a42e5a34e0a22102c2e501660d32062c0c501460814893434d948217e453c42e5814a02cc1a682e515110f0e1be88a485cb21fc48982c914821c9c1728a7f09d62a02172c2e506fa155411a891305922a2c53e8a771d460f0c35d867d110a052433887191e9e1d12393c55512262e5c5ca8ea3110a3d3c3938b9d0716498c33e87bf02921c64338874509d62e623a2d209032e23d2393c6fd047e31ec8d0434d814a0d34544870586e21f821a6c0b3069a29021cbca8b23d229da1a6c34d14f10b9637e837105821cdc26182e504161dc21a6c7270c52296a052ca87014a06c438280b3072e296c1a68a410aaa1e0c4548a7d09e621cc458928c8e831554395ca5b04d22a12052ca8701660e5c5208a7906fa0d8449884f91e9e3d040a48a7f0e4a4a340a180a4872f2a241cb8741174613ac395474189e62a021cbc397150d1cae43f8ba08e4f14dc53f472581660c3a284c50925711c5e3a283190bee13922bec5370c510bf61a2857c81670bf405981ab14f111ce5458a8514b6161454442fd83560bf40598a8e883f2a7c52e826915350bf60d481ab01660bf423980c109e6107c561465389e62b0a239c90b02d2194c47b847301c1194e0d585d98ba612ce56184f91575115e259811a85fb06a405981ab05f90c3627584f315d90bf622b89d315860bf455c85d900360c322ecca6121ce2b1427984f9157a222c55d42fd88ae0bf42cbc01b0a972b0c186c4f315790bf65638a610b2e2b142a5847b05fa0c322cbc65308f62b0222bcac70e2e139c22b85971581115e55c86fd06e2274c4c287a90b5e346c923922714c2037c55d8457156e030c2ec42fd85fa2b0238bcac713a62b1438b801b06de2af42d7872189d62aea38bca610ca6439c560847b15711c3e38d8ab085fb18d417e46eb93be278c4e586538ca60a7a331c9df13c608244e543b187120a7c84b8b04816706a4059413d952e13c454841398aa619dc32088d482533f4409e81291fd902de27984fd23b2465c56640b3816629d405980b7076204e22c7c54b0cc60c321d8ca8707461a5c1cbc88b069b13e453f4139816602dc09c83b106de06341cb839f1a02038434d917700361c941a684a10aa21a542b58a89150a14ec1b084f9017e317c53f8a7d06f2140c0a18a77246e163a1d8c3971a02038433891cb14b62a241d88a84872f2a241cb8a8a827302dc54380b3816602dc09c8a9d0dd61c1627984a08dd70e8c52e9293109e21bc27c8a950d2e1dec0c6881b10c6242c54986cb15411a7629d8a9e816704e405b80b3094219762798a9c816704e41d180b7153a1974070839f06ea13cc0608169198a242c059847305064b0232eca9f15420e5e29d83b882730e5c09c80b70746278427984f90182222c4ec4397872e04e405b865d094213cc34e46d989d62bc234ec4a109d62bb232ec7090fed0e5e09c80b7072e197434e86d91a0213e456c8a67066a2baa36cc4f90d3f493457892ab14cd1a7632e83a311161a5e27980c08cbb49ac1df884f10de2b843658a6f161a0cd46808b048be314e45704397816e0e5c09c452189f22baa1cbc87f051f11dc46342438a6e2bb209cc0b7027212848ed822386f6319209cc37b016e04e41118c6510e5088e1bd813904861b6c29d8169123a088c147890306562bc2147c32b1619088e0b48143092e11ac2608fed1c7a469209cc13923b621ca09cc56b02d204e41958b0e82730dec8e583ab109e21bc4238f490aa64abc38c8eaf240a15c205dc09113c9)) (q (ReplayFast.packedGroup 6 0x24ac55441f9861a13e41e98431123613e45868537016e155426740b7817602dc0fc87a90c921a2455e822d154507e625980b786e24862055c55501760dc405b81f906be0df418086fd047615f45788aa9247e21448f488471d462b9c2948ad924120fd412487d301550c061be849315e22bb491f88471e9216548398ea115ce0c04554449386be14dc27c92a7161908ee1b8877b02ca15ca0fcc0b7017608ec5758af1157607e4347849283f30e3c2aa80bb054a07e44428ea3051e2b6211dc0bb06e208ec2978f9b158114be29b84938aaa15c444487c907bb1bf468d86350d5e17ec3ba423b816e12cc1c782a504750bfe27c8b04847714dc05d80550daa22140fc84f9161907e67a48f4f0642180411c823b03f207dc0df813f05cd0ade3068770816f155405d81e5056e0df42be8aed247e213c4378ea315b20bfc05b42b785622aec02a856f056e040c33142b78176079425984f9036227820f2c39d0dfa491c15b8d1b0a2e33cc7e340bb80aa02ec51f83dd03ca02ec34a89cb14e606c448e8a6087bb02ec1ee8a6709f229bc31d849189d629a21eec1e50aaa02ec34a89cb14da06c453091cb017e0e4623e8a64862b27d41c889f109d607144ed41e594e202ee34a920500aa02ec52b92c9149a272427584f70362293c5248a470a5e124c26f90ad0922294a05dc0bb03ca2bbc27b848115a9079618a80bb07a22d742aa920506ce07945788abb07ba2b2c2788ae70a5e133c55443dd81761a540f2849113b107961b380bb062a2d742aa8695240a13ac27b83dd03ca124456b8acd0a5e2a94267c8510ae1079627584f707ba27944ed852f13a207942d643dd87a2120455b40bb8d2a02ec4f18aef09ee120c56a40bb862a2d7434a9205099e06c41ee837d215a02ec5848aeb09d62bd42978aaf03ca148623b8ade87bb0f7456044cf8aaa09a44ef43158aaa1a5446384cf092211b41b388c70a4202fc23b83148a43148458246c3851221ca355c1c5036d1a56081867580aa15bc331c2b1036d1966575826915dd188e27588728c2f2c3c9558ac48c2311ec572459b89be0eaa297c7370f9d124e904872f201645e4297446b96ba2962218d1d9061a2bda20aca6709f229ba1eacb5d14e50f3e2758a6685d73ed496842d189e629ba14bc53b14e1037606e8aba842b11ac564420b89e213cc56981fb88ee2b820edc617238a2c520b8cb5d167505460a8844882cb0b040b5813f01ab06440b8405583522d748c1816501be0b7c66f8d8b23a605fc2ce867503b6015406a86f10e060aa4311927681ab0b7c0b280df23a6167433a8d8b02fe01542e481db079e337c07f81ab073615bc06a86f707aa0a5c2494165873607ec07f82df1b1605fc8ea81650afe1bc479082e905ce082c10a82908553105411041fb83560b7c66f8d8b02fe1d2c0b281fb05d207742bf921101a907ee66f81ab05a203520b2c2df02ca337c2b580ff073647cc23b8e811cf63d5c0fd829a852f0aa414b42618a762c2a06ac30d0181034e73a84cb1ded009e3be839d23320dbc15080d31a16009a069c36f04660a8406a80cd033e098417580d300390f4e558892b15622c341e98af6845b47a4563414595e247a455440cd847203bc21880cd1c81034e079822c813b034c00e83d9028a027402a458995f20a2455942498b0e1624124441591661dca1f5c6110c360092168c70b0dee15fa158c3691f35067e150823306de32320bbc77d0ad23faa04dc0b3040a026c04a8a4f02ee25640cf417782ee06c4439419f8f6606c44ed417789ce02dc57b4095813605dc04a81b10166081415883eb003614e43d989cb003614e42b187b324520e1c2aa86590b363d3c7a48529033e067475082d101c6052438c86711d5e10542678fad0d821b0c3b9459b91921e621f5c2b110fe1ea429c8726856306c41f5801b05610fae43f87a9259102561028095013605dc1f581b10a721ecc4ef806d13c90fae10281770a7202543d9855501360fac0d8801b0b36221c751459b9196198a1f5c565072620440d887ad0ce21cfc4ef8ea311121f2435586350401025604d8177040a02cc0d8801b02720254158c9c9147e439c52b4139947e296452983890271025600d84390726159448b809482ef026c0d882b1040a05dc23d83eb10fe1ea418a44cf8cfe2762158c09b03620ac218acae109f22b62158c1770136081418a82b1099e4884445924c899f1ecc5148091145d0ac610282b107d748843d989d68563245c2b283930036025625d859b102214643d6873f0e721a1c26786950402077404a82e903020ac41104315840a026c0bb831507d61ed4902801b0f661bac4f243eb813605dc102831509ce222c1f5853725422bc48f38aea87d71ecc1f54315840a1df40e28565062a153490287278e4e1e463d989d88e4f1ecc33fc4f913c116163d989e282ef026c10280b30b0a292c23d864302b6071452c8477012205dc5a54585949611ec2c28a4b0f6a056c0488b5509f22d2a2c2ca4b14b21df423b854d118d03ae0758a528137026c0598489061d13fe241928e872f2b0c27e8ab6872327d427c89f8856714ec52b415b8a6e293204dc09b15ea026c1cb82050166056c527838707222af457c82b315b50e464ac8abd072208d40488afa872325643148a6882b7026c23e80c0813702cc1cb809b09fe) (q (ReplayFast.packedGroup 6 0xeb41df8325150d04764e589cd06f64a4c42388291c4619c408e867e83ef06ac0d484eb018107765ae81c7838e015454a8a6715e20d8c2a981f703562aec34f8cdf14fe24fc0ee41f7838e07dc0fcc1ab157507de0e38ae715e2154c5338055152a1a7c1bf80bb247e2aa44238f49230629fc80e81dd88f62baa0e3c1c7028a14dc0d58a79158e02442ef8ac0838f0514059835d038e07dc85e80e30756211c424882903ba1444289855314e6114c54541f7828a02cc0ee85110a26154c5398ab500ea2a2a0eec1450166071c1ae82f283b7184458441c786f60dfc5454145835206ac2758cdf0181031632b80ef018a03ce5638e59154503be5508e59151903164799291156902ee72c8f4311e502ae18f832515610276391870e80ab02ac29a80bb013a0b3c02a80b3248e0aca055c0bb059e015404d80b309d629341678055013613c407780c5014a02ac11480bb013a154405981430e06473c0e380f306f64aa2079cb3916620ecc8378b3281df0b3c02a809b09d6031405580bb013a02cc0528a4d239e49840e38635044e291a066c4eb149903161678055015602ec04e809b0aa202cc06680c505fa04a2062c2cf00aa026c27580bb01662932055c0bb059e02aa05dc0f3013a02ec902922102861c0c837800d1f9902ee07982cf00aa02941c3809d0136154405d80c509e213ac077814511ca0b0c0a4819d0ffa3d3c465884725262b141048ac0828b2aec5658aef215a42e457581378db6489a077c2cf00aa1c94062c0c5059e027402a809b014a0da41c983b5036213ac0ee8790818b02ec07982cf00aa026c06284f109d603bc1b38287013a2aec0ed8ab681df027457781db15a9031605d80f3059e027402a809b014a0da406282c1071a3c2427581b115de2bc44ec836704e1031604e82cf00aa026c27580c505fa0512062c2cf00aa026c2758369017603cc04e80a5028a473c78481c7057606c41148387030e16143bb83670f7620f43fe88210512437c35c8a12817703cc1678055014a0e1c04e809b0aa2131405d80c509ba1cc40a4819d09e23d3c42380ef026e472c1d5413783f21fac5b540ef896e0da493f820f230d031605d80f3059e0154052809d0136154426280b30ade03bc27884eb026e0314533413783ee472c1058703026e2dcc3638b74841708b449f8b7883ef07e45b581db8e0604da077c2c1059e027402a809b06d23c241e740bb81de03cc1678055014a0e1c04d8551098a02cc2b781db03ee02ec8e581b7058605243e841f789d613140fc8b7b05ca2d9a0edc2cf013a015405283a306d20e4c1da81b103b6077638186dd239d076e3d9831481df02741678055013602cc2b781dd03b603bc062c7b1018a06da0edc2cf013a015404d80a501de076c38184f105861dbc09b81490e3238d45ba41dd859e015404e809b03ba0bf407741dd859e015404d80a50362076e0ed91e913de479c5b441db8f6627f2079c09d0d1e02741678055013603cc43f86890c9205e6275814481e703cc066809d059e015404d8551014a13ac0bc8247047e2bc457586a1157505e6167805501360274275870512662aa20b8cbf7203a2fe2079c2cf00aa026c275809d0e0a299a077c4c5049208b2066c2cf013a015404d84c5248e147c28b84e71a361bf43bd876f0eea18647f388110c3e0bd433485990c5a143c3a8409d813a0b3c02a80b314aa0b3c02a84f3013502ae02a80b3147d02761678055013613cc055809d014a03348ed8ac304f2082a066c2cf00aa0b4404d40ab836202741678055013602942798b0b03a6278204ec87f059e0154186809a80ab15bc02a80ab013a033433a81b101de291c0798a3f0566295c5228379215a122452940f38286091c445828d0af60b0c0799244819b02740558055019a295443f82b314ae0ee4235416d81be474a066c09d00aa03340d88a46819b027402a80cd02e221cc2a8816d07a2291a0b6ca3f0253295c1348a52819b033423d80550156027451f888b0203295c4e48a4b03b60a2a066c0ab1116027402a82b1020102760558675013a03cc16180ef0e060154066817902520772079c2a702861c0c17380f303ee3ca414883451e11033632184d4813b19d4077817104760a5c0558675013a479429d80cd15ee24cc55840cd815619d40b8823b052e02748f2835f06fa24c47a78f4102920b0a04ec35f06fa155481882c3029205b47a084490ffa3d3c46582631262220c57080cd01390a5e055823b14de21fc14b8a7107720f52161c0a3224d08ee0558675036215540a180a301de2984551854b0706222c0c18ac5029206743fe8397119649644418ab883cb29bc0dec4f314d103be15382c103ea0b6c0b58f73003a03bc11c81bc83bb04dc42c4195a44215c20b8c0ab0e12050c1768e85234a0b9c1a282c5058607742bf80fd1fed04065898b39166a05c413440bb96ca24cc5b740b7832a2dda055c055015628fc05d80b703ca02ec05b823b0dfa02ac08087a9045a0034913824916e1040605b80ab0176299c29b84eb020229a2124c4eb23d22d9a116cb7d09d62dfa0fccb6d09d62dba080c5550ae2491c28b8519110a222475a87c907ba2e0a05bc415015702ac02a815b01764b240f2823b14b229143018385020102ae05d80ab016e1bf444640b7815602dc1af8431123607e45768af107b6) (ReplayFast.packedGroup 6 0x8fc1248f4f1e92498c75081490e321dbc3b986130e2a1b3c7fa424991921c4a11fc055152108ee03a8007041207ec27b853706da486411d822d149108ee10489d483f713dc11d8a4903f62b4211dc4f70a6e0db44ea8a491f3608b63d98a7a844f2a7c4e78915148607dc550420b8d7a2a9a104c1b100e907ee2aa826915a907e61dd8af881d3030c32081f90216041c0d7805901d107e61988ea283ef155413487b30c7106e695c81b9108d077631f8c0283730e2c430403d807a06e41f281ec82c30e2c1c38b9c8277058409d41778f9a1a2a03ac0070ade01d40db4151857a313414440f7a4422b8c57283b915c101d6244807481d705dc102407580ea2b0407b807501d611f42aa8055151e298455c86411d461e2c4448ac50f921abc2fd90631586484c3a2414788fa2ae2075c14700eb01d40758a6d06be11f441b8ade81d703ac03a80f70aaa01540ee8a5d02a23a8c1c841dd8aaa0d7c95c8847109e3d3c4378f411d46052423e8a7d127e2b940ee8adb106a13fa0eec4f305122b848ad8aa682731ab442340eb827203ac03a855514da2b7c2848ea2827303ac07b813915ea12343d5413989e2123456840eb80ea03dc23e855500aa03ac5328a5d02a23a8a075c5552572211c424884f1e9e3d24465886f1e8208247518ae3152603ac56d86ad09062b9487e928e81d7132c07592af15c903ae279812f15c20214553407581ee001c0ee8a5301d601540038a4306ba068c51f8a4b148204e449d85110a26154403a8a4f0c962912075c007147e2904949884710923d24465829f01d629643bd828514aa13cc2a68a4e83bb11f400381a300aa290c0e1846a81c313f407041c78a722b7a0d1c539149505de5408f5b150d05461ae83c2828f001c52340f781ee2aec27b80f70e8904967a78f4910da498a08dc31f02a103de07b847d249a046c08ec35d050d046e02a862914b9044e23b8a6281f711dc56a40f7800e293427b80e189062922015c147031e0492003c1ab000e3404003802b08d20382015c02b023606a40038b5d0166242c089855109e617c42b8820b158500ae003811d0056059c26890bd0812027c0a08182805706a408d856f023a001c5ae83bd0226154415c8277244200ac06f817701c603ec07b81a310ce07cc6064177a2ca1882015c02b13a505a644889e0823704740c688c5023a001c2b6818d0a06013c1cf917701c21a6c1d7832a809f0e7c02780998dfe1412027c18d0a8e05dc24d839f12a214ac4a5402b80aa1d0c41d8c5e800f06ac04c804f000e06a408e818d0182159c0b4849709c23abc2f9892f19be00ac05992210e32154c2b88a2525d2221c1c488d711962e6c39b90e91585013e0d58a730132063408e80070352030424b856702d2138475785f3125e00ac66f804f161e2a2c8738ae48057125c01585c68133001c0d4811d031a2314089407982ce42f409d80f701f607cc04c4007800e046c5328a730a7206ac02a8a5d03862982003c1ab000e046c02a81c700f2194c7ad85f12555001e0d5811b000e154408e8055038e0774910861711522b949558ab883bb0d8c2a885b30e321afc0ee81f715722a8c29c92ea83ef02ec3cf92aa83bb2b945638ab50a721d1a0e3ca93151e224c550411b88f6001a07fcf5b01762ac2062c48b15a9013e0d489e4800f06ac07f80070326013c0628adf14da224c56040c5800e03fc0c9804f035615440d4805502363a8c03688851112223c7a487e90f9a031485e918301c6172c083411b94ca2a4c55c8363017624fc553918314f903fe0d4805503564a844f289cf0386274a040c9e513be272c4eb85b51399013e7cc8a7316120cd457240078356001c08e8055009e020403c811b0ca6015407f837f0aa20d7c91f893f108e3d2484b8a8723062ac20afc9e5139e274c7ad89e0809f15440d48055009e04c40af8ac1155e2c1c0b3918312020ae473a415f82be29841348ac482bf04c449f891d08e6053e8c18ab2826329cc5848269161d046e54d8b051eb62b0207fca5d1eb629ba03cc4f31619001e0038055035607742798b0d01762b0a003c2ef087213140d4811d0946063402a81ab0ad610b40ee80790572343c27880ff096a115c76f8e49079600f442d885f1f461f640988007029e39d40bf8ff91b2103fe687818d0ad6140c262852b1dea24b407f80d322c61d442f991f281ff05ec76c82d71c9102060c6856b0a061dec37d811b0a5624b40af901b06760d1c450887b01fe193422a84c1004a3e2c0c081f307f245bc21d808082bf1dec2b5818d0df614ac496817b0b3a130407f833f089e3e2a07fc44d10f501e60c6856b0a0606ac1cd80ff05be362c0af82cd03ee0dd403c86ff038e15fc1ec847723e6482c91188090ee501e626080790eea0f5c307852483ef362c16f86fb0a5613042ce844f23a507761778aa114ba03bc54783852481071e88386ef073606340af817f20b63d942d1860f055105165598e0b1545047608e81f903ba04740e3814503ee242c0718a6701662bb453f8325128619c407041f7828a06a41868112828b071c2e981dd023a071c0d4811314ce15444ec80b306ba29fc1bd8d0115d60cd462f92d70bae481208ec1f70356071c2ec81f7038e174c20a81450352071c0fb890b01c604742e98d0109f22c1419a81fb118d082e1ae888f0f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2640038a3f04121edc53980e910e6442c3d540e9810213c40894099810201d4001877b1c1629bc2a681bc810302642408080810b2b9422d8a8a8103040404081db0412278c096866b01be2b8c3368dc4810304a40018099010a01d40408b0b161e06c4279910b10e50206094809907fa021400184a300aa082409680e901022c1488584f315e9020602a8003094601d4042809907fa04a4104812d01d20db404091e7221605542798f9b150105562aa85f115ee05162b88131824a2212040c0550006128c042809907fa04a4104812d01d2037c2aa89e1254202048e985cf13b6125c3d281410b0503a62aa89e515422c245728ea3110e222441187e901d104b623b809882530264240808500ea000c705855502521edc0984129810a155404c8129115209a42904129841201d40018e0b010a04a404c83a3160e479c544910b10e647a40f481448253082403a80031c16026404292a113c604a491384670db61c6496888c91e9e3d2475089e50d06071436189d08253000c03a8e0b0412278c4ef8055139e0264042855508ee1e2c4eb4099810a155404c8129025a22a423d8ac8825b04a429d878301320824042855500ea001c02a812d0ae2221c465815502ba48a4113415d90e225540fb864682ab273c43889e0825b04a429d80850aaa003436d82ea82530264104808500ea04a44ea8ad5238e037c5648539018608b41558db882530264094886900ea0ad410480850aaa000c02a836d238e15241da879721c60ddc37981c10c1638542fb83e70c12020c0c08c69097a45bc07189471afa4a82094c0750006021404c8e0b0c3e1dcc38c812924522c3a094c38b25d211ec3284099820201d410480850006015404c8a9115a2275456a83631c161524569812912522b5a094d1e714f60e3c15281e902aa2a9204cc07504120214001809909fa2c14585836d0a9204a44948b0c825327848f38f9b150d026603a8003010a08242aa80551c162a7c1b1812902620e4c04c800c8253382c4f18b07001615541d191e715120e3c15281e9028a05d48f4888510e615340ca41018f0614ec10480850aaa09a44ef894d03ee09345ae8130810b02142408007149213f40808085245201d2080c00714aa001c524800700ea000c70582b3001a1b6c08088d125a2295a080c007056621bc3598570810b02141048003000e295c11f812902021df42a8854d025902160038a530006152403a8929000e01d40018209139201545218e0b14aa1dec04283fd094629642a984f3149e057446c88dd10461fa4074854d149505762a9901d20e62904522816f02b902161148085041201d4003823b10e6071452a84fd149108ee2a88128845302140edc07508e2000a042c007047e01d400380031492382c27e8a54800702140018a66810b021400180750362076c4e585370f6607ee5ae8a5a83b7000c0428a730a6e15542b8888509ee298c1f98490810b001c51f8003810a000c03a8007149a076c0fd82292452471c926836d15da2bc41c587b325d229fc38e82ab24fe2aa20fdc007000629342aa8659000601d404281fb04762bb429a84bb23b108ee0038003149a076c3d98b5d14fd07ee0038003010a29340fd828f249907ee57886d50cfa2bb4442871b15ce0fcc46340858006082403a8007010a276452681fb04534814577822924522bc2114c93503ed07ee2aa8658810b000c03a80070f060db40ed8085238e4864526924d0f661e1a042c1db00ea000c0038a4d010a0714578836d0f062bac8f38f9b0f0d021600380750006076c52681fb0aaa2b9c0428f4f110a1d542b840858f06202c1448787010a2aa20fdc0750006001c52681fb0aaa2bc45738125110a15c423b865083f72b2c2788ae683b7000c10489d8800708a40ed824903f601d411d80031dc6232413184f907e6191a131c0072591000e00181db09f22c2a114c0030412188a0edc1fb049201d4913800300aa18741ac85c30db6119c38c86a50a6e0824003822906ce1e244648f4909d621cc0e2847b01be098c13885551d4222a40ed4271a38a41b452542638a6e0d9c91386db0f1223247a484670e32272475089e4845307ec1248075244e000c02a861d06b2170c23387190412001c4f184eb10e6295c11486930fe508a603a81c50a6e08a2124c00304c61554124846d04d20bfa124c003041201d4124820903f6000c13182710aaa04c413b8ee309d623241f9887284ef14dc13180030aaa04c403a820903f616142b88a89110a3d3c1f981e90b1109c62aa8055083d098e00392c90006082403a8007047e09260e28622847f185409442298f6608a2001c1fb090213e411f82490aaa14dc2b888851e9e1ecc0fd8003150e2d74586867d24c63da42184249800e000c1f6423f841219fc001c1fb041208fc1248002849b1ecc54242498aaa01d429b87b30ae222147a78249038a2d7454082891f221cc453b42498a6e1ecc1b68f911f361c64114c67d1515000e10481fb00aa08fc0038a4314a601d41d180070006154411481c5149d08a62a98f9880070d8c03a81fb06da14dc0038571110e208c7c88f9b148208a4048824d14b2292c3968002847f01d400389c909d6276c0e285550a6e15c444283f313c907ee0fd88c68477015427c8a9c83f7001c27b84eb00ea082402a81fb047621cc0e28ad71492) (ReplayFast.packedGroup 6 0x2cda0a8c00316160334010801b0d2d03365ae80cc824f01240fa8126819b00840ae8151019905760a380cd12521524186415995be277c542845b14a5054628e8002828f128400140cd8356000c0668021003621cc27984eb150e1edc53f40cd828e14ec0108003003621cc0a881590f6e1ecc06641598042006c43981d302ab13cc52a41518042000c00d8873004213cc27589e10f6e27620a3ca890042000c00d887314ae1614910847709e22b5209cc5eb063104b62bb85a6813b0274451410d84d6043208dc1ff0ee5043e0c38150821b0af41c1830a81d70a8c7c440e986ba1ad2044c299068a03a419d872f011212fc4a086f90f2d027604e8b0d0e3e2ad2070c47715ad03460758a78817f0d7449f40a391ae2e741c08bbc812b488492685a50be1008624481b100422b040d48a470aaa025405f80a30042000c28e878e8147025401081a9148e155456080a3017f2b143c5814681472b1c0518a7900da051a051c00306e62b1c1c58555054208cc0be8ab90a723a8c33e87bf128e221438c867101c63d3c253832102aa498c5518345157a052438e852909522b0c1fb80a2812b00840d48a470aaa2b040018a8f06de034423e8ab91d4622144438f4f1196025456280bf0c7a0cb46ed819d0db6052485f809b05122a8c26e903f09650256547800302b208d404a854a81a3000c0108a8f06de06a45238555158e034423e8ab91d4622147a484a701e6094455e40d1951e026c04a84f309d62b0c2d78aba804f408415b4021804e06a45298021023a14e423e8ade804f0084013811d021e0084013811d0a72142c1be8555030e0d740018373021a038423e924d05921f842f883ab064a211c42680d10892176c3e48aa702920af408d883d12b209b48f5821481c314e42aa847d01c1043600183730a72142c29a837d0aaa061c1ae82a1046605f4926812d15ca1f8408685f101562a9c4218449057a046c424814912b206242b28eaf0cbe2482096c003054208cc0be924d0a7215541ae8679154e046c479813912b103de49d8a890f1629f2070ca7d127e2b92051cffb01d2078a013c027035211f40d140278042009c05181a90dae2902051c003014606a428e80e114a9028e010802706ba028c2a981a914b1028e49d81a91481009e00181a9004e295c48e815c804f057411982a102fa292c2a98ea3111e19e40bb4021804e2a6c010809b025a026c00184eb0d762baa010c0270042028c583853b000603dc58283b9217e2c2207bc003217e009c00182a115360e94557802101462c1c1b0853b0aaa133c58440a39536028c04d80f7025b13cc58240f78006028c04d8235161247a45578247019713ac57540a3800605641aa8b09155e47a41288af4804f00841be8555004e028c29c8ea3110a221c7a78829119606742ff8149153e032c1028095127603dc2c4832f073248bc8db81e70ce204b2065c5551d46221c46585ff110a000c85f80031e9e2c3c25382510b11028e01380210aaa000c0518a9f0a760d84065893b0409032e48e81608147009c01080a3040a025406581750bf247920bac10f06fa15542fc8571110a3d3c0ce82ad0b11032e051809b00060dbc0ba85af019505d636c86c703f103de04885f9161d028e00180a3217e032e23e80f68147000c15083a5217e028c065810f88fa4882065c003217e15542b880cb08fa0f344288aa68197094457d40a380060dbc26285af02f1009e01085550006009c751888f0f9a032c102806d075a028c550851d153a0c8c54680d109f22a52068c3730a9209d2051c0210aaa009c75180cb040a14e449d8333065e01b41be88851e9e06740a4882917ca038c001818701360a24068810f0ad2028c16081750639028e41482af014621fc1a6903d1552079c2e685eb092a04b431285150ce210a48ee410f821e2ad2068c235156a091c36c40cb804215540138ea3110a3d2429c8be501c6000c1e080cb151a034454e907302c342fc55040d19e9e000c1e08a8d05122a5c0e78aa109061ab454884f71529032e001837301a2032c3dc81d5027e1b4c1714027800611f4549802701360584572823509e62b820bac5a1046e0ca20b0d1e9154e091c96a4027800605641aa8ae5154e47a41288ada804306a45298a430042026c0528551004e0acc52b83611275009e01080a501361544001847d149601b47518a59111e08d43e68a55075a0c8c1a681f114890086001802114ae0d840138a4b017e154c0aed0bf14b1009e013891d14b100860018233054205f40ac8355034629645228a250e3a008452a41598efa0a841ce80d12332078435b865f04ce342c7b64155910a221c7a488cb01e6464433c8ac4825b0dec13941298b26105a03ac52300e9044e1be816081a303440cf4095898a0252080c18f0be903c60c6815881d31ca438040818482020204dc2cf0135029616780a48197032c07840998e66065a002c02f000901d628d8316807714fc481400d80760742001c081000e026403a8a3f0aaa03a40018a7100aa29741b28571110e232c438878914de1b6c913800d14c501d600380810006015451f8555020201d4538410181020264532407594ba1e2c5364003810201d40018549125202640038a3f0aaa29cc70580e90ae2221435681e481d314e453240998102026453784fd0225026603a80030102)) (q (ReplayFast.packedGroup 6 0x2ce0278003012a0dcc27984eb09e22c345788ad7004f1bec43d865f0c9e07fc01340a58be2070a048c0bb155214dc0e14081919617fa03bc125108d01b611983950502094c1518233072a0a04075820300ee099412e4007817e0244052808100da001c36880b301a22a2429d81c281a301b453c40a580da0b242a9806d010202cc53c809b86fe036204ac021028d02460278a8b00db02fc06880a50aa60204059806d0a762574068806d014a024423d853b0129024604080b30206000c250806d09e62b0c052853b06ca0e2455c86cb25d2221c38c88cb25021e22036c1030006128404080a50aa602cc036809106ba24fc04d88471e9213ac23d80a502f22baa048c06d014a11ec00186d10d8a02445f5409581222b02036c103000612840528553010202cc036835d127e026c7ad884f10de035404a81c281ab000c06a84a080db040c00184a1014a01b456080e5158a169432940e58206000c39084a080db01b455c40d1814a020405980212542070c01089d2814b020405980a50a761e0c010817510e6154405f895d0195031602780210f0605d4439855115ca1e2c58440a5814a013c00186d1161d029604080b30042000c25080a50aa202144ae40bf83560202052c0810356032a042c04f0a722b92040c021010202145204081810a020405f80a508f60e2429d8003094203143f383a71489031648e80f6817f020423d80030942021404080bf02aa169452b40bf8102021400180a50712128405f80d1110a3d2472c80c5130a295a062c003018a1f9c0968b2c818b031452140d18d9613ac5a240c5911e1f346a68a46817f02140018155094102960528085817e155400184a1010a0574544853b028902160688003094202fc040845b09e202148f480c511de03942458aa50fce2ada072c45b0006128407390870e3213c407284671591039600184a110163d2c46f925308b62b82062c0c515c50216278804f01c20212068c00309424b8c2408080817f02fc04080e5028e04740688581000504762d2800281a31314068815c81cb000c05f8555010212842c085a5253e039408e80e7210e1c6c278812710ae0d7454e4127824e11dc5ed411d894216042d2929f009e057a072c555009e0474065885706ba2a82065c04f158d02fe05f8189028d02fe06580bf240a1eca065c9d9000613ac25040bf810215bc05f91c7036d02fe040856f0006128406580e509e602fc5434085809e0212072c17508b64b5a065c081000612842b792dd017f04b40db4081817e020452940bf828e039406580bf010204c41598091148104c6001899902a90396027808114b1032e04080a51482056c04840bf8102029452081a3012102960278a5881370d741df40818aaa020402a836f014a026c1c380bf01ca202c22d8f4b11be13ac278816b23d2425c09880cb160a3c242d482c10fbd04c602a836f009e2f2c0b8872b17f903964ef80bf8102029404d80bf23ce1ecc0e9853702b2054205fc09b00aa0dbc05f811d23d213cc4e8872b13c102fe04d84eb13b102060b28a85028e04c40bb8165017e063421c86df010247a41c58779040a15540c3857125d2251c06c87bf110a03943398f4f24c6133428a842b04622a2453b8a7906ca0e3419b418d831a059405f84f300062664543418d82ca06262758a7e82ef05740b2c0bf0262202c7a588df02ca479c0bb853b0e8205e600184a10762266458341778f6604c20b5c04f1611059609880bf0f66074c29b814702b313cc0ac804f00062c3c4cc8b0c82b3013c5784131939a04744ef92a1012102fe05f815902ba29f40ba8a8102621b2a0aec04f151505660ba81d310163d2c46f80e708b61554027815123ce421c5ff8bfb0e3613ac0018bfd045e05c20a8c45b009e2b9205fc555017e05441028a050f16280a0a8c9d7017e15540a8806d02b105460278a2f14161e2c51c40bf939a05740ba89db02ca05ac05f81511c1604740ac806d09d6289a08ec04f13c902fe2aa804f023a28bc50380bf145104762aa853902ee01b408e8a0882ef013c4ae8a0a82d7013c51d8a3500da28aa0b2c04f147a28dc0368a2c82bb05d49704151809e287c50c8a1700da2802093c15d143503560e384b8809f013c0938055164205e2066c36f01aa0594160902302d6077a027c0210006049c066804f02ed03362508551009e033434e815106fa18c454f40cd8042049c00181cf019905de5908a42819b013c06681750cba03020a8c04f019a054459481271642000a0a8c021019a064c18741278042013c059817681ef291c4e9845b1571013e0bc8d0102f20544010800309420624590835d0aa2013c49d8a84809f008400184a109d6062459081270a3a0d742a8818d009e03da0c6c93b14fd062600181270a3a4814027922082a305e40668021000612840a884eb0aa2049c5608abb0f16013c55c4151819a000c093851d1589049e010800302ee06340a88189000603340be8ac306ba05d406085f102a212e444787cd11e60efc093418d819a05f45618003019a05d4060855106ba05f41218151097224ec44787cd11e6049e54381271561062600d81ca82fb0084279814682f300840bb41278d22049a0bbc0cd061d05d600d800282a32d740ba8151019a0084001801b018213cc1118a8682eb03340b0c0210b2e000a0aecbe108b6) (q (ReplayFast.packedGroup 6 0x2b22096c12d108904d62ee900082672a8c38e8ac6826302bc55c412d916e014496f412b951e2a345508a9f070a0452093c0af13a904961ef85c50dd104762a18eec815f030c0364029805202ba08dc11b035a00a2064c7cb01920f8208dc1ad035202ba080c3730c9e20ba07fc18502f622aa07ec5ed07de164439a8139023503ee2a287d681ef48243b6872f0ee61dbc2de8686819717142b0406d80da28fc0d680ca81eb0c8c078c71d24cd01b6065806d090a29b2036c0f114c2032c0368a6f0366272c23c8a6506fa1a9408a8a710316297407a8a730ec22d7452f8a5b057204bc2378a6908d21db207ac0cb00da29bc0d989cb01e229841be847914ca0454538818b14ba0d741d5884d0f92211c7a4854508fe298c8f390dd1d42296c38c83b714ce0f2407a86350d4e3e843c9869906760cfc37c86ed19560f7c01285eb1e2d03d694286ae80db03c45308193019603f453680f501ee29cc07f85450366272c8f380fb14b6298c080884700da0c244958a5c82031ab427d8a6681ef032c07e8a6d01e229841be80f7019603d406a8a6708fe13ec53140ff819603f453680f114c20df407bca71022a03da07ac0cb14d203fc2ac80fd14da040452e80f514e6479c8f48a5b1256297a07ac1fb01e2298407a80ca820303c4530855906ba3d6c42b81fb14e503fe0d989ca81eb215c26d835b23960c8c07a40fd890a032a07dc47f019503de23c8a6481eb23e452f40f1836a032a077c75d1e6d03ae14d81a1063103962e58a7c81c3163457240b7816e038432081dc81c3199460040db8c0e2c5431f8b4881b319145a340d186a200041714021804202ba056c4ad015a3e94068406f895a01ba06ac4970a8a1dec2ae875b0c5e04d4299862b06821a142f1843d0bde4012001c0032149034600185008197000c53540af80062772055c0851eb10236001808d015e2a8a046c003155a06b4522800306fa2ab41d184970aba150c23f8479154a2a9c08a8ab3011a0244423884d15623ad43e492130fde2ad2046caa3011a2ac40018aad03162a341ae81ad24562912046c003155a15143a983ad01562a341b881ad148a023495c8ab514be035c100864f060902be0da8aac811b000c556879d148a151423f8485154a2abc03686ad09f62aa2036c847115a166c909835b21f5012e02584ab05b603f2025c04900960a7403681f503ae097c80785bb013e087a025c4ab0096095c14e81f50082086a036c6930091012e25580af053a01241198395011a01b412e845f0096094c06d82cb0d6d01b632a8d0b00d9023614e8049095607d411980f5015e217432d8e07214e167c0eb900f0b76087a00cc019086a0232062c4790f9502fe2dd900e816b1dfc3c080248167040c10540a58a8a17b204dc07307f502560018ace81231bec7808dd280ff000c03f408f800606cc03f405b8d5e072402d4085816a0d4a03cc44f20ad01de3af87631da500a6001802880ab0dfc84b404f818619041254021800604ca00dc3fd011d001e2ac885680070214048891d010a000c02a8021003602541b7804f000e396446f886f09d61b2c279807715de16bc5854077800601542c7887f15b1001e04280910006015400382330042006c03b839b00f22acc2c78aa70a724a9433891688123024429d80850006015400382330042006c03b839b00f2025490d80a515450246042800300aa001c1198021003601dc1cd8079012a486c5628aa30b1e0e14391816315710216042809106c214ec0018055000e08cc010801b00ee0e6c03c80950aa2013c3a38ab48123000c02a80072436032a042c00300aa001c1198021003601dc1cd8079012a154490d836f009e2c3c5638ab501e2163c0428571111e1f341d6832303aa0a743488b0d1e8e096c37e924b04cd01e61b7881f2152059c2d8812b23f501de001802100aa001c90d830e804f1dec08080cc8007008401380910006001c03b81ab00f214ec2238a42812301dc03c8027123a2a3a03cc091004e2a7c03c8e0b02fa2a7203cc027151e013c55080910006025400d86d1027a2a4c29c86cb144a22143918125151a01e4521409180ee009c54a8007004e013c2a985370ae222147a4809501de000c2b791831486111c0db4077804e013c5504027812a13c40018027000e01dc04880fb0a76026c0d58477088e292204dc0fb0a7611dc05f4091812a13c402780e080ef02542788551000601dc013800724420244059809b06d648640d58571110a0494525878b14a502fe0e18ab6813702542788091244215442b888851e92049405f8551009e026c07940bf800e460c0e18a46816702542788091000e2b8c36588851e92049472c814f14ad024691080950aa2013c56b8b0f06ca03142b88887119604dc3c440778122009c04a84f304c215440278b0d0ae22214092807681230584013804f012a13cc13087da804f009c1b68007071e47fc001407783562952013c027016601dc001809501fe02ec1bf8553012226643cf80d880ef02cc0138076814b0e141d3407782c2013c001809509d603cc55d88df133221bc3658ab8804f00840a384f109d602cc0038003014a009c1ae837f045e0eac03b91831499009e1b98abb004e2ada052c4f301662b0c36880a4816702cc0278ab5158e0de40278003012a154427984eb161a2bc44cc808501b1) (ReplayFast.packedGroup 6 0x63e1a587bc82df118c14a40cd884e03320b4c47f005104e623c802881cb39e42648f0281b300fc31240cb9cf600443f140c98eb206c205bc3390889010e24f834e807305bc08d8029011e06d4021871708f2121426985750362002c09c803902d202dc06580c9032a0604106809f1baa0c6433781af031e06b2065c0cb1dde05c476f40b780ae19ac15c8ef1016e3bbc6dc841d01b2043c76780e482d306d4242857508f2158c220804b00eb0dcc8558fa112a61b3422c404b8016015c15c817908ba342c26c84d702d236d40b88db2807305bc0148485036204e4005857508f21c5c021804b088206cc02b91d321f207d415f8039058e01d406641b3809600a40d8800b0aea05bc38b856301120dcc2868fa109c61cf44a9404b82de00a424281b1027211e4021804b00ae474c15f80c90329012e0148479009506c6014847902de010c26190d5019208440a0c20f036d04ee74a8eeb1c8e13a476a4043805205bc09d8497125e002c021801d032210d408e40438052150c0b784970282010c0c141af88ba13647608038827300fc09c418f80f61d7c0b08f03031e396a03dcf0500f6397a0d6cf2b02c23cd20d4cf2b026a3c720cac195021e001478b413982ba04e4312418f895a200a0aec03f1f0d01d603a84d882b73a1c2658f2c826f3c540b88f25007e3c0c7c3875d02ed049e242802881273c1477d815b1e0501ae05e8f1c80cb04dc093403f835a186c2e085bf0b7616f40328f191e763aac01f9045100e3d840358e3308ca057410c8ef080d73bc410c820f02ba3b2c23180fb1e7101960d685c10b7e16f430d8619036206bc0de81a903663ba40c7880700ca08447b08dd71d66024c0358ef6835306b401484790c3616f42df85c1036206bc2e085bf1d2a383c0c780410dce06a46dc41bd8b7e06c476f41af88ca118c0d78211036f3b7c0028d90835f1b0476f8eb3036e3bcc2ee80fb035e07bc45382f91c7106de40a8e9703673a549798ef4836306b42e085bf0b7a186c30c8219041e06c46cb8f1d1d763a740199045100e3d846eb8dff1e3e01ac78a846508c6229c0d78f1a80d7161c2c58f231e2601aa0d8c5bf033e16f42e085bf08ca118c0028d75034236220d7c5dd01f640e46f341ad8c3616fc77d8ed9043200146c941ab9f4e4afa0d4c24500d9068e76f81351dd106866c98da31b4a365c6c280fb007e0fc20cfc19f02c6001478a419f9b3204d46cb406b80d644fa0cbc37d00fe065a0cec191003905766d08f2702ba3c620cbd1a90b3501fe1af806c805301fc014418f9dbe3ba40ae8d9082fb063c0b18d99021e3c920bcc17d02e205e200dce13003506566ce81711b2d063e6ce81611b3101ee2568763100501ce02383e300f6161c0394003836a000a044c3950111063608186ae83170d9c036418993a619ec4f14187808e0f840c2c543040d05f676e81351dc105e60b08eda816f19ac05b80e11b6d05de79681351e3d0016206800482eb103c0024171881600120b5c4fb0009059e27a800482cb13b40024163880e00120b0c40500090576201800482b71004002413587fe0012087c4110009040e2fe800481fb0e0c08740bf81fa02fa072c10301c9032e82b80ca80eb14c403a40fb80c604d205fc6b1017d028e96980a281d303a418340d186860342010c0fb004105661e2802081ef062c010402398f60b740ac829906921df4397876d0046047407b85650aea02620acc11b00fe1aaa07bc0f70041052e06090e310e504f63948458826f13242638e72824f39c42658ee681b719046e240d981b6036207ec5e51fce0dcc4a986cf0f2d008603f802081d304f42a2802080e701cc22e811d07f5033620d8004817b0f2400240998ede0b543b94095872a002c044d1990199016e1ef85c502b1013e2dc8636800b02540ad8ad5000a2b4c0c58a9102c229240da81b3156e27541be804f15ae1d845528b5d063e03a40978a7b108e2b340738f4f103a0222027c095036a2adc0ad8ad5000a2b4c0c58a9106ba0584524837d0a8a156c1d588471e9e3d2493190dd029219c40278a63014a03f404c8aa504fe2b32027c095000a2b4c0ad8ad503162a440da8ab706ba06cc4ea815d15a20584524837d0756211c7a48ea11e9e498c23c8ac9109a1f243f48849104604dc320804f035e016c0854005812a056c56a8545036a06b40d98ab7149227540028371017a2b5c47c80fb11fa21fc7d08aa50dea29ec565832309de039c56680d71eee11e44a98126817b02540d989d5036a2adc0ae8ad1000a06b452491e714f602f447087cd075a0c8c4958aa4817b05745688095035a29240d989d523ce29ec2ad81b5156e001492990c1159a1c6438e87cf1549001604a8005090a2b42002c095036a2adc54881ad14920df40d989d5124e255c423884d1e9e1fa40b18aa504562b5c5ae847914f62b2447d80e7017a0664084814b0009058e04a81b5156e06b452481b31522255c42389d50d4a0c940ad8ad502c62b5c8f388db03ea29ea0b1cb5d022e47c20adc15b156e06d404a4161835a02520aec4850129056e04a848515a2056c0d68a4882b70df408a84791591056637c901682ab0f8c21183e082a32a7457686e51615051654d8145181e1b94602414f9eba3a820a3c2252176086a0a2c6e10dc6301a09ec54500fd04de1208127824e)))) (q (q (ReplayFast.packedGroup 6 0x7609c87e2801f049c0478073033e365c23280931c4204e423180031e3600747408e7b01823aec42e84cb037609bc6de8f1f005e0414045800f05ee0534076401d811e04e4001819f024e11740e08d39001604741fb81b501420074019805723a60ae40db40338016067c69c84d91b2e024c12081831e3e1d4c005807300563bec3b782cf05c20bec1938e9d107200cc0e64073827205a405a8e89197632f40b88161021e39f474380731b0102d605a8425102e39f409a80a91d0d02d60b48d81197632f400281631cfa3a1c0d280cb037a1142018c08f006102c62f481aa815737442e48533096a066a03bc361156501be0de80aa8037006c8e1405f82d2017a032c42100bf04e4058806f0302011c02f81870a5a01cc1f08499095e0f8c71e800102fe060417485871d2a000c04780c100ca214c45c874d05de04ec03b82d9153902c60378181008e017c0c3852d00e6023c0018001016901be0478003000203040328179063605fc0694065811e000c0588425098a3f040c0812702fe214c032815d0ed2085c74a806f1ce204d47378139102d02d6060817f00c902c600080c0815300047e040a7867a0d140e740a382d23a0204fc1b30881013e001812715822c1c5848a53129a013a04bc1891391019e0ae8067228d024e2f480d880df132408f806f1dc9021e0018083811e0302030c11b139100de2a085b91a4e432c8de8627218100c615c8060801b00346d081631e4d00366d080050272003401b8d4f1a6616fc01840378106003401b808f08ba119478c8071010e047403c87cb034a01046e08e5d1c5a3cc479e8105095a1d5c3b58a32810f00dc0388e3d08ca118c7408487019601ec7538e2d1e5e3b247988e5d01f63d8c42a4083801a00dc6ca8d9b185616fc09c83df07c606f400882f11cf5003601b810f1b2a30ac0068d9f027201c648881c108ba12d2006cc2b006e003479e8461114e35fc09c8e3d1b06117402084870962005c6bb400d8d9204e43af8c2b006e38f46c18071094600346bb807b8382117425840719c7a360c3af87cb1aee12b4006406b823a0692033c5e501b1018e0d98fa080c306bc76e80051b1d012e2f381770096179c09c88171b4d012e2f381631e59011603188bc808306d43cd403f941e02f409c89d6807b05a401c4029814604d40b88f24800304e4053808f012e027c014801d007e06040aa8001025a05e404b809f0052007411c808f025a010401f8773031e020a014c17f00c200a2000c0a7007201c401f809f0302055404b817f0002084c0228029003a02a4051813502e23bf473f8e531d7a3a7c08f8067007901160538041007e1dcc00580828003010401f8773014e027c0c08155043a05e40008082807f05fc0e18041027a008c3a981b5014e027c0c081550072025c08d8003007e086410b82110c1e02d40128433010e0284299801d047a01142328463010605bc21b86330742015c12c824105060b3c1818e951db20c9c41c8e97094a3eec72140458432068a020c0a702fe055c09380450082029c04f818102aa025c0bf8003011e01ac96080290a1a012c00e406b814e023c02281b5013e06040aa809702fe000c0e1806107ea05b400e404580820604053809f02aa076c33781c9008a05440358aec808b0604053809f02aa076c020866f007205fc2178045010606b403d8127028901ee081807a810706d404b809f00c211740ce84d880c306d40bf8181038611742a740418302029c04f8155012e05fc001808f206200740e5808302ae01040308efb0eca3c5a030c19101a206d4049843f03c2015c0588749026a04dc26c817101de3c12020c15503b6055c00e819101a20b3c0da8127009610d40ea836f034e417c12e8041041a01842318aed017a028e78a81611e2d018641384d915da02f473e8f1f1c423bec75d80611179024e79981711e31020e04b809f206200740c080a702aa00e40bf811b0006023c0418093024e064406881b503b6070c0218435009614cc0ea836f093a0ba417185c30e1a0d144a9815907ea139438c811908ea038c07c80a314aa04248438a3a821335f42ad8b0c812718d404b809f206200740c8818101a206d4053815503b600e40bf811b0006023c04181c3024e010c21a8533093a012c0ea836f05d20b8c2e1870d068a254c0ac83f509ca1c6408c847501c603e4051809302d62932049c0931afa04242ad87ed161222d40c64093a10e024c50a8323143d012e0da804a83c336ec3b28dc28397027c0c080a702aa072657081270302076c01c817f00862b7c0e4816b17910726081818103b6000c0b58bdf06463c120b6c0750097037c8e9804a82af049c021412d853a05b200cc1c90396125c0e181570fea07cc00580190259077e03f81ea819f070c06c815d019d04ae8dd812a83b7125c0ed404381b205743404029808600a203ac07500510776976802880e701cc0144185830a00a20c3c1870051076e809802882ab0554014412d825a00a208ec11d0051016e02d802881ff03fc01440d581aa00a2052c0a5005103160628028825304a401441d78eb600a20e9c8f9005107463a78028839f199c01441cb916e00a20e4d2df0051045e08b8028838f1ebc01441c590fa00a20e1c55d005107062af8028837b150c01441b58aea00a20d9c545005106be08781711b19) (ReplayFast.packedGroup 6 0x16e4542405d824e294c52b88e914b1014e5848115161d012e48c926280771c642fd91e2804318d4032401f8006023c4e9808f00762764047812700a6277c00f80210fc20d6c07f89db0aae24fc02580bb045e046c03689c913a206e44e64053811e008400f86fb0fc2374c09c816900ba1dd44f28075038d012e0478021003e03dc4e74033811e05a401980088077023c25180210ef606cc1d1813913ae05a4004809f017a00ce69c8165018205fc7d3819e803f023c00f89e0805305a4039800902fe067c01981948043046c093808f13be04e44eb83a3012d007e08d808f003e0084014806d00fe27242ad892303722742014c127011e00843a983a3139200ec02989df0272275c08a89e30ef600a44e7815f0456030401e89d08053023c4e4801f007602240144021811e00ec4f2401f811e00ec4e48127011e277c09c89d713ca273487088d9119617fc4f188e10f9a07644e78021003e077a01dc127011e277c09c89d713920df401d811513c621fc0b4816b13b100ee093808f0ea6277c09c89d7139e01ec1ae8849119642444f1808f074605a4018816713b500860258127011e04e41d180df00c60dbc32d885d13be0df402f82c1246a381470381a711da27946ea8fcb0956050c4e689d9091e00ec04284ef0042052438386f5018201a47f7405f811e0df409c80df00c60dbc4e8832300c221fc032806b04aa017c0b481b68053023c4e8832313ca00a40a74063824e023c025837d0272037c4ef89cf064a018403189d1022e27940ec81231399018e04781c10ea60e8c05c804b06fa273c19280610ef606cc0c9807b109221044238f4f0272037c4eb8289045603044f280d503ae2764032850d0a7a18d405b4061824e023c03c813913ae277c1d488490102278a025c08f00c100861b9802104aa018a010c1d50202007c053802106260194074812902f61bd40c0822107d6002200fc5b700961c6400f81d502020b046ea8fcb037e07f4965404b83aa04042db801f058237547e581810dea06fc0fe822107d6012a00fc127011e277c4f289d1139a0c8c00f4085811e278a009c01302f901ee04789c913c2255c4e74079811e05ca034c069097d00661ab801880e3104c038404b8bd2012a03ac519017d01ce0d9812480d706cc388406983660462033c003157101960d985d480bb06cc0484053811e014c1c5837d143d014e04789e706fe27aa028c08f0262274a023cc570012002c0bf81b51ae6043c0b18dc3016236fa022c1c5011e456c5518783004621cc0208a8f06ca049c560863d0a821ddc14480fd0ffa200446587c90f1a1b6c5ae8a790eea17ec3b786a90e320432020c051011e049c56081c5008e18f42a0878300822a8c48b82c110e63f2c02286db11a61e12020c127038a011c0ea8ac10c7a15041c18053234a1b6c020405387060374020c78511923d3c0204051811e049c0e280470f06008c43981d5239e2aec0b48164808f2b0431e8541015e1f945ae8a78808b20140e2808f0efa1a943c184390512437c5518a790112037c33580db00d9010602081490332038c0738a79053a3ee2021d263029201060b48008807f1e740c9804f0f9a201439d855b0c7a40ec53c803f06ca062c547804102d20252020d1e9154500fe31e855b11aa19c481d8a790f3a42444648f491d4203cc38c839504f61f540fa827d01d500ce0938419012500c60e081b30ef6049c0eb80d500462d7406b80670002074401880cd1f4e01d2017c103011e06f40b3802f0002125c0be845d1aae112a014c08f00d2279200ec1a512221dd200bc361000d004e0bf8008801f326495f80098026005c0078073003a3c147778f17042606047548e5f023e0b4c7f48009101e07b200ec013002e003c01484630002028c18d83190ee6451c04e81711e3d004e00780a9001e084400b808f001e0004017801d024e05743b481a9042e004a00ec01702ee131c0ad4017811e04e40078c69036a00040a580470fc638f41f185870b92026c0d68013041a0192009c07302ca059c26480e51d8e031c752400f801e01cc009817d005606540058139003a01c471e807b0066043c6c28da5002e35e2019cf351d52005c72f402b9866043c6ab401d827201042434013801e06540478073003a132c01781c31d5e01741498079001a004c09c8910802700742658195085e0314009401d9b4e043c79b40138026043c6d28d851af2054c05640139e6a3aa46e18e5f048a02b2007c00f07d2067c0478073099200bc0ee811124e1003e093808f00e6003c009819f00a2014c72d8ea50056000c060815b003a0572015c0730086139400ec769002e3caa009c00f0022117409c8579024e024c232808f001601cc0d881b5003a00ac0888d391c42136478f80131df60bec4e84013811e004c0828faf1b7900ae0058c3300d6365a00ec00f002215e40938093027206d40d8808f08ba070c2f4801300e60f1c002808718661da40428d9303063ebc6d382fb027e35cc01f8099014a02ca007c01d001e001401981c3098a067c2328d75024e024c0058073010e1da4757824f128200ac0a08d888057369c6c98753008a17841678e55005635e2043c0050066049c0cf8093001630cc22e81b509b21dba019c19f08ca35d4093809300e63a046c48463010e132c6d3876902420682017c0030181)) (q (ReplayFast.packedGroup 5 0x32d485c8149002a1b6c00c402386e601b2006c7530017046c09c800b001a2b8200dc16900610036006802b06fa009400580230746045400d8b0b156201b40168b0d23d200dc0418a87000200ec0b4884711e62a740ea829d0d22015a016c00d00560df40118115004a002c585801b00da0dcc55883a3005221fc06a8a9d025e020a012c00b14aa00940058023001a0df4016811500362c2c0368117004e2c3401b8a86805b002c570402580162b84006802b06fa002c01181151616003401580250016045c54e8b0d06ba48ac01d88468057002c52a4025801629540058ae1001a0df4036801b8046003491f8641005a212442688410fd21f24221802b004a20ac35780350b5605d402c85d10035007e020801e80bf049c067405b811e038202bc127028d001e003801e809f136c00f404b91f6007a01fc08f0d7900de8f3801e8067039c00f402d8186007a015c10b003d0096083801e803b049c5574015824e2baa009c127153500460938ac0801f049c542400b801a008c09c8169001205fc0bd800f001600740ca819f00fa15e2005c1690012002c09c81b50022004c0ca80b1033d004e0e0813902d20044004800b036a38f401580130c321f8c01680150c0a00cc05584330c1e0092019c2ef00121dbc04583110066058c6c48d791b0a369416c881280673a947cb8f2a8057229c038876e802314b4619818502c600ac00885791a91003e0b4800902fe05ec09c81b5001e001400e8e3d10b201bc2938a92800b05a4004800b033e3e9c61980051a71003e1d18169001205fc00780c909be002c09c81b5022a00dc07b80ff003a00cc0cf8aa9152a44d47d340378192137c004817f0292295c029855b0096017c0cb835d153e216493b829d036d008e093808f001a0e8c01f8043027205a456f8009029205fc00780370182013c093813915be03fc0114037803e049c56f837d0746156484a87fd1e9e3d2c465884711be48fc4a68b0900da00dc583822f004700cc575400f82d2002409c802322b6003c00a80130fc6067a00bc127003e2c1c00b8a84809f013c00f4051824e2c22022c127160d010e0938a52807f049c582400d8006049c5608003001a2b0a01dcf4f00850036006803b027205a402b8051008d00ee368822f1576019c019c77b036605a402d80bd006500365618a47001a04e455c400d811e049c00f8ac5087201142a0863d158e00ec0608001019205a4006866b001205240bd92630ffa232c3c291910db604aa01dc01f158a0114563838b0c7a150401f88e111a622d4750878500761aba029c12700a5017e093801f00be2a248f38b0680bf007c093837f022a) (q (ReplayFast.packedGroup 4 0x9cc0f38b53044100261bf8004800f0004003837f14b1001e00088471e921e8452c400594b200060078007001a2d74003800b0006000409c8169036a00e40048005029205ec0aa804d008e004401d9263108e3d2c46f8ea10e3a04cc0468aa7007e0c243468a8c8023002c5638ab500b60c8c14e8ed8801b05a400580030021001e00580070ab60e2c01b800314f205a40068a77007200460b38082801b03d400540078272001c001811315160034005803302d2040c0048149033220043f487c900961abc010805a801b2b1c029813915c9001e0058003000e00440b4800b0006006c562810302722ae400f86611ea5001e005800d00060df4009800706460eb44238f4f0512020c00d81690272005424b805f005d0056005816b15de045456c40138016000c01e8011810605a40b340078016000c53b8011000e0efc0418849003602344658ab320fe2aa2008c00d06b601fc1ae8077151a1b4443f8028801f002c0018011002a020c2ac8013001e005c0198007009e480c1ad832300a2074c00e40138016000c00a808300222d7402891e91eb600744958012802b005401e801c802b002c00a800300220df41918b5d00a2156c07840158016000c008837d001e00cc01e801d064647bc2ed83ad00a2141c423884900363d3c46580450332) (ReplayFast.packedGroup 3 0x23600040018a4700160004021800514ae001c3518f5302d2040a003c0010272292a002c003000a006c00640058002000c005800702d2001438e871b010600e452240078002000c5238001000e003c00280090cee2902007c005001600040038671001e0eb40ef832300922912007c003001600040048847109a212c7a487c90f8e015404181690072040c52283230ece1b6c09c818d149618d4320805d00461e52004c0010085001e0008007001200143d088dd105a1f24021800b000200241d5832f075a0c8c002830903be1a8c5218a45004e07546ea8a410302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33130 : (runProg 6 (evenMask 217) (s33130,get4 s33130 0) p33130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h92 h103 h104 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z4815,Z979,Z979⟩,⟨Z1821,Z5813,Z1821,Z1821⟩,⟨(R Z2651 u20 20),(R (R Z7107 u24 24) u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z139,Z3739,Z139,Z139⟩,⟨Z1179,(R (R Z5109 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z6166 u64 64) u128 128),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2813 u39 39),Z7365,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z347,Z4048,Z347,Z347⟩,⟨Z1376,(R (R Z5185 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6478 u24 24),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2987,(R Z7703 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4366,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1564 29),Z5504,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R (R Z6778 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4861,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u104 Z1857 104),(R Z5988 u92 92),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u84 Z2673 84),(R (R Z7136 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u76 Z182 76),Z3800,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1230,(R (R Z5126 u14 14) u78 78),Z1230,Z1230⟩,⟨Z2133,(R (R Z6230 u64 64) u128 128),Z2133,Z2133⟩,⟨(R u103 Z2833 103),Z7535,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z429,(R (R Z4146 u14 14) u78 78),Z429,Z429⟩,⟨Z1417,Z5230,Z1417,Z1417⟩,⟨(R u109 Z2318 109),(R Z6524 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3012,Z7783,Z3012,Z3012⟩⟩,⟨⟨Z750,Z4516,Z750,Z750⟩,⟨Z1604,Z5569,Z1604,Z1604⟩,⟨(R u113 Z2519 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z5059 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1945 u40 40),Z6052,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2750,(R (R Z7227 u24 24) u92 92),Z2750,Z2750⟩⟩,⟨⟨Z260,Z3860,Z260,Z260⟩,⟨(R u93 Z1281 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u108 108),(R Z6354 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u104 Z2882 104),Z7601,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4167 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),Z5274,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6582,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3043⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5668,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z7022,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,(R (R Z5091 u14 14) u78 78),Z1145,Z1145⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6108,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2779,(R (R Z7291 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z299 u78 78),Z3886,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1353,(R (R Z5162 u14 14) u78 78),Z1353,Z1353⟩,⟨(R Z2237 u108 108),Z6432,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2959,(R Z7654 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4186 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z5441,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z6680,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3067⟩,⟨⟨Z927,(R (R Z4765 u14 14) u78 78),Z927,Z927⟩,⟨Z1760,Z5722,Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z7062,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1018 84),Z4834,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,Z5851,Z1828,Z1828⟩,⟨Z2659,(R Z7113 u24 24),Z2659,Z2659⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3761,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1184,(R (R Z5113 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6182,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2818,(R (R Z7387 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4130 u14 14) u78 78),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1383,(R (R Z5189 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,(R (R (R Z7729 u64 64) u92 92) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4418,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1568 29),Z5525,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z4872,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z7143,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3821,Z194,Z194⟩,⟨(R u84 Z1234 84),(R (R Z5131 u14 14) u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u44 Z2150 44),(R Z6248 u24 24),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2863 u24 24) u40 40),(R (R Z7556 u64 64) u128 128),(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4150 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5236,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2322 109),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3028,Z7792,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4568,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5585,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1117 u24 24),(R (R Z5063 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 Z1951 104),(R Z6058 u92 92),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2762,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z272 u14 14),Z3873,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1293 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2198 44),Z6392,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u49 Z2895 49),Z7618,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R (R Z4171 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1491 93),Z5283,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),(R (R Z6598 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3047⟩,⟨⟨Z900,(R (R Z4751 u14 14) u78 78),Z900,Z900⟩,⟨Z1723,Z5673,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7037,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1160,(R (R Z5096 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6122 u24 24),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2783,Z7323,Z2783,Z2783⟩⟩,⟨⟨Z321,Z3982,Z321,Z321⟩,⟨(R Z1357 u92 92),(R (R Z5173 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2241,(R (R Z6446 u64 64) u128 128),Z2241,Z2241⟩,⟨Z2970,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z545 76),Z4234,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1527 93),Z5450,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3080⟩,⟨⟨Z953,Z4774,Z953,Z953⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z7083 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1025 84),Z4843,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1838 44),Z5871,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2664 84),(R Z7118 u92 92),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3765,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1195,(R (R Z5117 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u104 Z2075 104),(R Z6190 u92 92),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2822,(R (R Z7501 u24 24) u92 92),Z2822,Z2822⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),(R (R Z4135 u14 14) u78 78),(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1406,Z5208,Z1406,Z1406⟩,⟨(R u45 Z2304 45),(R Z6494 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2995,Z7735,Z2995,Z2995⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4466,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z5531,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,Z4885,Z1065,Z1065⟩,⟨(R u109 Z1906 109),(R (R Z6025 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1240 84),(R (R Z5135 u14 14) u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨Z2867,(R Z7576 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4155 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1471 29),Z5258,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z6550,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3032,Z7834,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4584,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1640 80),Z5614,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2528 49),(R (R Z6971 u24 24) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,(R (R Z5068 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u104 Z1964 104),Z6092,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2770,(R (R Z7256 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨Z1309,(R (R Z5153 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2215,(R Z6404 u24 24),Z2215,Z2215⟩,⟨(R u113 Z2928 113),(R (R Z7634 u24 24) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,(R (R Z4175 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1495 93),Z5302,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6660,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3051⟩,⟨⟨(R Z907 u20 20),(R (R Z4756 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1737,Z5695,Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z7044,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),(R (R Z5100 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2021 103),Z6130,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,(R Z7334 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z330 103),Z3998,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1362,(R (R Z5177 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u44 Z2247 44),(R (R Z6452 u24 24) u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2976,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z550,Z4316,Z550,Z550⟩,⟨(R u93 Z1533 93),Z5467,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6712 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z959 u20 20),Z4802,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1791 u39 39),Z5783,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7096 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1034 84),Z4855,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u104 Z1850 104),Z5968,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u84 Z2669 84),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u76 Z176 76),Z3793,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1199,(R (R Z5122 u14 14) u78 78),Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z6214,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z4139 u14 14) u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1410 u92 92),Z5220,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6512 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R (R Z7762 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z745 u16 16),Z4496,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),Z5536,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4900,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨Z2743,(R (R Z7172 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨Z1251,(R (R Z5139 u14 14) u78 78),Z1251,Z1251⟩,⟨Z2182,Z6288,Z2182,Z2182⟩,⟨Z2873,Z7588,Z2873,Z2873⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4163 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1483 29),Z5266,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,(R (R Z7845 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5643,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z5072 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1969,(R (R Z6100 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2775,Z7263,Z2775,Z2775⟩⟩,⟨⟨(R Z294 u78 78),Z3882,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1327,(R (R Z5158 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2232,Z6414,Z2232,Z2232⟩,⟨Z2942,(R (R (R (R Z7642 u24 24) u64 64) u92 92) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4179 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1499 93),Z5311,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R (R Z6672 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u84 Z922 84),(R (R Z4761 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨(R u49 Z2586 49),(R Z7056 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R (R Z5104 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6148,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2802,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z342 103),Z4030,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,(R (R Z5181 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u44 Z2254 44),(R Z6460 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2983,(R Z7688 u92 92),Z2983,Z2983⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨(R u29 Z1554 29),Z5490,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u84 Z969 84),Z4810,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1810 103),Z5801,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2626,Z7102,Z2626,Z2626⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z4817,Z980,Z980⟩,⟨Z1822,Z5816,Z1822,Z1822⟩,⟨(R Z2652 u20 20),(R Z7108 u24 24),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1180,(R (R Z5110 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6168 u64 64) u128 128),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2815,Z7366,Z2815,Z2815⟩⟩,⟨⟨Z353,(R (R Z4122 u14 14) u78 78),Z353,Z353⟩,⟨Z1380,(R (R Z5186 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6480 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2988,(R (R (R Z7704 u64 64) u92 92) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4375,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),Z5505,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),Z6801,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4862,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1860,Z5992,Z1860,Z1860⟩,⟨(R u84 Z2674 84),Z7139,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3813,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1231,(R (R Z5127 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2136,(R (R Z6232 u64 64) u128 128),Z2136,Z2136⟩,⟨Z2835,Z7537,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4147 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1420,Z5231,Z1420,Z1420⟩,⟨(R u109 Z2319 109),(R Z6526 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,Z7785,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z755 80),Z4550,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,Z5574,Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z5060 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1947 u40 40),(R Z6054 u24 24),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2751,(R Z7228 u24 24),Z2751,Z2751⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨(R u93 Z1286 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R Z6360 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u104 Z2885 104),Z7602,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4168 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),Z5276,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6584,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3044⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4716,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5669,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R (R Z5092 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6114,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2780,Z7311,Z2780,Z2780⟩⟩,⟨⟨Z300,(R (R Z3978 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1354 u92 92),(R (R Z5163 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2238 u108 108),Z6436,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2962,(R Z7656 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4187 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z5442,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6682,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u44 Z3068 44)⟩,⟨⟨Z928,(R (R Z4766 u14 14) u78 78),Z928,Z928⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z7063,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1019 84),Z4837,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1832 44),Z5854,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2661 84),(R Z7114 u24 24),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z163 u12 12),Z3762,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1186,(R (R Z5114 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u104 Z2068 104),Z6184,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2819 103),(R (R Z7396 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4131 u14 14) u78 78),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1386,(R (R Z5190 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u45 Z2300 45),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2992,(R Z7730 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4430,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1569 29),Z5526,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R (R Z6818 u24 24) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),Z4873,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1894 u39 39),Z6012,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2713 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1236,(R (R Z5132 u14 14) u78 78),Z1236,Z1236⟩,⟨(R u44 Z2151 44),(R Z6249 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7560 u64 64) u128 128),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4151 u14 14) u78 78),Z455,Z455⟩,⟨(R (R Z1439 u12 12) u20 20),Z5255,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2323 109),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3029,(R (R Z7795 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4576,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5593,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6931 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1118 u24 24),(R (R Z5064 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1961 104),Z6068,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2764,(R Z7246 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z276,Z3874,Z276,Z276⟩,⟨(R u93 Z1299 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2199 44),(R (R Z6398 u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2901 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z524,(R (R Z4172 u14 14) u78 78),Z524,Z524⟩,⟨(R u93 Z1492 93),Z5294,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3048⟩,⟨⟨Z901,(R (R Z4753 u14 14) u78 78),Z901,Z901⟩,⟨Z1734,Z5676,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z7040,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,(R (R Z5097 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u103 Z2015 103),(R Z6124 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2784,(R (R Z7331 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z323 u39 39),Z3984,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1358,(R (R Z5174 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u44 Z2243 44),(R (R Z6448 u64 64) u128 128),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2972,(R Z7675 u24 24),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z546 76),Z4242,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6704,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z954,Z4783,Z954,Z954⟩,⟨(R Z1787 u39 39),Z5748,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z7085,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1027 84),Z4845,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u104 Z1845 104),Z5872,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2665,(R Z7119 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3767,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1196,(R (R Z5118 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u104 Z2082 104),(R Z6192 u92 92),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u103 Z2823 103),(R Z7503 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4136 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1407 u92 92),Z5211,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2305 45),(R Z6496 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2996,Z7737,Z2996,Z2996⟩⟩,⟨⟨Z724,Z4474,Z724,Z724⟩,⟨(R u93 Z1583 93),Z5532,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6838 u64 64) u92 92) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4886,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6026 u64 64) u128 128),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,(R (R Z7166 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,(R (R Z5136 u14 14) u78 78),Z1242,Z1242⟩,⟨Z2172,Z6272,Z2172,Z2172⟩,⟨(R u104 Z2869 104),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4156 u14 14) u78 78),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1472 29),Z5259,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z6552,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3033,(R (R Z7836 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4588,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1646 80),Z5620,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2529 49),(R Z6972 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,(R (R Z5069 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u104 Z1965 104),Z6094,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2771,Z7259,Z2771,Z2771⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1321,(R (R Z5154 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2229,(R Z6406 u92 92),Z2229,Z2229⟩,⟨(R u113 Z2933 113),(R (R Z7637 u24 24) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z532,(R (R Z4176 u14 14) u78 78),Z532,Z532⟩,⟨(R u93 Z1496 93),Z5306,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6664,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3052⟩,⟨⟨Z908,(R (R Z4757 u14 14) u78 78),Z908,Z908⟩,⟨Z1749,Z5697,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z7051,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R (R Z5101 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2022 103),Z6132,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2789,(R Z7341 u24 24),Z2789,Z2789⟩⟩,⟨⟨Z332,Z4009,Z332,Z332⟩,⟨Z1364,(R (R Z5178 u14 14) u78 78),Z1364,Z1364⟩,⟨(R u44 Z2248 44),(R Z6454 u24 24),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2978,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z551,Z4318,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5471,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z6730 u64 64) u128 128),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z960 u20 20),Z4804,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1796 103),Z5786,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z7097,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4856,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u104 Z1851 104),Z5980,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u84 Z2670 84),Z7128,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u76 Z178 76),Z3794,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1200,(R (R Z5123 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z6220,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2830 103),Z7522,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4142 u14 14) u78 78),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R Z1411 u92 92),Z5223,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6514 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3005,(R (R Z7765 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R Z746 u16 16),Z4504,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),Z5540,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z4902,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨Z2747,(R Z7176 u24 24),Z2747,Z2747⟩⟩,⟨⟨Z250,Z3849,Z250,Z250⟩,⟨Z1254,(R (R Z5141 u14 14) u78 78),Z1254,Z1254⟩,⟨(R Z2183 u108 108),(R (R Z6290 u64 64) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u104 Z2876 104),(R (R Z7596 u64 64) u128 128),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4164 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1484 93),Z5267,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R (R Z6567 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3038,(R (R Z7847 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4676,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5645,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R (R Z5088 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨Z2776,(R (R Z7264 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1329,(R (R Z5159 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2233,Z6416,Z2233,Z2233⟩,⟨Z2946,(R Z7643 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4180 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,Z5419,Z1500,Z1500⟩,⟨(R u45 Z2398 45),Z6674,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3061⟩,⟨⟨(R u84 Z923 84),(R (R Z4762 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1757,Z5714,Z1757,Z1757⟩,⟨(R u49 Z2587 49),(R Z7057 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,(R (R Z5105 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6150,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2805,Z7353,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z344 103),Z4036,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1370,(R (R Z5182 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u44 Z2256 44),(R Z6472 u24 24),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2984,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4336,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),Z5492,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z6766,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u84 Z970 84),Z4811,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1815,Z5803,Z1815,Z1815⟩,⟨Z2628,Z7103,Z2628,Z2628⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,Z4822,Z988,Z988⟩,⟨(R u44 Z1826 44),Z5847,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2653 u20 20),(R Z7109 u24 24),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z148,Z3758,Z148,Z148⟩,⟨Z1181,(R (R Z5111 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6170,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u103 Z2816 103),Z7368,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z354,(R (R Z4123 u14 14) u78 78),Z354,Z354⟩,⟨Z1381,(R (R Z5187 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6484 u24 24),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2989,(R (R (R Z7722 u64 64) u92 92) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨(R u29 Z1566 29),Z5508,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4865,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u104 Z1863 104),Z5996,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2675,Z7140,Z2675,Z2675⟩⟩,⟨⟨(R u76 Z185 76),Z3818,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z1232 84),(R (R Z5128 u14 14) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u44 Z2138 44),Z6238,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2840,(R (R Z7538 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4148 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,Z5232,Z1426,Z1426⟩,⟨(R u109 Z2320 109),(R Z6528 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,(R (R Z7786 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z756 80),Z4556,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5577,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2522,(R (R Z6882 u64 64) u128 128),Z2522,Z2522⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z5061 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1948 u40 40),(R Z6055 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2754,(R Z7229 u24 24),Z2754,Z2754⟩⟩,⟨⟨Z266,Z3866,Z266,Z266⟩,⟨(R u93 Z1287 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨(R Z2888 u128 128),Z7603,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z505,(R (R Z4169 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1489 93),Z5278,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6588,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3045⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4726,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5670,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,(R (R Z5093 u14 14) u78 78),Z1147,Z1147⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6118,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2781,(R (R Z7319 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z302,(R (R Z3979 u14 14) u78 78),Z302,Z302⟩,⟨(R Z1355 u92 92),(R (R Z5164 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2239 u108 108),Z6440,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2965,(R Z7657 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4188 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1507 29),Z5443,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u44 Z3072 44)⟩,⟨⟨Z934,(R (R Z4767 u14 14) u78 78),Z934,Z934⟩,⟨Z1762,Z5735,Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z7064,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1021 84),Z4839,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 Z1833 44),Z5868,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,(R Z7116 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R Z164 u20 20),Z3763,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1190,(R (R Z5115 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u104 Z2069 104),(R Z6186 u24 24),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2820,Z7492,Z2820,Z2820⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4133 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1400,(R (R Z5191 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u45 Z2301 45),(R (R (R Z6491 u24 24) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,(R (R (R Z7731 u64 64) u92 92) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z5527,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z6819 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3183⟩⟩,⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u29 Z1051 29),Z4874,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6016,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z7158,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1238 84),(R (R Z5133 u14 14) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u44 Z2152 44),(R Z6252 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7567 u24 24) u92 92),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4152 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1468 29),Z5256,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6536,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3030,(R (R Z7796 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4578,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5603,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),(R (R Z5066 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 Z1962 104),Z6082,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2768,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1304,(R (R Z5151 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2205,(R (R Z6400 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,(R (R Z4173 u14 14) u78 78),Z525,Z525⟩,⟨(R u93 Z1493 93),Z5295,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2381 u78 78),Z6654,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3049⟩,⟨⟨(R Z904 u20 20),(R (R Z4754 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1735,Z5690,Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R Z7041 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R (R Z5098 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u103 Z2016 103),(R Z6126 u92 92),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2785,(R (R Z7332 u24 24) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z325 u39 39),Z3990,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1359 u92 92),(R (R Z5175 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2244 44),(R (R Z6449 u24 24) u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2973,(R Z7676 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z547 76),Z4250,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1530 93),Z5457,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),(R (R Z6706 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z957 u20 20),Z4800,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1788 u39 39),Z5776,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z7086,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z4848,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1847,Z5935,Z1847,Z1847⟩,⟨(R u84 Z2667 84),(R Z7122 u92 92),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 Z173 84),Z3769,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1197,(R (R Z5120 u14 14) u78 78),Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6196,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2827 103),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4137 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1408 u92 92),Z5213,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),(R Z6500 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2997,(R (R Z7740 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z741,Z4476,Z741,Z741⟩,⟨(R u93 Z1590 93),Z5533,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6843,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4898,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6027 u64 64) u128 128),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,Z7168,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1245 84),(R (R Z5137 u14 14) u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2179,Z6274,Z2179,Z2179⟩,⟨Z2870,(R Z7579 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4161 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1474 29),Z5264,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨Z3034,(R (R Z7841 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4608,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5635,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6976 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3318⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z1137,(R (R Z5070 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u104 Z1966 104),Z6096,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2773,Z7261,Z2773,Z2773⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1322,(R (R Z5155 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2230,(R Z6408 u92 92),Z2230,Z2230⟩,⟨(R u113 Z2934 113),(R (R Z7640 u24 24) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4177 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1497 93),Z5307,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6668,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3054⟩,⟨⟨(R u84 Z920 84),(R (R Z4758 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1753,Z5699,Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z7054,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R (R Z5102 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2029 103),Z6136,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2791,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨(R u103 Z336 103),Z4010,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1365,(R (R Z5179 u14 14) u78 78),Z1365,Z1365⟩,⟨(R u44 Z2250 44),(R Z6456 u24 24),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2979,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z555,Z4326,Z555,Z555⟩,⟨(R Z1552 u78 78),Z5472,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z6747 u64 64) u128 128),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R u84 Z967 84),Z4806,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1808 103),Z5787,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z7098,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4857,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1854,(R Z5982 u24 24),Z1854,Z1854⟩,⟨Z2671,Z7131,Z2671,Z2671⟩⟩,⟨⟨(R u84 Z179 84),Z3797,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1228 84),(R (R Z5124 u14 14) u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2121 109),Z6224,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R (R Z7530 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),(R (R Z4143 u14 14) u78 78),(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨Z1412,Z5228,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z6516 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3006,(R (R Z7767 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R Z747 u16 16),Z4510,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z5541,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),Z4903,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1942,Z6046,Z1942,Z1942⟩,⟨Z2748,Z7206,Z2748,Z2748⟩⟩,⟨⟨Z251,Z3854,Z251,Z251⟩,⟨(R u29 Z1255 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),(R (R Z6292 u64 64) u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u104 Z2878 104),Z7599,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z495,(R (R Z4165 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1485 93),Z5271,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3041,(R (R Z7848 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4684,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R (R Z5089 u14 14) u78 78),Z1143,Z1143⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6104,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2777,Z7278,Z2777,Z2777⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨Z1330,(R (R Z5160 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨Z2953,(R Z7646 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4182 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1501 29),Z5432,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6676,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u84 Z924 84),(R (R Z4763 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1758,Z5716,Z1758,Z1758⟩,⟨(R u49 Z2588 49),Z7058,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,(R (R Z5106 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6152,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2809,(R (R Z7361 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u103 Z345 103),Z4038,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1374,(R (R Z5183 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u44 Z2259 44),(R Z6474 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2985,(R Z7699 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z593 76),Z4356,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1556 29),Z5493,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z6770,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u84 Z971 84),Z4812,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,Z5811,Z1818,Z1818⟩,⟨Z2645,Z7104,Z2645,Z2645⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1016 84),Z4829,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z1827 44),Z5848,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2654 u20 20),(R Z7112 u24 24),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z154,Z3759,Z154,Z154⟩,⟨Z1182,(R (R Z5112 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6180,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2817,(R (R Z7369 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4124 u14 14) u78 78),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1382,(R (R Z5188 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R Z6488 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2990,(R (R (R Z7726 u64 64) u92 92) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4410,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5521,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6809,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z4869,Z1042,Z1042⟩,⟨(R Z1868 u108 108),Z6008,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z7141,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3820,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1233 84),(R (R Z5129 u14 14) u78 78),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u44 Z2147 44),Z6244,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2841,Z7552,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4149 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5234,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),(R (R (R Z6529 u64 64) u92 92) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,(R (R Z7790 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z776,Z4564,Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),Z5580,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),(R (R Z5062 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1950 u40 40),(R Z6057 u92 92),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2757,(R Z7235 u24 24),Z2757,Z2757⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨(R u93 Z1292 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2197 44),Z6382,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2893,(R (R Z7604 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4170 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),Z5281,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z6596,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3046⟩,⟨⟨Z883,Z4728,Z883,Z883⟩,⟨Z1712,Z5671,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R (R Z5095 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6120,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2782,(R Z7320 u24 24),Z2782,Z2782⟩⟩,⟨⟨Z308,(R (R Z3980 u14 14) u78 78),Z308,Z308⟩,⟨(R Z1356 u92 92),(R (R Z5172 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2240 u108 108),Z6444,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2969,(R Z7658 u24 24),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z544 76),Z4194,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1509 29),Z5447,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6696,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z936,Z4773,Z936,Z936⟩,⟨Z1763,Z5740,Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1022 84),Z4842,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1834,Z5869,Z1834,Z1834⟩,⟨(R u84 Z2663 84),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3764,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1193,(R (R Z5116 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u104 Z2070 104),(R Z6188 u24 24),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u103 Z2821 103),(R (R Z7500 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4134 u14 14) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1403,(R (R Z5192 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u45 Z2303 45),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2994,(R (R (R Z7732 u64 64) u92 92) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4458,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z5529,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R Z6823 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4875,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z6024,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z7161,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1239 84),(R (R Z5134 u14 14) u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2170,Z6256,Z2170,Z2170⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7569 u24 24),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z469,(R (R Z4154 u14 14) u78 78),Z469,Z469⟩,⟨(R u29 Z1470 29),Z5257,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6548,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3031,Z7833,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z813 80),Z4582,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5606,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),(R (R Z5067 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 Z1963 104),Z6084,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2769,Z7248,Z2769,Z2769⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨Z1307,(R (R Z5152 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2209,(R Z6402 u24 24),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R (R Z7633 u24 24) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z528,(R (R Z4174 u14 14) u78 78),Z528,Z528⟩,⟨(R u93 Z1494 93),Z5297,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,Z3050⟩,⟨⟨(R Z906 u20 20),(R (R Z4755 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨Z2575,Z7043,Z2575,Z2575⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R Z5099 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u103 Z2019 103),(R Z6128 u92 92),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,(R Z7333 u24 24),Z2786,Z2786⟩⟩,⟨⟨Z329,Z3996,Z329,Z329⟩,⟨Z1360,(R (R Z5176 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u44 Z2245 44),(R (R Z6451 u24 24) u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2975,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z548 76),Z4314,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,(R (R Z6708 u64 64) u128 128),Z2435,Z2435⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z958 u20 20),Z4801,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R Z7095 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1031 84),Z4850,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨Z2668,(R Z7126 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3773,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1198,(R (R Z5121 u14 14) u78 78),Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6200,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,(R Z7513 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4138 u14 14) u78 78),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R Z1409 u92 92),Z5218,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6510 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2998,(R (R Z7758 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z742,Z4492,Z742,Z742⟩,⟨(R u93 Z1591 93),Z5535,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),Z4899,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R (R Z6028 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,(R (R Z7171 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨(R u84 Z1246 84),(R (R Z5138 u14 14) u78 78),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2180,Z6284,Z2180,Z2180⟩,⟨(R u104 Z2872 104),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4162 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1477 29),Z5265,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6564,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3035,(R (R Z7842 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4616,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6977 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3319⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1138,(R (R Z5071 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1967,(R (R Z6098 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2774,Z7262,Z2774,Z2774⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1323,(R (R Z5156 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2231,Z6412,Z2231,Z2231⟩,⟨(R u113 Z2939 113),(R (R Z7641 u24 24) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4178 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1498 93),Z5308,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u84 Z921 84),(R (R Z4759 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z7055,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R (R Z5103 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6146,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2796,(R Z7344 u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z341 103),Z4012,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1368,(R (R Z5180 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u44 Z2253 44),(R Z6458 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2982,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z557,Z4332,Z557,Z557⟩,⟨Z1553,Z5480,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6759,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z968 84),Z4809,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1809 103),Z5798,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z7101,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1038 84),Z4858,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u104 Z1856 104),(R Z5984 u24 24),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u84 Z2672 84),Z7133,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3799,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1229,(R (R Z5125 u14 14) u78 78),Z1229,Z1229⟩,⟨(R u109 Z2122 109),Z6228,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z7533,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4144 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5229,Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z6520 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3009,(R (R Z7768 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R Z748 u16 16),Z4512,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z5550,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),Z6875,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R (R Z5058 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨Z2749,Z7218,Z2749,Z2749⟩⟩,⟨⟨Z257,Z3855,Z257,Z257⟩,⟨(R u29 Z1260 29),(R (R Z5143 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2185 u108 108),Z6350,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2879,Z7600,Z2879,Z2879⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4166 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5273,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z6580,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3042,(R (R Z7852 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4698,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5666,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R (R Z5090 u14 14) u78 78),Z1144,Z1144⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6106,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2778,(R (R Z7282 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1343,(R (R Z5161 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6430,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2958,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4183 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1502 29),Z5436,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6678,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u44 Z3066 44)⟩,⟨⟨Z926,(R (R Z4764 u14 14) u78 78),Z926,Z926⟩,⟨Z1759,Z5718,Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z7059,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,(R (R Z5108 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6164,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2810 u39 39),Z7364,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z346 103),Z4046,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1375,(R (R Z5184 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6476 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2986,(R Z7701 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4364,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1557 29),Z5498,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z6774,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z972 84),Z4814,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u44 Z1820 44),Z5812,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2650 u20 20),Z7105,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33130 ok33130)
