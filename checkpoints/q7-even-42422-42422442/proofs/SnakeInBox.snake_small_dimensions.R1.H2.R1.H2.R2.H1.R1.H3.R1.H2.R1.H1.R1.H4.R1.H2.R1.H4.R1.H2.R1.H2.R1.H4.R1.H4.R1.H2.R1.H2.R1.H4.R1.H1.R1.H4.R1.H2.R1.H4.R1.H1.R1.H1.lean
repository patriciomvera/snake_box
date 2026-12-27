import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s35486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 82472499068936) (lf 57349)) (node (lf 128104447402149) (lf 1144009973803499566) (lf 1108016358136594520) (lf 128104447402149)) (node (lf 12027736550504384708614) (lf 8855220874082240544808) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 1130512367248523272) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261111941) (lf 3440987) (lf 101164465455116) (lf 110512261111941)) (node (lf 925743) (lf 1080973874818842696) (lf 925743) (lf 925743)) (node (lf 114912724082885) (lf 9371765739143089799212) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 16845488142) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 90170020102166) (lf 99516339626117)) (node (lf 135801968418967) (lf 7379472334386467536924) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443400389) (lf 9371909855430677545006) (lf 16443400389) (lf 16443400389)) (node (lf 132507057856721) (lf 137999850078246) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 319523) (lf 810740302842593320) (lf 108863999754296) (lf 319523)) (node (lf 8389107765) (lf 900815587817930782) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 7896107289032050409536) (lf 1843421) (lf 1843421)) (node (lf 16510779624) (lf 1062963871671484496) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1597587) (lf 3391797) (lf 7305793433487435923464) (lf 1597587)) (node (lf 11745468587) (lf 1135006073083625524) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 9371765736944066543656) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 698136016963354636) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020136461) (lf 3342691) (lf 666610816082149390) (lf 3020136461)) (node (lf 12148170899) (lf 1144026466477916236) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 9298077842039919706156) (lf 14027415751) (lf 14027415751)) (node (lf 132507057823917) (lf 1071941933398343700) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117659959222418) (lf 1080971123422527516) (lf 108861718052886) (lf 117659959222418)) (node (lf 35737953542185) (lf 7896017197248293535772) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 8855301945472603127860) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 1130517868027969592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99517145063557) (lf 1135014319756378152) (lf 134152767569976) (lf 99517145063557)) (node (lf 4362592303) (lf 900819985864507422) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 8855355999663247949896) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347548) (lf 1269848) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 1044909887320686600) (lf 10000375941)) (node (lf 1062944631225090188) (lf 1080963973643788342) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595147973) (lf 9298077839840896450600) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1062934733606715404) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080497675) (lf 3482023) (lf 8560172033800502018062) (lf 2080497675)) (node (lf 93091568007182266614972436) (lf 1135030262339436640) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1071978771065159822) (lf 8264952088618760306734) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438324271) (lf 1062934734277804054) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261056277933637640) (lf 100066497314846) (lf 8707691955289546227748) (lf 1261056277933637640)) (node (lf 516157) (lf 8855401011470265925660) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 9371954894725486215220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1130517868833275972) (lf 16443547829) (lf 16443547829))) (node (node (lf 100617059377319) (lf 1008913530458210348) (lf 129755526299716) (lf 100617059377319)) (node (lf 1581121) (lf 1135017065582231582) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 8855446073854818779212) (lf 123709958095056) (lf 123709958095056)) (node (lf 1148555360443678942) (lf 1130537662861443182) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 7674512144379207122956) (lf 4765048839)) (node (lf 131403384938639) (lf 1080969474624847936) (lf 131403384938639) (lf 131403384938639)) (node (lf 12175328511995280900106) (lf 7895990184446622285868) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789388457) (lf 1130511268139532302) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 663561) (lf 3359103) (lf 7674674278363839266836) (lf 663561)) (node (lf 31339772796967) (lf 819740897712521244) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 9298023799943902789678) (lf 16174948557) (lf 16174948557)) (node (lf 17114718439) (lf 1062939682415673380) (lf 17114718439) (lf 17114718439))) (node (node (lf 8117414155484147122316) (lf 123151745310750) (lf 1071947978161979430) (lf 8117414155484147122316)) (node (lf 1564827) (lf 1134999473395925022) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 7896125297933001785398) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 138001997561926) (lf 17114783927) (lf 17114783927))) (node (node (lf 3825541159) (lf 900827139535339566) (lf 134153707094086) (lf 3825541159)) (node (lf 42336097181701) (lf 1144052852273938462) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892515) (lf 2056219) (lf 1892515) (lf 1892515)) (node (lf 3162383) (lf 639585919782993928) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 90169080578056) (lf 1138821)) (node (lf 101716168319113) (lf 878301994975412276) (lf 134156257230956) (lf 101716168319113)) (node (lf 127008023060679) (lf 7084360464600666636328) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 137997836812296) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3318163) (lf 108861046964236) (lf 900812293645844612)) (node (lf 532525) (lf 1144024269602144328) (lf 532525) (lf 532525)) (node (lf 121510062301381) (lf 8265006130714777223212) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722466349) (lf 747682760227078164) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 864780749122306076) (lf 7231952421693516349462) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8855211860285916020764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832672917) (lf 9298239972726016966702) (lf 14832672917) (lf 14832672917)) (node (lf 132507124990160) (lf 1130533259983028262) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1368227) (lf 864783498371137576) (lf 9076734934150581715000) (lf 1368227)) (node (lf 12953559221) (lf 1080959575597105182) (lf 12953559221) (lf 12953559221)) (node (lf 1810637) (lf 9371846814931498893376) (lf 1810637) (lf 1810637)) (node (lf 16510681272) (lf 1098992668690514000) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 9076680864566774104072) (lf 1409359877)) (node (lf 15772016811) (lf 1144021519816441908) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 8265006128515753967656) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 747682759690207244) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 3342697) (lf 7674521152677973508110) (lf 95118293049483)) (node (lf 16308920467) (lf 1080981569252753494) (lf 16308920467) (lf 16308920467)) (node (lf 16040730823) (lf 9298122878036193493036) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590605) (lf 747682760361295894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825393685) (lf 1144000075715338268) (lf 114359276273686) (lf 3825393685)) (node (lf 11511056563710617616424) (lf 9297978754052024352796) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 103367511432038389123694614) (lf 8265042163909842763828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1675407238955417652) (lf 1130531062167699512) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 6641602578041397330052) (lf 878297596391964716) (lf 9076689904751377694788) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 1080963973643681822) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 8855401035659521736776) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 1071984265065775208) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 9127526408) (lf 13221666949)) (node (lf 1433647) (lf 1144021519950659638) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 9371909852132142661672) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 1130537656284774412) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222795) (lf 3252619) (lf 936826793724870670) (lf 11745222795)) (node (lf 103916265447573) (lf 1144037459110920259) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 7084369475098456277038) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 1130537656955863062) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1286299) (lf 105557613084702) (lf 114360215797796) (lf 1286299)) (node (lf 516147) (lf 9372026939125384740892) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 7379562420672666271798) (lf 6510288969) (lf 6510288969)) (node (lf 16980549813) (lf 1130531062973005892) (lf 16980549813) (lf 16980549813))) (node (node (lf 100617059360903) (lf 1135001675037114412) (lf 8560226107782356140102) (lf 100617059360903)) (node (lf 12953559225) (lf 1080976068271767582) (lf 12953559225) (lf 12953559225)) (node (lf 942183) (lf 9372026965513663807564) (lf 942183) (lf 942183)) (node (lf 9408965512754617893054) (lf 16846323828) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 6789077436038792790028) (lf 13355786375)) (node (lf 1071952929991475342) (lf 1135012667535679552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1925323) (lf 9371729710346070769708) (lf 1925323) (lf 1925323)) (node (lf 16175145129) (lf 1130517865209397262) (lf 16175145129) (lf 16175145129))) (node (node (lf 5570224147) (lf 3506559) (lf 9076680871163843870740) (lf 5570224147)) (node (lf 65424633258007) (lf 1080949679992324124) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709085556937) (lf 8265042160611307880494) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017710) (lf 11006148635) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551960965571011592206) (lf 131948912074782) (lf 134151559610406) (lf 10551960965571011592206)) (node (lf 2056371) (lf 819749693805658142) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 9371864823832450269238) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 1130533262130511942) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727112241161) (lf 963865983540813870) (lf 1098992666073038928) (lf 57727112241161)) (node (lf 11953940561512599404548) (lf 7379472340983537303592) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 1130481580922486792) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 6124985639985762959368) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 7231952413996934955016) (lf 1138823)) (node (lf 828755251310133384) (lf 900818892459933748) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 8855247895680004816936) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033271307) (lf 3473761) (lf 1062926485121859596) (lf 5033271307)) (node (lf 7583834153) (lf 1008918473160097859) (lf 7583834153) (lf 7583834153)) (node (lf 130306960629957) (lf 7527172396562072010796) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 882790749048438804) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691241495) (lf 900827138327379996) (lf 8560117995003019984918) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 6715398554930970476572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184259220) (lf 7379517383576880857140) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986913395) (lf 1130538757541249062) (lf 7986913395) (lf 7986913395))) (node (node (lf 29140078370853) (lf 918841537642201128) (lf 1098979471933505592) (lf 29140078370853)) (node (lf 12685058221) (lf 900818886352863262) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 9371864829330008408128) (lf 14832738461) (lf 14832738461)) (node (lf 1040507) (lf 16846028880) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 8560181037701221892104) (lf 4630618117)) (node (lf 3020201997) (lf 900827140072210486) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 7896107275837910876200) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1130511268005314572) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 3260781) (lf 90169483231246) (lf 112711552966797)) (node (lf 31339638464533) (lf 1135024762163740739) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040730767) (lf 9371954890327439704108) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368016167116) (lf 882790749182656534) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5973155863) (lf 107213658325022) (lf 129752439291926) (lf 5973155863)) (node (lf 106115288719529) (lf 8265042150715703230492) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804653068487) (lf 8855355988668131672116) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007283) (lf 1130534360702631992) (lf 2007283) (lf 2007283))) (node (node (lf 8412526040113556504708) (lf 864785697394393132) (lf 8707800059272789360708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 918839882200645662) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 9371954905720602493000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548160517701820) (lf 15570526312) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 130851011411976) (lf 1543577607)) (node (lf 4228243495) (lf 918839888039215168) (lf 4228243495) (lf 4228243495)) (node (lf 128107132035209) (lf 9298239969427482083368) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 1130484879860072462) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 122893) (lf 3219847) (lf 9530179598) (lf 122893)) (node (lf 134702322458773) (lf 1135039060579942512) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 8855256906177794457646) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 16845553686) (lf 16175194343) (lf 16175194343))) (node (node (lf 10478164980977407000588) (lf 109964249595934) (lf 130852890460196) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 810740295393411102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 8855301946572114755638) (lf 778315) (lf 778315)) (node (lf 69826975162455) (lf 1130534361507938372) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8486285992611741450374) (lf 1144021519279570988) (lf 1044943972181147718) (lf 8486285992611741450374)) (node (lf 614467) (lf 1080981565829988382) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 9298239994716249522262) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 6789032397843495747592) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 82472767504396) (lf 11208417415)) (node (lf 3154485289) (lf 1144021520621748288) (lf 3154485289) (lf 3154485289)) (node (lf 59928551710733) (lf 8264952087519248678956) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 1130531059349127182) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 85766403506204) (lf 9076734914359372414996) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7084306414808068325404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 7896125293534955274286) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584211049) (lf 1130504672680280102) (lf 7584211049) (lf 7584211049))) (node (node (lf 1573020) (lf 138551552344094) (lf 8707746009480191049784) (lf 1573020)) (node (lf 9224227824150015983770) (lf 963864884028997662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9224371956932425629850) (lf 9371909859828724056118) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 1107994370387132486) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31338833158153) (lf 1008913530592428078) (lf 9076843033735778336848) (lf 31338833158153)) (node (lf 13490495621) (lf 8855211866882985787432) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 1130493675550572552) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 9076464691784659927048) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 8560117987306438590472) (lf 1204363)) (node (lf 1044936279962452104) (lf 1008905283517022260) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 40136939708425) (lf 7896026211044618059816) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1107970729612066824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3162467) (lf 134149814779916) (lf 13624270987)) (node (lf 1466419) (lf 1080976073842098252) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 9371846803936382615596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 85222083985428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782145171) (lf 1008892084880957468) (lf 882787996242837526) (lf 118209782145171)) (node (lf 3825655861) (lf 8855220867485170778140) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9371765743541136310324) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1130511270958104632) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044026257412) (lf 1008913530189774888) (lf 127555697705016) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 1080962874132037662) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 8855446067257749012544) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 138004547862616) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 8560226073697495678984) (lf 9463472261)) (node (lf 130303739076749) (lf 1008906378532118582) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 9371846801737359360040) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 1130517865075179532) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3211631) (lf 7674674275065304383502) (lf 918828892453707914)) (node (lf 64324987297813) (lf 1144031966183538774) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040648847) (lf 6715425586424339398702) (lf 16040648847) (lf 16040648847)) (node (lf 9298226494919463764140) (lf 85222218203158) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155849) (lf 95668450738206) (lf 747687704002871332) (lf 5973155849)) (node (lf 12953526453) (lf 7896125283639350624284) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 9298122882434240004148) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662517) (lf 16845832248) (lf 16443662517) (lf 16443662517))) (node (node (lf 88859811120685952419553314) (lf 963864889196724268) (lf 1107993268392230980) (lf 88859811120685952419553314)) (node (lf 12819292335) (lf 918844280247222302) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 8265105227498765598796) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529086) (lf 1130534364192292972) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 7674485122781442850828) (lf 2617368583)) (node (lf 25841409253391) (lf 963877535526600768) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 6715398563727063498796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 747682759824424974) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 663567) (lf 3441021) (lf 675621313871790100) (lf 663567)) (node (lf 9002839869819446395028) (lf 1144052852273938499) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965257) (lf 7527136368864564609070) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 882795697320525860) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312397) (lf 117658683621406) (lf 107763280150566) (lf 10537312397)) (node (lf 1548443) (lf 918826688060915742) (lf 1548443) (lf 1548443)) (node (lf 1810635) (lf 8265042165009354391606) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 16845930564) (lf 16577880279) (lf 16577880279))) (node (node (lf 2751782949) (lf 819750800632234030) (lf 127556637229126) (lf 2751782949)) (node (lf 1663171) (lf 1135030259721961502) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 9372026976508780085344) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 5460875831733246869512) (lf 3449251) (lf 3449251)))) (node (node (node (lf 335881) (lf 3490135) (lf 7674674273965792755724) (lf 335881)) (node (lf 385065) (lf 963880284506996808) (lf 385065) (lf 385065)) (node (lf 59928551661581) (lf 7379517379178834346028) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130534357884059662) (lf 16040943819) (lf 16040943819))) (node (node (lf 3557007381) (lf 774708756574732316) (lf 9076843000750429503508) (lf 3557007381)) (node (lf 101717107859607) (lf 6420241642551826022428) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 9371864819434403758126) (lf 1728659) (lf 1728659)) (node (lf 7584161873) (lf 1130512369261789222) (lf 7584161873) (lf 7584161873))) (node (node (lf 1835200) (lf 774711505823563816) (lf 891813887195267128) (lf 1835200)) (node (lf 4362575901) (lf 1144008871808172062) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 9298239977124063477814) (lf 6510321693) (lf 6510321693)) (node (lf 16577896681) (lf 114359611883600) (lf 16577896681) (lf 16577896681))) (node (node (lf 7046897705) (lf 1080971124630487086) (lf 134154378182736) (lf 7046897705)) (node (lf 1630279) (lf 7084333443002902364200) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1130504670667014152) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 7305586267904576503816) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 6125057697579801018376) (lf 548871)) (node (lf 101716168335497) (lf 1144009971319988270) (lf 15972810840) (lf 101716168335497)) (node (lf 14430052551) (lf 9297942731852075089960) (lf 14430052551) (lf 14430052551)) (node (lf 6778560549) (lf 936833943771676680) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368171745412) (lf 3473755) (lf 882782498684698636) (lf 92368171745412)) (node (lf 4362444841) (lf 1135017065582231619) (lf 4362444841) (lf 4362444841)) (node (lf 130306155323595) (lf 7379562415175108132908) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564993069) (lf 698140415546802196) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10537312389) (lf 878300893853155356) (lf 6789149499130388987926) (lf 10537312389)) (node (lf 105015642742935) (lf 7527046286976412385308) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161584277) (lf 8855446057362144362542) (lf 14161584277) (lf 14161584277)) (node (lf 1085498367919587536) (lf 1044926383417786406) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 352291) (lf 878300894658461736) (lf 936849883469054008) (lf 352291)) (node (lf 4094009373) (lf 918829986595848222) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 8265042170506912530496) (lf 15101305037) (lf 15101305037)) (node (lf 135256306679992) (lf 1130533262801600592) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7674728314962298044424) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1135014320561684532) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 7379562412976084877352) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 698139315498287116) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167620109) (lf 3178857) (lf 9076464695083194810382) (lf 5167620109)) (node (lf 16308936883) (lf 1144026463994478659) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 9371864818334892130348) (lf 16040730827) (lf 16040730827)) (node (lf 139104396091597) (lf 1130537656821645332) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870385950048390) (lf 1134992876326379548) (lf 936831191771381782) (lf 963870385950048390)) (node (lf 4362543157) (lf 8855247889082935050268) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 9371810779537410097204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 101165472350264) (lf 2007157) (lf 2007157))) (node (node (lf 125906229469349) (lf 1144006675268616232) (lf 7674737355146901635140) (lf 125906229469349)) (node (lf 4362592287) (lf 918834384642424862) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 9298077857433082495048) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347516) (lf 2056280) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 1062924286098604040) (lf 11074117765)) (node (lf 1062952877763674252) (lf 1135007172595253302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 110514274869385) (lf 8265105207707556298792) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1130533258238197772) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497671) (lf 3195253) (lf 107761669537806) (lf 2080497671)) (node (lf 93091568025196665124454420) (lf 1135030259721961539) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1071978771065127054) (lf 8855247898978539700270) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826438291503) (lf 1130533258909286422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261056277933621256) (lf 100060054863902) (lf 101166076067876) (lf 1261056277933621256)) (node (lf 499763) (lf 9298122869240100470812) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 9298239976024551850036) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007221) (lf 107762542116932) (lf 2007221) (lf 2007221))) (node (node (lf 96218610196615) (lf 1080958476085461027) (lf 9076870048736472842308) (lf 96218610196615)) (node (lf 4362575929) (lf 1144024264971190302) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 9298167931624653324364) (lf 843877) (lf 843877)) (node (lf 1148555360443678910) (lf 1130538762373087342) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 666609716570521612) (lf 9597689991)) (node (lf 131404458745999) (lf 1080969471201927232) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679563) (lf 8264925065921484406828) (lf 1679563) (lf 1679563)) (node (lf 15638241481) (lf 891797947900542990) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023080049508360) (lf 3383707) (lf 828743701202665492) (lf 1225023080049508360)) (node (lf 31339772698647) (lf 900805692213149724) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 9371810776238875213870) (lf 15101206729) (lf 15101206729)) (node (lf 140203773452463) (lf 1130533259848810532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 34636696838159) (lf 123158389325854) (lf 1107976775717814310) (lf 34636696838159)) (node (lf 2056383) (lf 1144006672784883742) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 8265060179407863906358) (lf 2056415) (lf 2056415)) (node (lf 16577781975) (lf 1044943975603830854) (lf 16577781975) (lf 16577781975))) (node (node (lf 2751782921) (lf 918829992434565166) (lf 1044949469739286608) (lf 2751782921)) (node (lf 11953940561512800755778) (lf 6420241649148895789096) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990891) (lf 698134917183275016) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 78074452492296) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 6789149491433807593480) (lf 1204357)) (node (lf 128105521160357) (lf 864790095440904244) (lf 135255768875116) (lf 128105521160357)) (node (lf 15503909063) (lf 7379508369780556333096) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 1044920334828765192) (lf 15638241445) (lf 15638241445))) (node (node (lf 109962438189190) (lf 3375457) (lf 936825694213242892) (lf 109962438189190)) (node (lf 7583834157) (lf 963882476215304259) (lf 7583834157) (lf 7583834157)) (node (lf 130306155323589) (lf 8855301941074556616748) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429613) (lf 1130494775867523092) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 864776894858919964) (lf 7305739397988488773654) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9297933718055750565916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443285653) (lf 9372026949020989390894) (lf 16443285653) (lf 16443285653)) (node (lf 132507124957392) (lf 1071947981182058534) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1400995) (lf 878307491728326696) (lf 114361557975096) (lf 1400995)) (node (lf 12953559213) (lf 1135002771930857502) (lf 12953559213) (lf 12953559213)) (node (lf 2072797) (lf 7896125303430559924288) (lf 2072797) (lf 2072797)) (node (lf 16376463544) (lf 1130537660848177232) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 107761266884616) (lf 2483101701)) (node (lf 1417261) (lf 864791194952532022) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 8855301938875533361192) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 1130494775330652172) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 3178861) (lf 675618015336906766) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 1080981565829988419) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027382927) (lf 9371909854331165917228) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590573) (lf 1130494776001740822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972877333) (lf 1144021518205829148) (lf 1107967979624792086) (lf 5972877333)) (node (lf 106115288719541) (lf 7379562406379015110684) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 8855337974269622157364) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675403390463279156) (lf 1062950677531951160) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 8412526040113757855906) (lf 810742501865848876) (lf 108864805060676) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 1135007169977434142) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 9298122893429356281928) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703836) (lf 1130534363923857512) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 9076842994153359736840) (lf 13221798021)) (node (lf 3154468903) (lf 900825489529700416) (lf 3154468903) (lf 3154468903)) (node (lf 128107132035269) (lf 8855446054063609479208) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 10403020812) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 3277175) (lf 114358739402766) (lf 11745222791)) (node (lf 101716973625493) (lf 1144037463741677664) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418185) (lf 7379517380278345973806) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1130538756467507222) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269907) (lf 107215269134366) (lf 1107975676206186532) (lf 1269907)) (node (lf 516123) (lf 9372080982320913285148) (lf 516123) (lf 516123)) (node (lf 778333) (lf 7527136373262611120182) (lf 778333) (lf 778333)) (node (lf 16443547829) (lf 1062957274601717828) (lf 16443547829) (lf 16443547829))) (node (node (lf 127005875364007) (lf 1135014320024813612) (lf 8707800060372300988486) (lf 127005875364007)) (node (lf 106115624304824) (lf 1135019264605519902) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 9372081008709192351820) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 16846340214) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 7674521151578461880332) (lf 10134610055)) (node (lf 1071961176664260750) (lf 1135014321366990912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663115) (lf 7084360466799689891884) (lf 1663115) (lf 1663115)) (node (lf 132506789159081) (lf 85221681332238) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 3539327) (lf 107762072190996) (lf 10134659219)) (node (lf 65424633159703) (lf 1134992876326076444) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579145) (lf 8855337970971087274030) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 11007123492) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 131954482479134) (lf 7305793459875714990136) (lf 10551960982613777399830)) (node (lf 1400987) (lf 864785690750451742) (lf 1400987) (lf 1400987)) (node (lf 1728667) (lf 8265105215404137693238) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 1071965573368102982) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3825541157) (lf 963877534318641198) (lf 1107999865461997648) (lf 3825541157)) (node (lf 13758963909) (lf 7527046293573482151976) (lf 13758963909) (lf 13758963909)) (node (lf 1990819) (lf 698139315229851656) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 6789068426640514777096) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 7305739390291907379208) (lf 1204359)) (node (lf 1044936279962468516) (lf 918833290969448500) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535120453701) (lf 7084369471799921393704) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1071941932593037320) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3490145) (lf 1107962482066653196) (lf 9597722763)) (node (lf 925737) (lf 1008918479804039244) (lf 925737) (lf 925737)) (node (lf 121509793800333) (lf 8265042159511796252716) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 1130512368053829652) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838725143) (lf 918820090991370268) (lf 8707691947592964833302) (lf 5838725143)) (node (lf 1515577) (lf 7379481341585722294300) (lf 1515577) (lf 1515577)) (node (lf 134154513055892) (lf 8264961099116549947444) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986896979) (lf 11140382747) (lf 7986896979) (lf 7986896979))) (node (node (lf 88255274414894044227608610) (lf 963877533915988008) (lf 1107986671322464312) (lf 88255274414894044227608610)) (node (lf 12685058205) (lf 918833285130780702) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 8855401031261475225664) (lf 16980353181) (lf 16980353181)) (node (lf 2072827) (lf 127553751547992) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 9076689871766028861448) (lf 2483200005)) (node (lf 7315234853) (lf 918834390481076278) (lf 7315234853) (lf 7315234853)) (node (lf 57730333810761) (lf 8265042157312772997160) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 891797947766325260) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 3309933) (lf 747675609374965774) (lf 774704907278172292)) (node (lf 64325255864357) (lf 1135024766928781398) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681671) (lf 9298239971626505338924) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167084) (lf 1130511268676403222) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825377289) (lf 94568939094046) (lf 130851950936086) (lf 3825377289)) (node (lf 12953526455) (lf 8855337961075482624028) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 9298077846437966217268) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662517) (lf 1130537659237564472) (lf 16443662517) (lf 16443662517))) (node (node (lf 1368103) (lf 900827139401121836) (lf 114362363281476) (lf 1368103)) (node (lf 12953575607) (lf 963875879145439262) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 9298239987019668127816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 16846225512) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 134149546344456) (lf 2617319431)) (node (lf 3154436111) (lf 918839882200670272) (lf 3154436111) (lf 3154436111)) (node (lf 1044949476249747652) (lf 9372026945722454507560) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960348811304) (lf 698140415144149006) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5435940877) (lf 3375485) (lf 6124994653782087483412) (lf 5435940877)) (node (lf 6936804533563976614036) (lf 1144046255204073539) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965261) (lf 9297978763947629002798) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058031) (lf 747687708499165220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164998020038606868) (lf 112161125400606) (lf 7231952430489609371686) (lf 10478164998020038606868)) (node (lf 1564861) (lf 819747494782369822) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 9298023804341949300790) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975031351) (lf 1107993270875504708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8486322021408760414342) (lf 810743593928343587) (lf 1107994367903858758) (lf 8486322021408760414342)) (node (lf 680003) (lf 1135024762163740702) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 9372026971011221946454) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 7674476113383164837896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 6125057699778824273932) (lf 13355901063)) (node (lf 4362461229) (lf 918844280247222339) (lf 4362461229) (lf 4362461229)) (node (lf 59928820162629) (lf 8855247897879028072492) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 1062934733740933134) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161207443) (lf 107212852936732) (lf 114359142055956) (lf 14161207443)) (node (lf 101717107957927) (lf 7379454319987958022172) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 8265060175009817395246) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 882796796832153638) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1835164) (lf 139648916504606) (lf 9002893914660080746552) (lf 1835164)) (node (lf 1548349) (lf 1008900880973791262) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 8855446061760190873654) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 1130538759688732742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57728185999397) (lf 1080959575597105187) (lf 127557308317776) (lf 57728185999397)) (node (lf 15369609413) (lf 9371720700947792756776) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 747682759421771784) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 81372987424776) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 8707691939896383438856) (lf 1335435)) (node (lf 1400875) (lf 1008905279020490804) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 8264961092519480180776) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1130538755527983112) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 5534689832924518449166) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1135019267223158860) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 7896125292435443646508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 1044920335634071572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 1008913529384468508) (lf 9076680872263355498518) (lf 118209782145159)) (node (lf 35737953558569) (lf 9297942725255005323292) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254343) (lf 7379562419573154644020) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 891813891691561016) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413531813) (lf 1080956280485314600) (lf 9003074058645175894072) (lf 99517413531813)) (node (lf 16980091037) (lf 1135006070465789982) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 9298239982621621616704) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 130852286480472) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8707800026287440527368) (lf 10000343173)) (node (lf 130304812884109) (lf 1008913531129298998) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135164195684672269221896) (lf 7896125290236420390952) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 85221547114508) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3285391) (lf 828740402667782158) (lf 7527046286980775231620)) (node (lf 93089501971846011145191444) (lf 1080987066810892384) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978771065159878) (lf 7084360467899201519662) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007367613317292) (lf 137998776336406) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261038683465875464) (lf 107214061027358) (lf 8560036937906308562980) (lf 1261038683465875464)) (node (lf 12416622761) (lf 8855355975473992138780) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951382) (lf 9371909858729212428340) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 891820488761327684) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811084653856798556166) (lf 963877534184423468) (lf 13154058308) (lf 88859811084653856798556166)) (node (lf 17114325175) (lf 963880277192015902) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401323098192) (lf 8855401037858544992332) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544902398014) (lf 1099008061853302892) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764852231) (lf 3375433) (lf 639588118806249484) (lf 4764852231)) (node (lf 61026049777679) (lf 1008911880586788928) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 7084333445201925619756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 1130494775464869902) (lf 15638257865) (lf 15638257865))) (node (node (lf 106505) (lf 3473789) (lf 82473304375316) (lf 106505)) (node (lf 9002857884217955877012) (lf 1144052856904466556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7584096337) (lf 7896071250339426730030) (lf 7584096337) (lf 7584096337)) (node (lf 17114718443) (lf 891802896575283236) (lf 17114718443) (lf 17114718443))) (node (node (lf 14832345237) (lf 117653516083230) (lf 108862791794726) (lf 14832345237)) (node (lf 2056381) (lf 963862685005709342) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 8855337975369133785142) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 936857584546742342) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833174565) (lf 864786796906020910) (lf 129755660517446) (lf 31338833174565)) (node (lf 1728707) (lf 1144037459110920222) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 9372081019704308629600) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 5534662808028219293704) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598025) (lf 3539287) (lf 828739303156154380) (lf 598025)) (node (lf 7583686697) (lf 1008916274136809539) (lf 7583686697) (lf 7583686697)) (node (lf 100344827939109294114947140) (lf 7896026213243641315372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 1130537656418992142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 127553281785876) (lf 99516339626131)) (node (lf 135802102669479) (lf 6641602571436743295004) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 936839992360697894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15033958556) (lf 878296496611885096) (lf 8707755016679445807160) (lf 15033958556)) (node (lf 8389140541) (lf 810743593928343582) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 9372026953419035902006) (lf 8389369933) (lf 8389369933)) (node (lf 16577896633) (lf 138002668650576) (lf 16577896633) (lf 16577896633))) (node (node (lf 7046766601) (lf 1135002774548742190) (lf 1108013059601662040) (lf 7046766601)) (node (lf 12027736550504451858498) (lf 7379481348182792060968) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 882790748243132424) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 7674521149379438624776) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 6789140484234552836104) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 1144021519413788718) (lf 16375513176) (lf 128105521160359)) (node (lf 15503794375) (lf 9371729708147047514152) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 1130517864806744072) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3490139) (lf 9076680866765797359628) (lf 109960357789828)) (node (lf 368681) (lf 1135017070347386952) (lf 368681) (lf 368681)) (node (lf 130305886871749) (lf 7527136367765052981292) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 1130485979774369812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147990677) (lf 819744752848519196) (lf 8781397859094644441110) (lf 12147990677)) (node (lf 135801968320663) (lf 7895981168451274506268) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443400341) (lf 9298167915131978907694) (lf 16443400341) (lf 16443400341)) (node (lf 132507124990184) (lf 1130531060959739942) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 417827) (lf 819747502097350696) (lf 8707800052675719594040) (lf 417827)) (node (lf 8389107757) (lf 963865983540641822) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 8855337980866691924032) (lf 16980386013) (lf 16980386013)) (node (lf 16510779576) (lf 1071971070926241872) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 1089541) (lf 3506485) (lf 882780299661443080) (lf 1089541)) (node (lf 15772000427) (lf 1144013272338382900) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7527136365566029725736) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 698140415009931276) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167751181) (lf 3211625) (lf 6124994650483552600078) (lf 5167751181)) (node (lf 12282388627) (lf 1144026468625399884) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 8265105209906579554348) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091565) (lf 16845537300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117659959222406) (lf 1135014318951071772) (lf 8560226081394077073430) (lf 117659959222406)) (node (lf 3825639465) (lf 7379517370382741323804) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 7527172400960118521908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329300533) (lf 138001058037816) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99517413499013) (lf 1144021519011135528) (lf 891820484265033796) (lf 99517413499013)) (node (lf 8523358271) (lf 963870381587218462) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 9371864833728054919240) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675216444) (lf 1062977065811017832) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1098953083654438920) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1135014320695902262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 8855401018067335692328) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 1071941932861472780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154370575) (lf 3277173) (lf 8560181040999756775438) (lf 3154370575)) (node (lf 101716973740181) (lf 1135030264486920288) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978770662473870) (lf 9297969756748374245422) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503521126143666995246) (lf 1071941933532561430) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 237595) (lf 107214597963806) (lf 107763145932836) (lf 237595)) (node (lf 499739) (lf 9371909845535072895004) (lf 499739) (lf 499739)) (node (lf 6510288983) (lf 9372026952319524274228) (lf 6510288983) (lf 6510288983)) (node (lf 16980549861) (lf 138001863344196) (lf 16980549861) (lf 16980549861))) (node (node (lf 127005338443943) (lf 1080958479508570156) (lf 130855037943876) (lf 127005338443943)) (node (lf 1441187619047702584) (lf 963882476215304222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 9371954907919625748556) (lf 942181) (lf 942181)) (node (lf 1148555360443547838) (lf 16846274670) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 9076464693983683182604) (lf 10134560903)) (node (lf 855780147877691534) (lf 1080971125838446656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772262603) (lf 8855220876281263800364) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 1130512367651176462) (lf 15638241449) (lf 15638241449))) (node (node (lf 3422724115) (lf 3408255) (lf 8707691946493453205524) (lf 3422724115)) (node (lf 65424767508519) (lf 918820090991067164) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 7527172397661583638574) (lf 16174948553) (lf 16174948553)) (node (lf 16040911023) (lf 1071946881670430756) (lf 16040911023) (lf 16040911023))) (node (node (lf 52228882882575) (lf 131948911812638) (lf 11140792358) (lf 52228882882575)) (node (lf 1466539) (lf 783720896249823262) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 8855355989767643299894) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 1130531063107223622) (lf 16577781943) (lf 16577781943))) (node (node (lf 7046766631) (lf 918841538044854318) (lf 1062963868517204048) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 6715389554328785485864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1130480481410842632) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 5534689829625983565832) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 747672310840082440) (lf 1335429)) (node (lf 128104447385737) (lf 864790088998453300) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430036103) (lf 7896017203845363302440) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 1130531058946473992) (lf 16443613413) (lf 16443613413))) (node (node (lf 109962438189188) (lf 3408225) (lf 8707800028486463782924) (lf 109962438189188)) (node (lf 925741) (lf 963882483530252364) (lf 925741) (lf 925741)) (node (lf 114912724033677) (lf 9298023798844391161900) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 828747553519894548) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080563219) (lf 878307490923020316) (lf 7674674279463350894614) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 9371720694350722990108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134155184259268) (lf 9372080992216517935150) (lf 134155184259268) (lf 134155184259268)) (node (lf 132506990739664) (lf 1130534359494672422) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1466531) (lf 900812295390167080) (lf 1044936275599753272) (lf 1466531)) (node (lf 12953559197) (lf 1144009971319816222) (lf 12953559197) (lf 12953559197)) (node (lf 1810589) (lf 8855355995265201438784) (lf 1810589) (lf 1810589)) (node (lf 2056315) (lf 1130538760359821392) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 7674737322161552801800) (lf 4630585349)) (node (lf 3020251173) (lf 864791188510081078) (lf 3020251173) (lf 3020251173)) (node (lf 57730333745221) (lf 9371810772940340330536) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 828747552983023628) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3195245) (lf 8781325797102559870990) (lf 95118293049477)) (node (lf 1482805) (lf 1080981571400237142) (lf 1482805) (lf 1482805)) (node (lf 16040845521) (lf 8855446056262632734764) (lf 16040845521) (lf 16040845521)) (node (lf 130307497500845) (lf 828747553654112278) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825393673) (lf 92369915805726) (lf 10067050518) (lf 3825393673)) (node (lf 101717107974313) (lf 7527172387765978988572) (lf 101717107974313) (lf 101717107974313)) (node (lf 118211661586583) (lf 9298059832039456702516) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675407238955302964) (lf 1130533261190987832) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 8412490009117514285188) (lf 878300894926897196) (lf 936856480538820676) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 1144014369366392862) (lf 4228243487) (lf 4228243487)) (node (lf 2089183) (lf 9371909869724328706120) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703804) (lf 1130537662458789992) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1105927) (lf 3260741) (lf 127552476479496) (lf 1105927)) (node (lf 3154468879) (lf 900825483422752832) (lf 3154468879) (lf 3154468879)) (node (lf 114912455598217) (lf 9298167911833444024360) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960349040680) (lf 16845471756) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95667109314694) (lf 3449251) (lf 1071934784022446094) (lf 95667109314694)) (node (lf 134702591025317) (lf 1135039058432458864) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448841) (lf 7896026214343152943150) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090799) (lf 10066550806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269899) (lf 109962102112286) (lf 11006574628) (lf 1269899)) (node (lf 1007679) (lf 774711497837576222) (lf 1007679) (lf 1007679)) (node (lf 761939) (lf 7896071254737473241142) (lf 761939) (lf 761939)) (node (lf 2023543) (lf 1130533261996294212) (lf 2023543) (lf 2023543))) (node (node (lf 6715398561535624495238) (lf 1144008874291871788) (lf 9076734941847163109446) (lf 6715398561535624495238)) (node (lf 565315) (lf 1144026463994478622) (lf 565315) (lf 565315)) (node (lf 942147) (lf 9298167937122211463254) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 5239505895649074839560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 675616915825278988) (lf 11208351879)) (node (lf 1071961176664227982) (lf 1144019869408149568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679437) (lf 7379508371979579588652) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 137998239465486) (lf 15638012073) (lf 15638012073))) (node (node (lf 12013707411) (lf 100066497421366) (lf 108861583835156) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1144000075715035164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353741) (lf 9298059828740921819182) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 16845668388) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 138549404860446) (lf 7674728341350577111096) (lf 10551960982613777399822)) (node (lf 2056363) (lf 900814488306286622) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 8855401025763917086774) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 1130534361642156102) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 2751766537) (lf 1008901984982138926) (lf 13959364688) (lf 2751766537)) (node (lf 125907840344261) (lf 7895981175048344272936) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 698140414741495816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 7674512142180183867400) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 7674674271766769500168) (lf 1335431)) (node (lf 1044928033423917192) (lf 963869287243235380) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964805) (lf 7379517376979811090472) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1130534357481406472) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3514795) (lf 9395961868) (lf 11476770955)) (node (lf 925761) (lf 1080976071694614604) (lf 925761) (lf 925761)) (node (lf 130305886822541) (lf 8855337969871575646252) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 936833944576983060) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838921751) (lf 918841536836894748) (lf 9076626829067826954262) (lf 5838921751)) (node (lf 35737953558581) (lf 7527055294175667142684) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269451923604) (lf 8855256909476329340980) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577896691) (lf 16845684774) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274378863047984037892) (lf 1008898686447255592) (lf 12348751928) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 963869282075574302) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 9298122889031309770816) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 138004279394392) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 108860778528776) (lf 4630683653)) (node (lf 7315234829) (lf 963870386754863158) (lf 7315234829) (lf 7315234829)) (node (lf 48933703852041) (lf 8855337967672552390696) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 1130512367516958732) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 3342701) (lf 91268994875406) (lf 918820095354028164)) (node (lf 64325255864341) (lf 1144031964036055126) (lf 64325255864341) (lf 64325255864341)) (node (lf 13624729743) (lf 9372026947921477763116) (lf 13624729743) (lf 13624729743)) (node (lf 8855504637150434525356) (lf 1130512368188047382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972860937) (lf 94562496643102) (lf 134150485868566) (lf 5972860937)) (node (lf 12416639145) (lf 9298059818845317169180) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 8265105214304626065460) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 1130538758749208632) (lf 16980549875) (lf 16980549875))) (node (node (lf 30239724216359) (lf 918828892922937388) (lf 1044942872669519940) (lf 30239724216359)) (node (lf 12953575599) (lf 1080969471201902622) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 9372026963314640552008) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 1071986461069115419) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 135249057988616) (lf 4764803079)) (node (lf 7449468967) (lf 963875884313002048) (lf 7449468967) (lf 7449468967)) (node (lf 936859236700815496) (lf 9372080988917983051816) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282160193960214593576) (lf 1130485979371716622) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 122889) (lf 3391869) (lf 6789077440436839301140) (lf 122889)) (node (lf 9002857885867424759972) (lf 1144046259834699888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 9371765740242601426990) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 1130494776941264932) (lf 17114734831) (lf 17114734831))) (node (node (lf 10478164998020038606860) (lf 112155286855710) (lf 8560118003799113007142) (lf 10478164998020038606860)) (node (lf 1548467) (lf 864783491727163422) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 7527172402059630149686) (lf 1827037) (lf 1827037)) (node (lf 13798700558169410289718) (lf 1130538759554515012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8486322024707295297670) (lf 810743601377476654) (lf 13288276038) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1144031961552699422) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 9372081014206750490710) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 630578720528236552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 90169349013516) (lf 13356032135)) (node (lf 385069) (lf 918844288233209928) (lf 385069) (lf 385069)) (node (lf 44535388872717) (lf 9371756731943835041836) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130533258372415502) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 756694358065217564) (lf 1107966880113164308) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7895963154052764991516) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761491) (lf 8855355985369596788782) (lf 1761491) (lf 1761491)) (node (lf 7584194665) (lf 1130511269750145062) (lf 7584194665) (lf 7584194665))) (node (node (lf 15033958556) (lf 139646432993310) (lf 9076680890955053170744) (lf 15033958556)) (node (lf 4362575925) (lf 1080958476085461022) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 9298167919530025418806) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 13288824902) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112224777) (lf 1080959579020197934) (lf 8781713142954398154832) (lf 57727112224777)) (node (lf 13758931077) (lf 6641611585233067819048) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 1130494775062216712) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 6789077433839769534472) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3277107) (lf 9002839845076273135624) (lf 1597579)) (node (lf 3154485291) (lf 1008913530995081268) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 8855256902879259574312) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 10402988040) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3260771) (lf 6789068429939049660430) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 1135019264605519939) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707854107422429315212) (lf 8265060173910305767468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091621) (lf 1130531059751780372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100065692762246) (lf 1080953531236483100) (lf 107762206408726) (lf 100065692762246)) (node (lf 4362543159) (lf 9371729701549977747484) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 7527136372163099492404) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 1130512370469748792) (lf 16577880243) (lf 16577880243))) (node (node (lf 95119098552453) (lf 1080971124227833896) (lf 129754720993336) (lf 95119098552453)) (node (lf 1564735) (lf 1144013269854748702) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 9372026958916594040896) (lf 8523604055) (lf 8523604055)) (node (lf 68727329366109) (lf 138004682096728) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 9076734907762302648328) (lf 11074084997)) (node (lf 846771849111306380) (lf 1080963973643681827) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99135754527523827993837576) (lf 8265060171711282511912) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 1044920335097200652) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 3309935) (lf 101164599672846) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 1080987063388209219) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999913480043151502) (lf 7379508373079091216430) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 1044920335768289302) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275651919880) (lf 98966985670686) (lf 91270471270436) (lf 1261056275651919880)) (node (lf 12953526441) (lf 9298077833243826683932) (lf 12953526441) (lf 12953526441)) (node (lf 1108003719927611542) (lf 8855446060660679245876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072821) (lf 1130512371275055172) (lf 2072821) (lf 2072821))) (node (node (lf 88859811120682653817520134) (lf 1008900885470511148) (lf 9076843027138708570180) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 1008916274136809502) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 9298122895628379537484) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544365527102) (lf 1130537662727225452) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617434119) (lf 3408201) (lf 6051198665889813790732) (lf 2617434119)) (node (lf 131403384971431) (lf 1008911876090257472) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249731208) (lf 7379481350381815316524) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257833) (lf 1130504671069667342) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435924489) (lf 3506557) (lf 8560036929110215540756) (lf 5435924489)) (node (lf 9002857885867424645268) (lf 774704900767727644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 8265006131814288850990) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 1130512369127571492) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14832345229) (lf 117660831105054) (lf 8707800042780114944038) (lf 14832345229)) (node (lf 1564851) (lf 1008898681950502942) (lf 1564851) (lf 1564851)) (node (lf 1810587) (lf 9298059833138968330294) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 1130517868967493702) (lf 17114783975) (lf 17114783975))) (node (node (lf 22542605918217) (lf 864786790463569966) (lf 9076870049835984470086) (lf 22542605918217)) (node (lf 1613893) (lf 1135039055815114782) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 9372081028500401651824) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 6789041405042750504968) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 3359067) (lf 8707691942095406694412) (lf 4899282953)) (node (lf 532527) (lf 1008916280780783688) (lf 532527) (lf 532527)) (node (lf 100344237589254090412032012) (lf 8264961094718503436332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1130538755930636302) (lf 1941613) (lf 1941613))) (node (node (lf 10537312403) (lf 783715955829489692) (lf 130851816718356) (lf 10537312403)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 1130517866820010022) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1335331) (lf 783718705078321192) (lf 9002902921859335503928) (lf 1335331)) (node (lf 4094074925) (lf 819750793317302302) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 9372080996614564446262) (lf 6241755165) (lf 6241755165)) (node (lf 16577798329) (lf 1044949473161969744) (lf 16577798329) (lf 16577798329))) (node (node (lf 101716168335525) (lf 1135002771931029550) (lf 15570108504) (lf 101716168335525)) (node (lf 12027736542807803314182) (lf 7895990182247599030312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693605) (lf 1130511267736879112) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 675614716802023432) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 1106053) (lf 3227941) (lf 738665111585325064) (lf 1106053)) (node (lf 128104447402121) (lf 819754099167117364) (lf 134155988795496) (lf 128104447402121)) (node (lf 13490512007) (lf 6715425583125804515368) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 85221278679048) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3539291) (lf 107761535320076) (lf 900812293645844612)) (node (lf 7583670313) (lf 1144024264971190339) (lf 7583670313) (lf 7583670313)) (node (lf 112713566560397) (lf 7896071249239915102252) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 1130493676355878932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147925125) (lf 878301993364799516) (lf 91269531746326) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482309) (lf 9371954891426951331886) (lf 16443482309) (lf 16443482309)) (node (lf 1085498367919587536) (lf 1062940781927301158) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351843) (lf 878301994170105896) (lf 9002947957855609290808) (lf 1351843)) (node (lf 8389107741) (lf 1008901980485435422) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 9298059838636526469184) (lf 15101304989) (lf 15101304989)) (node (lf 135256306679992) (lf 1130534362313244752) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 872488965) (lf 3359031) (lf 8560172030501967134728) (lf 872488965)) (node (lf 11745452171) (lf 1144013269854871604) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 7896071247040891846696) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 738675560435449868) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 3228009) (lf 6789077437138304417806) (lf 42334217805837)) (node (lf 16308953267) (lf 1008923970718318659) (lf 16308953267) (lf 16308953267)) (node (lf 14966988999) (lf 8855401020266358947884) (lf 14966988999) (lf 14966988999)) (node (lf 132507057627309) (lf 738675561106538518) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675913) (lf 1144003926019784732) (lf 8707800033984021921814) (lf 1543675913)) (node (lf 4362543145) (lf 8855256896282189807644) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 7896107282434980642868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675407238955417700) (lf 1044936279022436408) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 125906229502117) (lf 783720904101576748) (lf 8560181070686570725444) (lf 125906229502117)) (node (lf 4228309039) (lf 1008906378532012062) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 8265105225299742343240) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050138345532) (lf 1130533264412213352) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 1107960283043397640) (lf 11074183301)) (node (lf 1062952877763625100) (lf 1144014371850010678) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455614601) (lf 9298122875837170237480) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 1130534357749841932) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 3211639) (lf 108861181181966) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 1144037461594194016) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 9371756733043346669614) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 1130534358420930582) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 253979) (lf 105564055535646) (lf 108862657576996) (lf 253979)) (node (lf 1007677) (lf 9298239962830412316700) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 9372080995515052818484) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 1044942876092203076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100616656707719) (lf 1080971124496269356) (lf 936857580050448454) (lf 100616656707719)) (node (lf 12953575609) (lf 1008918473160097822) (lf 12953575609) (lf 12953575609)) (node (lf 876647) (lf 9298239989218691383372) (lf 876647) (lf 876647)) (node (lf 1148555359906676926) (lf 16375832692) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 81373255860236) (lf 11208302727)) (node (lf 1071961176664260774) (lf 1135012670153392192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980235) (lf 9297942734051098345516) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 936833944174329870) (lf 16175145161) (lf 16175145161))) (node (node (lf 3422740499) (lf 3441023) (lf 101165002326036) (lf 3422740499)) (node (lf 65424767508503) (lf 963856087935860764) (lf 65424767508503) (lf 65424767508503)) (node (lf 16175079633) (lf 7896107279136445759534) (lf 16175079633) (lf 16175079633)) (node (lf 17114718383) (lf 1130537657895387172) (lf 17114718383) (lf 17114718383))) (node (node (lf 10551816850382935736334) (lf 131952334995486) (lf 129753513033766) (lf 10551816850382935736334)) (node (lf 1466523) (lf 810742494416699422) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 9298077847537477845046) (lf 1728715) (lf 1728715)) (node (lf 16577650871) (lf 1062958374113345606) (lf 16577650871) (lf 16577650871))) (node (node (lf 57728185999399) (lf 963865988708352046) (lf 1071971067906162768) (lf 57728185999399)) (node (lf 11953940559313576148996) (lf 7084324435803647606824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 698136016694919176) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 6051198663690790535176) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 91268592222216) (lf 1597573)) (node (lf 128105521160329) (lf 878307492533633076) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 8264952085320225423400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 1062934733338279944) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3440993) (lf 114358605185036) (lf 1006739467)) (node (lf 532521) (lf 1008918477656555596) (lf 532521) (lf 532521)) (node (lf 130306155323533) (lf 9371810775139363586092) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016382146554406048989228) (lf 1130504671472320532) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838659603) (lf 900805692213452828) (lf 828744800714293270) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 6641611578635998052380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960373522580) (lf 7084369478396991160372) (lf 120960373522580) (lf 120960373522580)) (node (lf 1990771) (lf 1130537658029604902) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 900827139132686376) (lf 1062950674377670712) (lf 1351717)) (node (lf 16980123837) (lf 819754091852234782) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 9298077853035035983936) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 13959913552) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 891787498916200456) (lf 2483134469)) (node (lf 7315234859) (lf 900819991971561526) (lf 7315234859) (lf 7315234859)) (node (lf 48933166948361) (lf 7527172394363048755240) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 882790748511567884) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 3244397) (lf 82472901722126) (lf 112710479093893)) (node (lf 29140480991253) (lf 1135024764781297750) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966988943) (lf 9298167914032467279916) (lf 14966988943) (lf 14966988943)) (node (lf 139104127393965) (lf 1130504671606538262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877321) (lf 92363473354782) (lf 127553416003606) (lf 5972877321)) (node (lf 12416639157) (lf 7896107269240841109532) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 9371846808334429126708) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549875) (lf 1071957876786708536) (lf 16980549875) (lf 16980549875))) (node (node (lf 8412526037914533249156) (lf 878301994438541356) (lf 8560226106682844512324) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 900825483422728222) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 9298167929425630068808) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 1130538761970434152) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 129751499767816) (lf 1006706695)) (node (lf 7449468971) (lf 900827140743299136) (lf 7449468971) (lf 7449468971)) (node (lf 128106595131529) (lf 9371954888128416448552) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 698139315632504846) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739465) (lf 3187075) (lf 1107963581578280974) (lf 1006739465)) (node (lf 134702591025301) (lf 1135039055815114819) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192781) (lf 8264961095818015064110) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 10403102742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286173) (lf 109955995164702) (lf 129753378816036) (lf 1286173)) (node (lf 417835) (lf 783718697226534942) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 8265006136212335362102) (lf 1007709) (lf 1007709)) (node (lf 69826975260759) (lf 1071964473856475204) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8486322024707362447522) (lf 1144008871808360492) (lf 114362497499206) (lf 8486322024707362447522)) (node (lf 581699) (lf 1008923970718318622) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 9371954913417183887446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 8707538819708075819020) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 1144019866924638272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162635) (lf 7527082324569524437036) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855486620552901755048) (lf 1044920335231418382) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161191059) (lf 89620666892316) (lf 936830092259754004) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 6346436651858344083484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353737) (lf 9371846805035894243374) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211053) (lf 828753601303609382) (lf 7584211053) (lf 7584211053))) (node (node (lf 15101075613) (lf 138546787147806) (lf 882806687940509752) (lf 15101075613)) (node (lf 2056347) (lf 918828887084204062) (lf 2056347) (lf 2056347)) (node (lf 1663131) (lf 9298122883533751631926) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 1130537660177088582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7046766629) (lf 1008901980485607470) (lf 8707908152260916215888) (lf 7046766629)) (node (lf 15369576645) (lf 8264916056523206393896) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 738675560167014408) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 666607517547266056) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 828737104132898824) (lf 1597575)) (node (lf 1044936279962468488) (lf 963877534721294388) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259987013) (lf 7527091329569755938856) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1098963530357309448) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3539297) (lf 129751768203276) (lf 11476787339)) (node (lf 11216124835161132335144) (lf 1080976068271767619) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8707854109071898132676) (lf 9298059827641410191404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 1130517865612050452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447049751) (lf 963856087936163868) (lf 101165136543766) (lf 47832447049751)) (node (lf 31339772813353) (lf 7895990175650529263644) (lf 31339772813353) (lf 31339772813353)) (node (lf 134155184144532) (lf 9297978767246163886132) (lf 134155184144532) (lf 134155184144532)) (node (lf 16443662547) (lf 882806692436803640) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274414891845003001860) (lf 1008898681950724136) (lf 8707908139066776682552) (lf 88255274414891845003001860)) (node (lf 12684992669) (lf 1008905279020367902) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 9371909865326282195008) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 129752774836312) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 936823495189987336) (lf 4630814725)) (node (lf 59926403915789) (lf 1008906383028650038) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 9298059825442386935848) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 936833944040112140) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 3162479) (lf 7231952417295469838350) (lf 918828891447050372)) (node (lf 33538661720085) (lf 1144031961552699459) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966907023) (lf 9372080991117006307372) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368015970476) (lf 1130517865746268182) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5973155861) (lf 107213926793246) (lf 6789149506826970382372) (lf 5973155861)) (node (lf 106115288703145) (lf 9371846795140289593372) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568553951430) (lf 8855401024664405458996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664576181) (lf 12349300792) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88858040197222780681601030) (lf 918841537910636588) (lf 1062957271447437380) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 1144019866924613662) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 9372081006510169096264) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 1071986464089030764) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 6789041407241773760524) (lf 1543626759)) (node (lf 7449468943) (lf 963875879145463872) (lf 7449468943) (lf 7449468943)) (node (lf 8560226109437932765320) (lf 6641611587432091074604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 738675560569667598) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435940873) (lf 3416479) (lf 7674521155976508391444) (lf 5435940873)) (node (lf 9002857885867424759956) (lf 1144052854756982908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 7379562416274619760686) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735727) (lf 1130504672546062372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127663780156267462668) (lf 112163272884254) (lf 101166210285606) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 900812289282998302) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 7896107283534492270646) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 13154607172) (lf 17114783987) (lf 17114783987))) (node (node (lf 1384489) (lf 878300895061114926) (lf 9076843028238220197958) (lf 1384489)) (node (lf 1630403) (lf 1080987063388209182) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163)) (node (lf 3416479) (lf 76974940848136) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 3473751) (lf 91268860657676) (lf 1122313)) (node (lf 7583686701) (lf 963880277192015939) (lf 7583686701) (lf 7583686701)) (node (lf 59928820162573) (lf 7084369473998944649260) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1071941932995690510) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 878294296783290396) (lf 9932832788) (lf 1220629)) (node (lf 105015777091735) (lf 9297915703657241051164) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 9298077843139431333934) (lf 1990867) (lf 1990867)) (node (lf 7584194641) (lf 891803996086911014) (lf 7584194641) (lf 7584194641))) (node (node (lf 15033958556) (lf 139651063988254) (lf 107764488110136) (lf 15033958556)) (node (lf 4362575917) (lf 1135001672419213342) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 9371954895824997842998) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 16845946950) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825541129) (lf 1080959575597277230) (lf 129756331606096) (lf 3825541129)) (node (lf 8412634141899923931268) (lf 6715398561528040243240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 828747552714588168) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7231799291609604079624) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 101164197019656) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1080971125033140276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 9297978760649094119464) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 16845438984) (lf 7986815079) (lf 7986815079))) (node (node (lf 3020005387) (lf 3309923) (lf 7674512145478718750734) (lf 3020005387)) (node (lf 12282405043) (lf 1135019269370642508) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 8855355984270085161004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823949) (lf 1062934734143586324) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117657878806662) (lf 1080949679992627228) (lf 891795195497594902) (lf 117657878806662)) (node (lf 3825655849) (lf 7379508363183486566428) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 7896071253637961613364) (lf 65426915254295) (lf 65426915254295)) (node (lf 16309182643) (lf 936849887965347896) (lf 16309182643) (lf 16309182643))) (node (node (lf 125905692598437) (lf 1134999476013858856) (lf 130854232637496) (lf 125905692598437)) (node (lf 4362592311) (lf 864791188308672542) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 7896125307828606435400) (lf 6376054815) (lf 6376054815)) (node (lf 68727329366077) (lf 138005219033176) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 114358336749576) (lf 13221568645)) (node (lf 1062952877763674276) (lf 1080963977066709046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912455614661) (lf 8855355982071061905448) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 1130531059214909452) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3342703) (lf 7305793436785970806798) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1080987068958376032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071971074081079438) (lf 7896017207143898185774) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69826572574767) (lf 1130531059885998102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933637652) (lf 98960543219742) (lf 8560118002699601379364) (lf 1261056277933637652)) (node (lf 864792845495992488) (lf 9371864809538799108124) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108007568553853078) (lf 9298167918430513791028) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007269) (lf 936856485035114564) (lf 2007269) (lf 2007269))) (node (node (lf 88859811120685952352403462) (lf 1008900880973979692) (lf 127556503011396) (lf 88859811120685952352403462)) (node (lf 1144019871287656622) (lf 1080973869248479262) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305041) (lf 9371909871923351961676) (lf 15101305041) (lf 15101305041)) (node (lf 115457101795695841518534718) (lf 16846258284) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3424585) (lf 6789068428839538032652) (lf 4764917767)) (node (lf 105015105872015) (lf 1008913531800387648) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 7527055302971760164908) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 882790748645785614) (lf 16175145189) (lf 16175145189))) (node (node (lf 663565) (lf 3539325) (lf 7231952420594004721684) (lf 663565)) (node (lf 1499191) (lf 783712100156686364) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 8855301942174068244526) (lf 15101206733) (lf 15101206733)) (node (lf 16040943791) (lf 1044925283906158628) (lf 16040943791) (lf 16040943791))) (node (node (lf 121506572181645) (lf 123156241842206) (lf 114360350015526) (lf 121506572181645)) (node (lf 1564843) (lf 1080956277062172702) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 9371846809433940754486) (lf 1827027) (lf 1827027)) (node (lf 17114783959) (lf 108862053744710) (lf 17114783959) (lf 17114783959))) (node (node (lf 57727112241189) (lf 878307492130979886) (lf 130855172161606) (lf 57727112241189)) (node (lf 55530505183301) (lf 1144046255204073502) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892547) (lf 138004279394331) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 7674485120582419595272) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899282953) (lf 3391835) (lf 9002839847275296391180) (lf 4899282953)) (node (lf 7583834159) (lf 1080973869248479299) (lf 7583834159) (lf 7583834159)) (node (lf 100344827939109294114947084) (lf 8855256905078282829868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 10403037198) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12147925139) (lf 783712101566103580) (lf 6789140491931134230550) (lf 12147925139)) (node (lf 100617327796375) (lf 7084324429206577840156) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 9298122879135705120814) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 91269867700262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 878297596123529256) (lf 9076689898154307928120) (lf 303139)) (node (lf 4094074909) (lf 864786790262095902) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 7527172407557188288576) (lf 8389369885) (lf 8389369885)) (node (lf 16443580601) (lf 1130531063778312272) (lf 16443580601) (lf 16443580601))) (node (node (lf 92919941079177) (lf 1135014320159031342) (lf 15838576728) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 8264925063722461151272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 891797947497889800) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 9076473698983914684424) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p35486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4224fc589093d4e1e2d285c0a70b181433a86fb0d694e0e1719342a703062492a537f807602129bec7670619145e01d85138a26155c28b536d80c24db29a0c06126824ba29bdc7670a794de6107808aa6ef00ec04153518ace158429b4849909223440309350a6eb00e40415373807202129b8c2e303794dbe2b38536a6cb0f540229364858b0b241628370a6db18ac99d92e8a6d7118c26052e983024ba29b4c6710d1d4d9e0ac8170a6774cec42b5365892a0fda9b1c52b0ae14d862d48570a6834d0440b535f879a0f9a9aec6270d894d6e31383fca6b3056402080b48a7f14fc40b535780aa0ff29aac7570bd91c6638c8370a6a7234444d85ce83a706240e9535190aa4b92974c62d25d14d3e17d81d2a69b146416f8122a6970f349a4c02d07cd4d1e3e687f8a68b00b49975343830218bc0de52a18c6e4a829a0c83b10b24b92315c3cf0c56146c1ff533f89ea1502454c8a9102d4cf60ac817aa6532344994533b9112205299cc5f10ca14cde9998650a66b0ff4999d2d111454cc612a81baa65f0f342ff83e68a7f20ec42c83fc8a7b14f42af853ea65b13d429d532b8e2a184c2f6532990920f9a993c04102b24bd298cc2eb263122a641d88a90c990c3e0328088861b0c341ae830ea64b00e497f52c782fe4b1a98cc18126314c8e01e932180d2022298fc18105ca079c0de92d90ca54c76005800702394c6e003811ea633188c02e81bc85bb1d7c3b0812085b30b741aa82d8a62f051c3c8859907621eec90a816aa62b16a42018536a4ab01d492a525d8b5a1b543e04125877a4972090c12500260482283c7610a0d4c4e0c3804303511aee23184bc8d6f03ac08445d38d76174c35b53118c421942987c61703614c362818570a6170294846530987720c1a983c0eb023d479e8f391e30dda4792982c8cf10a60ff20cac17f005e08dc0ca5303820a0b5a980c09301994bfe04980b6a5fb06240eac64103a94bee1da9264a5f323ac41cc351108a20e2473c2f111ce20ae466882aa5ef03f494452f5812602d2979c14d029202d2978c4f70e414bbe4618854a5db2294461c8d111854bae0c5822300454ba617281bca5cf00542f652e58c5e0ff61e783fca5c70f3c03083fea5c32024462c8bb11894b7e14f8370a5bb062431e85ec9193018c04b481b9192206a96dc64f03764b6642188a29e6708841324ea39e660ac475152d78bda1e5c38d857091ab05fc92781988faf23543eb888d0b694b562bb87a087cb0f341f252d3879e0fea968c8cf10a54b3e0bf81948f471e3c3d152cd80ca02123d0c78f0f414b2e3c783810f451c5e3cb8716a5930f342fa842907c91c5e38b8570a58f0ac42fb8033032d4b162fa842d0ca1025e1108097019902f63a487ae817302e400480bca58716241f58498a583051c1d4811102d54afe3a287350bd94af61c2868d0f4d4aee449889510811ec63ca83b70b4e1f1431c838f0b0a1ec433a87d0a573169c95a52b78f26162c39e87b2a56b1e541db87c6a567149c958c7d90ff54abe2c787b08fa31e4c3d787b10e2a18342f6408d830e00f430a82cd041206ba045c08d000e022a3e7c0050fa21f3a956c52f0ae14aae2db87bd2553238444552a782864a9644787e9919a1fa23e4c3bd0f914a8e30582010cdd4a860c482f9040a074a94fc6f10c3a194a94ec5f70329141e1dd87c28a0314042838570a5370e340b9529982f2161c0b85297854e0dc294ac7430f0d4a4e1eb84450c6a103a948c29f06114a3e0668019023d4a3646788a2a51703ac09147c98f2a1f22944c3d5030e012c01152878b1215c2942c221047922de46788b6a5071284253852d0ae14a0673c8e770ae149fe40288a4a4fb185c02583f6909f2224427527b823a0064066480591a22012406c0ed06e11f563ea880c8137053404d4879a4920f9a3fbc8790fed49e62c1846309be126293bc19d004549ce2559272a4d349a43fb52758d7a09aa3efc7f70fbe222c2db5273895209aa938c79503aa18f432087c8a4df19040e9525f8dce497a936c18903a949ae075811ca4bf118c92f526991c6222a933c10301fa008a932c22104d5498e2c4850ea4c349442db525f89ba130292ec7950b5a1b9c3e3525b8312190c0ea48af919222ba92cc7930f61495e4688848a4ab190c0e9487191c621c2929c7cd1119494690d888c90f3238c4694875912a21e23ecc7d910e920b643c88951059493e4278889101549361c59236a49719b422e47c38f2a1f0a001c003000217d41f286512493212446888a4a48f19d435952459046233446c52438442099a920c2210d5a067c11f523f8fb6237291ec09d247719f491b522d870648b291cc18b031a0dc291bc221048548d640788cf108d489614a82891929488e3c79222903348941e247ed907e1f3646b87ec843f1f3440c821ea467066c918c39104790dde1bd8377192d208646b8820a45f0f641ed8570a45b15fc34387a6a4570a7c914c22107220dc2913c1450afe054a912d21b107d488e2bf87a4a443200c421c8cf101d1f763ee884291331f3444c85cea43f03ac011521d89ea144290dc8d711a9486641e921791c61fda90ac8e90fff22543ff48e191c62382909c391047d1f6e3ed87f2a42305142bc837902a516ee0a3859b074605aa2dcc5bb0a9616e2907c67b06d615c2906c4690975) (ReplayFast.packedGroup 6 0x90a3dcd2f90f71517630b81aca8b711240455459a7c62152a2bc03d035151562d4936aa8a716a429b5451807a020aa27c313061a0b8c60c544d806e4d7aa25c62303d206eaa24c62f00c209549b45447a7da118c2aa84baa88b098431e926ca657098499554438eee13fc38e80f4a74b017c9d2544187660f2aa1fc5b5106a2232a1ec64103a150ee11485eca873157c2b384c0a86f0e2416a5435878205e2a19d2490b8550c617c8120a85f095c362542d8bb61ac2a15c1e1112550a63a1850ca84f16bc0bc542580d2020a964c4732591508e2318496a84316bc0b9541f80ca020aa0ec5850f55506e9479386a8331f349085417829e05ea429c05d10a50b3e167850ca82b16042875413a292036485854119146503e96892e4a66f18841fe85f5266d50362fa8650a81705742b854098bea06f2a03c463258550162f98650a7b300c49ec54038df2170aa00d3ff177604446ab53ff822a044c5d053fd84a606ea9fdc03f27f318241fb53f7822610029fac03f00d2021201ac035265d4fce99985c2a7e3081c0338086a27f0a9407a513ba27644fc0f29136a7df143c2b38498a7db118c24c46559002154a329c3f70c2614422e1c6550b86194a9f5c60f277d4fa6034929c9dbb3b6c76e8570a7cf4f7c2fa803527cb22949f1d25726bd4f8602c82530c4606ea9efc5f50c9d4f7631d840ea7b74b9499d9342a7b311d496453d58f161c543c453c780b64e0a9b4d36925c94f162f98654a743183c1fb53938abe159c25e5383a5ca18bc1299368a6e3486c442536990b24d3640b81baa27707e40f0913aa65718f40e8528f8aaa4a3a98fc5a50d754b6e338938ca57b190c207529d8c6a103a947c559097949ee1ea9392a4e3188c98f522d80824f12907c62325b5238e2f8934c91af01ac93d48cf80d64a3a466c18924e1232e3cc920e91830f549ea48bb80e24dc244fc421274122763779368912b0f54995489380c24e0a444c17f2539221e3c792bc817b1e4c05e47b18f624ae20a9c14502a5059e0a3816682db051c0b647a98f1e1ea20c9c17f032506660bf8198832f05fc0cb4155828a05520abc14502ad05460a2815087c70f341f143e9879a0fa20b5c14702d505a60a38168837f06040df41b7830206da1ffc3cf07fd06ee0c081ba837306040dc47b98f221ee23dfc7910f7d1eee3c887ba8f6f1e443db48858f1e48b23d2c78f0f4910061e784008f4f1e3c3d347bd8f221ef2422c42d278d200642288008feb21143fa4837912a20da441c895112521b644a886c903b222440e47d391121f4a42bc88910ad21ae460886a90c3230443047e591821f9242fc8cd10bd208e4668822906b235c41a47cb91ae1f2a434c8d710d1218e4718862904f238c413429d91760a72440c8bb119511864678460800b233c00245cf913e173a43fc89d0b9d154e443855290fb22042a948659106154a431c87d0aa520de4428552906b21fc2a9446190c6118240ec86508c10d4641b83508f9720d41a8429d903a0a72002c7cb00091f4e3e98004a6b7016c9ad53d780ca4dd29a1c06126854c3e0c3930ea5e31e5c97841958bfa065292ec79524b94b9603092e4a55f1e4c95752c783e64b1a951c637254503d60a580f48e431e5c39047c18f2a1f023e2c7950f891f1e3ca87c683a306240e841cf8312073a0b0c14902c106c60c381b0835f061c0d741ab830e06aa0d6c187035907360c481cc8cf71e6433d47af8f261eba3d6c7930f591eae3c987aa881f0f5c20742ab831a0aaa0d4c18703511ece3c987b2a4470e1c91143f787aa0fda937c07124dd4e662d69398917318fc45c52a180e24a8292dc07524b549f61ea927ca7ab12341fb53d386ca0d7c18453d1838204821fdc621079e4cdc1fd53cf89ea14da9dbc2ad0d6d4ca62169328a4ab080c92a42478e2a1dda0dec62303024edc0de424184820d5c12353cd8ab213029cbc55306a24e5c44253cb8de219329e4c6d90e154f1e01a83e6a78b0564084801901654b6e0f292daa78719d4358528d83ae020a407c621101e4a3498853658c1e4d92915c3b924551fce3f98351272f225441b537181d64f0a41dc06704064d3a40bc83b102d4d360fc939690a7079c9b8480f83020f3c4078853037a4d341ff53c3860a048a9e0c2f306e14efe231849aa77b018c04252db8302095437892daa77719d4906453f8c4214fa9dcc5ab0f914ca601a932925894ede96c8650a4df0624182926ea76b4cd432753b38ace15029a7c189269d0f9e1e685f507cd4e961e793a4a76311a4358530d8a124c32994c8a5079a17d49945349879a17d49a453af830206f29b8c1810c464dc20eac07103120c140ea53ad8c420ff29d5c159021149560c49254a753032401153a78b0217029d2c51d07fd4cc60c09330a4ab0be492a53a38bea1874378864ea74317cc988539f8c424cd29a7c641269d4e7633b857090f30f340168878a737492498853998dce1f229cbc6f50c9d4d8e29893629143205c2e7883b1141234625b857091730f5c0398535081d226e36285cf1172234444d53958b1214429c9c04907ee142426152ab8b324aaa9c8c3c102e122b646888ac8987118c2b844bf897e158426147e1919e1f829b4c2350bf611e49b4538f807602229c6c6c5117f205c41d88bea71700fc04253898b5a48ba419c8e31066)) (q (ReplayFast.packedGroup 6 0x56860a5814d2b41569e0eb95a6a60b524c1ac836b048656442b7855d0962126c98281d72b4a569e71481d903ca389ca3e8e3cab4b052c0a682352b3a566c23b92891df607648a45305897212c40a5814d2b4a08d4ace959b08ee0f549448efb1eb6008c8a4862f00c217640ca83f71006104498255a58962052c0a68e370dee569471382332b3a566c1ea80232b462712ad2c4b1029605340c392890046566c54c95a38db20332ad0c1ad030e175c011559f87460f12acec14b029a26d44db8022ab37566c23b84731c5d566e71b84791e7d564eac981ef03ca3b4aac9cedf03b23c0aa49c35906d6090c0a5814d2926008c72081871dc208c40a488f92b26028c4da55939c8215bc2ae849b0962034473954b98ade1574ac994b907ed564e221844104295256a4a84a91ecd525631780612929524e1ac836b048656447838e410ade15741ea83d7093a3d2c7b380310c5e0184a498ee10462180c0ec89b7259e11d44018f81108652569fe84b11ce5524e2eb81ad29263e941069596a927075c78383d71ece018431783d51e96105ca4980610c5e053440a93e10376525473955918ade052c2ae814d0312008c1ea85d7093a564c72095911dc206b4accc1ff2b2f036c7075591829208c4ac855938aba15bc1ea849d2b265632a3dd47b1111564e2ae856f07aa127411989b72b26392aacac1391c75564e1ea84791ead56362eb83d707aa0524ac682352b2326dcac7c0a311f556367178e331c4e17ec0d681d703fe08046f18e3d005a10c437a862127ca193aac5ce451c8217c41ac836b0486052c1b0814d1c52099c12a95890466389c0c39289004638bc1eb8e3300c2105c9075589829605344d489a70045561e1198e26ab0b05340a592891c5e00f40238de31c4610c49f35583895638caac0c58b2aff0e5405e54638c8601d4a31557d820a0cfa0d5c2cd035555ee05381548d3f1a4c34f85ecaaf3183c306850c8cf31e6433c8570aaef15e4a6f4107820e1d0c289557589ea143aab9c2d12a991d1e113826a8e6f1cdc3a385ecaae31a8c24e556f8af25562ab6c5792ab255ae92985b6aad349a42dc46598cb210242295567815e0582ab2c5670ac214eaab1c16d2ac349a42da555f91c2485c1d8952502da1af405f84c4a76716a49d984c4aabb13d42d48403262a14e4aadc74d02164c5a9b5c4e126d555661c180a102a9555e2c6873d2a9d55560e08268aaa7103425f5551838e0c32aa7c39b0f5d544e2c99512aa9b18540d8554b8b5210342625549877a09b63af85ab0f8909a6136835f04d1551e3af925caa8b01bc20748878aea539444355438d46125aaa0c1c1061954fe36b9534aa7b0704a9dd3d304cd54e63ee8552aa6f169ca9ac3bd0f8d54ce2c29258aa6319040e7552f89fa03d2a96c38f24b154ae03681ccaa534e0425f55278d7e54961d885a10f79548e14d82ecaa4311ac04d54eb81ee53aaa8fc57b0f4d03b638e80eca4eb02fc93a551d8b5a4ad2a8dc7610f8954663c8878f1b6d545e3e5882905d9491692282bcaa2b15ec3d4551387364962a88c57b110d0d3e1a7822d05790d261a482beaa1f19a410c47d38fa6173aa86c6a10d2a17b2a85c3a50f7521d633a860d0d61149e43a8526a9cf0e64a7355098d7e1ef2a83c73d2a0554163a6810b061920b641682f0aa070e642c287aeaa0321b423d54ff90561feaa73c58529cd53f631e81cea9f723843de54f989f203d2a7bc23d29eb18440d754f38cfa1e9aa78c19b05a953be27a8538a9db102c2f654eb8e460b5aa74c06d0045539e3529258a9cb237444185b0a9c70ec43dd94e1a42a05b2a6fc0f902a553761b2823ea9b71af466880bf25f5536627a850ca9af0d7c11f54d58ea61eeaa69d4a508f51fc623e886b0fe121d643a88e890db21b446e54d191b621ac23f54cf8a2214349d0c049274106a602381a8a99b042c3a6830aa997070413247fd8fca1ff2a64c603005d531e305803d035953160f5802ea7d311249f454c3806e5274927932ea43f01ac90f54c18c5e06ea076c0ed055551160369444a97f1be432754bd8b4e1f12995c06d265552ee31192c4a97312a424d54b7805210bc9af54b5808606b2a51c04729455136301944ca96708040d754638c2e012ca3154b180e20be40e947cf808e185416881ae821f17dc017409f8bee1874378947b005d01461e7817f00a2009c45288a3100a4b4444483ff021e027c3e754af8082056435b82ad28ea4d7aa25c25b289512de25a84b7261952b621f88c0a9574c1440154a98c12112c460c0451181529e23f94a590d62192a32c20128c9234625a88d0a66318a499854a38416182ca50c2cb035d5276159949ca93f180c1f2549d8c02065aa4dc41907f95266232867aa92f0a7c185549584920332a49c85707f9524622083f6a91f190c0e8548d80ce4dd2a45c6f9083a193aa44c3e52492193a017c02f04624b3aa43c05d05c64ebaa42c615035d520e01b8417032e49fc98854818aaa14eaa3fc391246d51f630581aca5b307949fe92d9258951ee40288a50c9d51e627a9360a8ef16249df547590a21f540cb5473a81e200aa38c065089e0212a08d4110c9d51be0ac8172a8db0984066546b8a3a106c1ff5469807a0212a33c603259e493c9af54658c6e182ca31c1d303a206bc91581aca8c3185c0d7545f86be) (q (ReplayFast.packedGroup 6 0x17f601f803b0a1d06ae98281ab0bfa3a847628f0b81be380a762c4b11d6303446f34ea19bc638b601f8e29807622ce2ae856b0a1d17f606d81ab0bf717ec06a8e208bf703842588e36852f0a5c7ad84351ebd0a5e20f84231ef106ae982800d001e0d641b582430ade15941b0855d0ad6232c14b82670bfa075c2fd81ed03f607dc45983670ad6389c71e8e2d0c1618dc9a781aa9167036c2fd48079166213c1f241ab8bda06ac39045fb8bfa075c1b58361052e099c2ae85650ade15ac4659305001a003c1b385fb100e0f7478581ef03d6382c6fb86370c124d3c2f6877f0e41201e2fd8de306d64c141b0829704ce17f440386ef0ce209246fd889d115622dc9ae95908bf74c1401e94b90aba15bc01f849d06b20dac1218361052e099c2fe8807029215942b585fb1e1638bc0f781eb1e8e3c5c41d92a11ea63ac47a1853b0a3e2c140518c9a8bf70dac1b08297260a00f4a5c855d0ade00ec37786710bfa092401285650ad617ec713889d115622dc06f86c52292189c9398edc8bf71bbc2ae856b03de07ac2fd84791c7a38b43bf85108bf717ec338958d0d1d201e7099589007607bc0f58ea11f523cbc9508ec502563e6a2fec297260a009471495831e1608cc2fe92cf1006201c45b88af2b26384c01f8f4eab273c2c2fe823304920dac1b086710dde1b1434786272b2200fcacd92731e7556461b583611bc637fc06f92731c05560e1ac836b048609241b0826b2b06562433886ef2b22378c06f889d1c0622ac93988b726ba37faac8c55d0ade0f7424e8149007a52e471380df08f2452464f84e702e55626709803d1dc9560e2fd802504664b3c4018807101622dc457884f2b06562472255838bf60f7433886ef0d8a227434786272b06566a785cf0b009600fc6f74f0b9bf600f476c4e29852e4c140128f0b297238a42fe92cf100622dc1b583610492038406d8e371c8a49cc33886ef0d8a189c7194f0b86d60d8414b826b0492052c0a6928901c2036c71b8e451e1649cc33886ef1c66189c02a86c507fa22f642b88bcab0b3ac478b956385f24c72785ce2f08323c2aa49c4ab1f093c2e7178e33085612ac71b4e2981b6389a40dc59b2ac50a5e40d8297029a034471480cd1bcd38a606d881b852e0d641b58243260a524c78594b9004a389c6f185fd03da4b3c401884310365614714958f80a64cc2ac2c6ef1c4e17f401281ed259e201445295851c7a0814ac3d5951c59561630e864f087238ea40dc35906d6090c0a6958717c50a5e1ac836b04864c14a498f0b2972563c713829703ae07bc0ec8e3d2b0a38a214bc5fd0dde00940a492cf100e206c9c18e2104ae4e4414b558f8aba15bc982803f093a0d641b5824329263c2ca5c814d2b1e56440ca8807115e227406880cd1cbd564601f814d1db211e462f8257019a395aac7c03f2b223b6423c958eab23075c01f81ef03b2563c23c8f472b0a3bcaac7c27918bd3c2ea5c856f0aba3914772958f2b22384c01f849d1e9e11e45f581ef03b23c2aac8c0db1c89563e2fe8e4503ae0654405884f2b1e00fc06d8e12ab1f39140128f4f2b1311e41f45493a60a0d641b582430ade052c0a4855d029a4a2401e8047093a524c7a78e451c263a8423c8235160656240d080f918dd56265f581e303f63c2e7858fa92b0b18dc0e854938aba15bc0a6814b25121274982803d06b20dac12186710dde5624ac78de3292638a40e8861b0c6e38f40fd9584a927078ca49558f846a564423c8c5f04f22faaac4c03d029a052c94480252b12563cac8c0db1bf5563e23c85fb113a5636459958b909e0fa2ac4c1d70dde19c401e8de3292638a41008e3d0c3a5612a49c2550c52014c9c6d38d03754c161ac836b048615bc0a583610aba05349829589030e063c94495a1004612741eb94932b1e08d4ac68e451c5e38cc714958b04ce1bbc12a8e3d13f208343358de308322782ac7c55d0ade12741b5814906c239047db959904ce3c1c12a89e5014e2402a49c35906d6090cac4814d0296061c011855d0ade4a2424e81492b3a23ecac9835906d6090c2ae856f029a052cac49289093a061c011818f260a0d84ac6826729255626982835906d6090c0a58361029a5644a5c959d2b12099c0c480231c960524ac7559381463902ac4d4b9292756249c1856f029615940a694930312008c1eb84c4ab0f095c0668e20a97352e4ac38e40ab234c141ac836b048615bc0a583610aba053424e83d500460624133938329265624a5c95a51c8152e611882351dc1524ea49825704a63c2aa49c56f0aca15742b58e5904aa4a029c1c14d01994c161ac836b048615bc0a583610aba0534ac89493260a0994ac994b9030e4a24ad08023093a0f5cad38e291c4238bc71980592706105c20c8e3d041a378aad3c2352b4e5622a5cc36106b20dac1219591260a0994a49856f029615740a695a5046a52e4ac4802307aa1274ad3d59d08f23bcc1298e5eab4b38a47108e2704a608ccac454b986c20d641b582432b224c141329493046a5624a5c95a709c25692ad3c149046a23e4051959cab4b0a044e254b986b20dac1219493260a0d84ac882652b2625e42ec856f0aca157424d84bd2b3a52e4acd5593ab2215bc0a5855d029a075cad382352b1209ecad095932b52008c4e286ff09365692ad4c56f0aca0f5c4e386ff0979) (ReplayFast.packedGroup 6 0x7a43274e138afe0e1c3d34e0ba4320f12703c43108723d0a701c075291d37fe0a481709bf701a425e4df386720f2a6f6c015002e18c478d4de7829205ca577c6050cdd17ee3af8536880317ec20080d101aa378a200c5fb010210046f18e2100d638940978e3a880317ec040804d06b205241b080df01b6380c6f3806f00da01ac6ff8df31bda18bc0b883cb1c0e14742008859102e37ec13c8aef037e0bac70c44019be618bc2004dfba66212c47094aef8bf637cc0f2877d1c1517ee040806500d2018c57785fb1c6603447314aef9c4a034472945fb8102018c6fd814902e20d841ac851d079602040318dfb0aca05240b9817100ce001c2ae85c115de17ec714c12b1d1117ee0408007029205c40b9855d0aca170457780631bf601942b580690a720d841b5806704ca17ec0958e4e9bf739ac71d4aef829605241678109089a0cdc04545fb829605240688253170a04ac0888e23199a0cac084408195de17ec71481ab1c4e37ec040835902920d842ae856b02e20f2c167850e9c532bbc0d585fb1c6e389c7144e458bae17640114e37810a17ea713c60f007e1134ac64dfb8bf615742b593770a1d2bbe7c780df1f122bbc6fd932b2ae537ee2fd8f8906b205241b08203079605c2577c5fb1f120624ac1945b15de075c0ff8dfb1c6e389c71e8e451c5e00dc2fb842927ca4e8a71bc5fb1f120624ac1945b15de075c0ff80df1bf738dc79f8f851efa4524a64861d0de217d47854aefa8b615bc2ae85fb1f120624ac1849906d6052c1ac8149029a5114acd8e371efa37ec1eb8023007a08f48a481ef15de028c5f5559b8bf63e240c4856f029615940a6959d007a566aacec5fb1f12516c0c495832b4200ec06f8e3d1c5e10a4ace55a18ade052c2b2814d2b37008cac5c3d709755116115958b288a566aac5c03d2b4151160c49583288a562c2148e3d04623b7aac5c1892b0651140a5814d2546562c1eb80230076037cacece271c7a391471181ef0df218749f3545b8ade17ec7c48565040e516c25d559b9c6e08c48a45445a88a38baaccc2670199562e2b785650aba15ac71982311db9560e0a5814d07aa00fc011557381b238827c4cf8901be392aa71c6d904cd51161188ed89f133e247ad8e37276a034473353b586d60d840a680cd26af12e41334f899df638dc2fd81ab0ade0dac1ac8565029a0fe4030862f01a2399c06684bb0db2092433a9357047a45240ec81bb1022201401785ef0c021acc39e8f88a6af18bc030814b029a4a2401e8f3f251a06ec40a885725ca104420b8087041a3df2951c3f91bf53de69518f4308563de2951c42f086a3cfa762c14902e9385e2d094e28bf717ec7628e169e3718141b3856b0cea17b43bf877d0e413b162fd8f1a8c9712ac73745fb8bf63b14951864b0ade15949ab863509894d5e951836b0c960d649ab823d03561c0430293b5030e052c0a683d7088a008c0ce866ea54705341ac836b26ae08f40d587010c9605241b080cd04ce562c9515357a6ae052426f8172a76b15bc2b284c4a6af4ed40d593570aba15ac28653b583561c0439e85d2a6af1c042ae856b0916112c9d095830ba54d3e0238514a6930cbc16b4f71a44206ea797cf2f084610647a14f2f9e7610bc7af4f1f8056009c7134ec59c7a036c7054eb1808e55ca325c64b09623ac2325cec51bc517ee2fd8f1b1c2d17ee2fd864b0872036c71d4e6b81a239aa785c805114a1932325c5fb1bc603446f384ab1bfe108470345fb8c963c7c79780db0bf605340a592891c5e07ec30e93a31e16228c71992d126ad3cbe3258f2f0de23dc42fdc5fb1c893dc606d864a9e5f3c7c32580db03f6389c2fb8f0b1c66188402a93b49e3f192c78dc0e101b638da785c4ab1d63035406d8e208c97192c7034e179e16378a6fdc56f0aca12ea6f7c061241d043e0f7810e8c97052c0a6864b1c2e378c6fd92891bde07bc087809f100a384c452814d02964a246f781ef0bee170c98895989c2f385c06d8e2e9c2f07ec0a58149029a4a2406d8e270bee00ac70b88a5100a065c156812f026a38947118e7780921ada70bc14d02964a2471385f70b864a7c98886f91c8a38cc2548e369bd701541ff464b8c9607ecacd85f52692495c45285c327464b14ac893110df2188c6f58e171c663dac7b88ef7019e0beca228e629c2f385c71b8f85019e12e47334e17895212ac72280cf1ced37ae7978f1b09523c7a325d59b0bea378c6fb80311d62075c0f781e51bde37cc3258845265e37ac3e78e168c974d3c70c861f108e495c96888a50c961bc437c8e131c0618f4a588ded274a12a46ff4eb1ab3a187430f86231c2638646f982fb288a3ac2acec0310bea4f94328559b8bea07e4acd8651114a495c09c8de300624d7aacdc1f90c3a1884ace88a52b3604e42e195999bfe1be4acc559d8c4618840fc814b029a495c40288450272378c6ff8df31bd653240c48def008e0f5c011559b8272384aaccc4a91c05565e33a92dcab2b0f541eb8458859f052c0a4855d0ad60b3c08455938c1e5632ac8c61f0ca1563624583f6ab17138c0b95589902a215c20055838e7a1442a5cc6ed0c994d760cc9305ab16202a7cdc8d507c93c5e20a8f96835706ac9828f9b1c1e3c5c7144f9b8356036c7204f5382663caa78bce41007e565a750c1351f2d06ae9828e2d0355)))) (q (q (ReplayFast.packedGroup 6 0x4522720c46d1bf6383a444c051000e2224720846d1c8a495c6fd80e11c1d2226021800701ba08ac7228805111203540708e5709624522722ce4510aa035407093ad1cc612c47ad4e45829a0154029804f1dee51b47314e41829202e271bc7d5111138a620080dd00a205240708e2900aa188471b8f85091e0b4405c8025008608ac77294ab111138de31080dd00a205243788e371c1e4bcc05c8025008a010c1158ed90bee51ea71bc62100aa037499a93a29c53037402881491ed63d6c24782d11f1202e401280431e7608ac76d93a324fe2222712d2f31c1f123c24a8f3e9bf717d41f24ded887e564a673c43f088922ce93087a6888b122c93e40dd80a2075c06e8401059f010c16740dd81ba38740f68eea859f184411c81ac81bb075c06e806527ae020206ec2cf01ba075c0458149029600ec084855d0ad6113ca1440dd859e037422788b281bb0374716844527e2078430281d703d63b4c0d68239080111167568e8d02563c8a167c44501ba3c9c0eb82cf03c23c0a222c0dd03ae0b3c0fc81e51ddd0b3e03382ce85a3123c97940dd8ade159406e82d100c6019c03480651d52079475e8ded09890b460eb82cfa6ea020206ece2d01b907ce0a5814d1c89037606e928d02cb15bc2b280631bf5037671381d70116020c2288067059e03740f28e9b02563e4a06ece291dfd014606e8f8119ce10440288f4b05a23b8401b860302ca383c22884471f2e3e947b38621088a075c0ef81f31e0e3cac7128ec128b24e92712d563283d111667380dd1f02059470784471ece11447d280511e960b44770860308224e6c67380511e960b447708603006e06ae208935e82cb3e5c72981651ce601ac0d5416599ce01dc0b2805108b2389406784451c8138961688ee103ba07c478392a11e5511160288f4b05a23b84301803719ce1044a578e2483570b4467380dd1f020dac1ac8149047e020426e80b882cb01447a582d11dc2180c01b8ce7082203747c084451f2e3e940fa8ea11d3e04bc7608073295e06aa0b1c16302ca4e5a168c2d1000e010c0d542d199ce03747c082d11f4a11447078f971c6e528c78b4e3799ce0b447d280dd1f023e5c2288e251c1d0b46028855d0ad6143471b8e0f1f2e023479582d1026e3a7a168c14b02920b440844e37830e052c0a68e371ece0f5c0118f9700e6394e0978ec09c6f339c03b864700a20fe422c405181ba3e047db80dd1f02339c2268e0f1f2e0144712c1351d3d01460288ee1009603747c08ce7089a383c7cb814b029204e408482cb1e55014671b8e9f009203747c08ce7089a383c0138e371d3e112c7d281f50bee10fc7b386211f2e10440a48e251f76227c4528051100a3b049db81969c4b389471bc0dd1f02339c2268ea11c1d339e71b8e6b19ce39cc03780631e35339e7358e3719ce3b0403280731e35339e6738e6b1c6e394c0348f671f2e10840988fa5041e3caa729ce531c1d339e6738f709f6f3e247204f1b9ece383c2118f969cd739ac78d8e3699cf339c7a580dd1f023e240678e409cd739ac71b804d0aca15ac031806700d201947398f071ece3b047cb85390c5e14749d28bbb10b203149a64e6b83ae39ac7b8c08b1c1d39ae0fd8fa519ce3d2c71b800701ba3e04a5481d706d60d6412181ed28fa3b82673ce3719ce019c707806d1cd5339e71b8ce71e37383c7cb812f1d8201ac735c0d51ce5339e7838e6b1c6e0dac2b283610ad6018c03480651ce609947b38ec11f2e14e4129851d19cd3c5e09c8f2a9cd739ac7b88e0e9cd738dc0348f171ecd38de0d58e6b1f4a03747c08f891e9617d478d8f6709523edc71b80250072010c7078ee1086207d499583e508da3d4a995c0dd1f023e247a59257114a4e8a71bce6b1f4a03747c08f1b1ece12a47db861d07ae3e247a585f5029605240a680b31c76008c255822b1e0e061c7398ee100b2096c01b81df1c6d3e26022848d25e53c6e7358fa501ba3e047a9848d1e96105c06e8f811ea612347a5846d1cd63e9478d93731c1d3c6e2fa8621005a3c6c1f24f5386d60d640a4814d016a02e4021823e9e37015442392d1293539ae0d58f1b1c1e39ac7854f1b81ba3e040d594a91e963c6c7a98f0700a6078c7c48f67083218bc9728b5710b2205c0dd8249018a4c047394f899e0e078c06e8f8129523d2c1b58361095612a47398fb704de096c5fd8f71885e3e5a7a9cf1b01ba3e041b583610c6e07449398f1b0c6e074c0c480dd1f0206aca548f4b1ece10647a981ed03ee3b8479580430c160cbc0d74f5386d6052c1ac8149029a263c0118043047e2fa405c828d09c230d278dc1ab1e363a7c7b88f07040a3d4a7b8c1ab1e363a7c7b88ee103ae03747c080531f12211c4219331292a3eda7c4c0dd1f0252a47a58603296e3e5a7b8c20b1ea53c6e1b5814b06b205240208f1b047e066c0844f1b8292053405948499092527a785c039010d39ae1b58359029205341068081047e00e40594e3b829605340c48075004538de7b892ce81bb38dc06e8e41098e0dac1ac823f0ade05242ae814d017202cc02284969c6f037472084c70ade052c2ae814d008638dc71d84c70ade159425e806301c2383a729c12f1f2d38ee034806f1c1e035c7394e37a512125c97940dd9c6e03747074e3781a639cc04e8063035538962858e9e9c4316840b641e98be2) (ReplayFast.packedGroup 6 0x3147485369822e167c0b553558ace125a9a6c391020a02c40b053498d0a547a9a2c105266d4cee2bf9558a66f0fac2894f3f87263cfa995c8850afe48fcaac530f8bda1d6c0e583088eb71d6c3b285ec8d971b2c36885eca5cf139438552d98b521302963c221047d1b4e36686d30bd94af631192d8a5571e449554eef8b4a3bba1a3c417068d0b4631782d083d3188c0f4434f86fa0d3a959c60329054a8e310948a8c9710b4325528d882e4cda79fc7431e7d4a2e1d795089e0f16347834eff88c63bfa220ce3b08814a262f9959084c31804130527f8b1e55c2930c37f29bd079e0f394ba813f07bc04f524f80be51aa907c06b023d3eee029944a9f6f00dca334fa980b24ff214ec1850539087e0c1821e903b0f4440e446187a211827a7c3831e9d3cee2d08f3a9e4f0eac7934f1b8b4a3c6a77bc5a51ded3a7e1c38e9e9d3716b474d4e958b063a52707c0691c1d3e9603094c09f2f10bc9a24f9380ca4c1a7c4c60b29651bbe0f293e08d8b1bbc31382570ce21b12432c61110c938ee1eb8e3a9f0b012ca2e4f81871e54ca7bec5932a9d3de610694c69ee3113c9fd4f6b80ea4af27b3c04b261d3d8e1d8921711c2168479d816b0e9a042c29d4f5b8aea133c2db4f4f8afa55ea7a5d27d26ca08f27a3c10302c13cfe14f810526913cee1d887ba9e5f0e1c2bf87cd2436054ca7592229e5707049844f278b3a5352791c75b0eca1a7a78fc5a707761f1278dc46309be130278bc58309da1702173c5a1242e23840b582e70f7538de2be8e369e1716642da4f07820a3c0e3a185109dff4fac24c4ebd85423af277dc5970af216d277bc58309be1702779d2b302d53bbe2738ee5898215642e04ee18b3e044c0b54edf8a8a16e276ec5b51db74aa43dd4ed98772532a760c36506aa066c11f4ebd84ce09ac04994e89d530e44a6e82d49d430e4419d819b29ba53c274fc57f02a93a6e370875d0f813a5623184df09353a4608881669ce705543fa88df0f4d39be27385c09cd7169c3af87c080df01bc2604e678b4e1702731c6af255d397e36d85ec9cb31f7c0b64e4589c24efa71bc0a302a901be980806f097538b61de86d70f8538a63ae935490f3066c10c4865808608e40d84491890a12442b843478bea21e49884345868e0d144324e0f888e3c2a703d2572899130e9f485a908924fec2c484f5098511063048441292201d494e864f8b12118ca3c464b83ce50222b7c06525150b469d2933b290d0a5e0a5814d0c95098615c819682cb00dc9f140dd89ba1aea014c48b0d6100960128e1d1c5a0374028814b029205340b284110052020416892f30166383c2368495045615bc0c4802307ae098414b456f9c5a05340a48029010202cc115805125e612542368e0f02ca104406e856f26024ed41248e2907ca38da2b7c029010238b40288e0f02ca10449798495029a0524059822b08da0b4406e82978c9e0f9414b402982ca1044716805100d2019c031840100524bcc70784950ade504a0b2c165080115be0a68149016608ac979846d01ba0f9472241659c5a059404243e58c060f920b2ce2d00a20b440b245658c0600dc70342618ade159413084ba9caf018c25e4e459e763bcc9e38e5e9c6f3cec7118ef29c5315bc2b2855d0ad63b747698e2380c238a21f2c03707c9381e99782b928e921269b982108c9f3cfc06c8e5e852f452406c8e56805700dc30192ce804f1a9c05a402580a2381c013802b004a3cbc7278296805710041eb8e071c7600ac03793b48057009c208805126ca00ac2548f78805715bc2b284c100a2381c168402985a21002013ce07004e39142004027804e38dc70383d71c7600a49da8e24805301bc7124027804a2124013802900563c7c71194a32b0d00ae0288e07109200ac0168e590c9e3b6272cc0511c0e383e0a4814d047202ca424ce0700a2100416892a308020fe402880250c0a159433a86fb1cb21ac4359846d091e08e473186bb04c2038477d88491c1d09860a6826100da0332712c0e11c49398e07091489cb3381c20080510292053405a86af0165394e00b92e687cb0f9492792ce9c9f112cac94e418972099271bc0e11eb538a631793689c0f15ac2ae800701020114020850e804b0144200802508224d9470380250802014420893651e8e10bc7c9488989625662325c1870086008a012c0250802222407080d50c963df2444c0511ec6222476f80431c51222602a88891e8e00b406e80510292180c07080d51efa39bc24784b101723ea4115862729564b3a714c0e105a23df2444c051008a193e24a92f2804b03840128e290802009444483d701ba38dc71d80450082010c7a786f10c9d38de200802501c2222471b80510296053472992891c9e45247c28efb0bee3902729d3b501aa397a727c60f295938de0288e0f000e4bca444c0e1004a10040288889000e01bc1688e24911303840128e291c6e17d4070888900493916168805091134ed406a8e5911123906029920e9c6f038401283d7080238ec02080d51c6e3a542558e4e9c6f38a406e80d51112187437893e69c5312e42548e2581aa399a444c56f0aca15742b594932501193e76c8e910bee3d3c30e864f114a201496381272b0900962008e291112009401680e11c4a0142444c0dd00a205240a6888901c202d416880b31c8208ac11c88511c6e)) (q (ReplayFast.packedGroup 6 0xfac28642e991c251143c883a9028e485c4708e2105d202fc419821b04d558f61da838907951d1e13487470392008a174c3ab0b423cec174816aa8fb0e24a3e963b876a0f2aa3ac79728e958e6020804305b158deb1b8bef051a312ab1bc285052632b2b1ac63d03a5381e70388a4820316441c98100ac674ddc9ba8160a8fb51f419c8178ac631f34aac562f89fa15c209fc7fb0fd204faa76c187031a0b52260c4c1097e11a4a764a8f951e2a4c01154b5ac5252d4169562d91a61e9aae7d60d2b9d58ae5c38d072b7e333aa66c5a10762485c47094ccaa370eeca8d562985a6185416b56238e9a1502a3ec1a52c4651f2b0ed62528d551f6a3e961d19b9589e13a8b86ac4b1ffc1a8562382e64c0e3a1839307960d7498156218ff61fa409d561f84260864033926cac3b09f413a8c88ac3723a43ff8ee0ac3301ac08e561780c6020ab0ac7610615584e1d383af1aed573e6ed95cf17b158461db83caac1f19a438655ff8fea57fab06c3ad075e2f6ab05c3b72ac558262b4855b0a1d57f63f583af242e51aaa75c0a929d6008aafbc7ed07893bce2cf8ef2a7d74fac61482931b31229e45788a6abdf018c0338264a897512cafe55df8d4a535ea6b83caab371d34085959aab3b028c0a8552b84f20a4c68141a5abde06941da8178a93f0e1c71b546f8cce4b9aa22c6bd2a491dc63b887fa834b57bc0d283b702f14cf61c39226834b50d40d2933d067657f299ec1a5286a57bc1af835d072257f40cd9233267a0b4a0d2d5ef078e57bc1af835d072251bcaf783b3034a54ac0e6944500e20ecca4f95df2b3a2d7408890aeabbf09e45c395f717fd0696af7835f06ba0e44a3795ef07660694a4fcccf04f2306a74dc4e10e111cce27d87590e66527a33dd50d0cf617b20d2d5ef07663a6caef95ef06ba06d45c3831f00f2044488b81a5203d3a6eace8b5d189e385c0888e9b11ae42d417290bc9d373a6c883546f833651baaf7d5ef02f156661d885a12b325492b03c079063e4052af7c3392bdd57461d895d0ac0b0a7c183560389a611faadac09d2b6939ce1c3857f1ce558060958ff2abff237c3d44027804e08f2afeccdd04f230a2afdcdf903f23832afcc5550ab21312afbc079063e04447fa55f58e860b52af9c28104f2312aaf8c66d010957be1c883caabdb100caf5c5a9097557a61b2823cab7356e480755e780120332af0d5e1199d3a6e2d083b1222e05ac17287ff11d23cea72fc5ad1d36397c3e355e5999e33ec6838b872bc7167c1d88f27022e5662af0cd73174e35dcae4c3ad2b91577e18f9156834b0e4403281a5010557768ab900f03e244f2adac7db1d3d06960d295b4abb706d418f900aabb3465489695d7825a4122aeac29f0ec20c22ae9c0650245561e1c39586812f01ac04b55d18442099492180bf0d7a485690a8e20ab9f57246eb47c3a9fa54c43e155cd80ce074aa37c2d328de48caae5c2190426019c97e55c98d7e51ac90ad2152a49571e41387e6a69b16449a6541fa63a507aae2c0ad0479570e08882f0a9bf0cb41c8819b053e537a9fec58d27f9570620194eeab7f16849604f0789ea3c1aaded3930a7156eea98925b039a01c429e55b9a012077c826530f853e069c9158797261d56de1cf831d078956d601d82d2ab670c9c18e8c1aab634b8439555a1ab4235d2ad7c37b0f494c3e14f922b07721e6498747c98dc61f220d1c74103460b62ad6c2290cf556ae91787d0ab534e64a41864104cd558e36a9562ab4f16b49b552af8d464abaad2c3791c6d568662681b51a0956765ff80c516b93af61ae83651d79566e79d9599a42a05aaa66cf3b299a05aaac9c6690e0952560c69494ab1b312c9a48c3ca4eb549493a8e20ab170d741695587a4361f341c8857f1e5e3a7c3d3958586ca0274ab355838f3208941b841a78722069c3a082d4aaf716a49b5546b8b4251aaab9c063010d52de3b094b6a98353046815571a69233caa48c0b12921559e33e8242aac716b43e3554f833619f43918ea8aa671c8c33e87a2aa3f19a40cd8212aa1315fc3d354f1875a05b29d4d21b0f4d48a606593a88543052c1509228a9d315fc1c394e902a504060809566a9d7084c0338218a7af03141d693d6a9d348fc91154df820a0b4aa6ec3eb2ae953562c6922ea99701c40e840fb81f6040401154c78b125022981c393260553060628bd6a9770a5413e8d02a96f16b43e254b386ca0d5c1b5943aa95f0d941ab82d4a95735ac0898ba6a93f0a8c3904abf85aa0b5c02381ac95772aec55f85ec993b1a1c64e549b872204142c6816104720b629dcc75f277119ee234867aa92b0a840115493872248a491c82a30bd94d562c483eb26aa1432a48c59102c11dc63f481408ed71dc43b5548f851e0a245f7548b8b12125aa41c26728f609aaa1dd23928760dc2a3ec27d0512318aa3dc06d03a551de0ac8240a4cb0ef4932547585460dc2a36c3d507ae114aa35c0c502d9519e2c68160a8bb08942f6545b87b2562a466c0711199516670592c0a89b0064091544b851e09f45ff471b8e3617b2a22c067039950261f58496a7fb04140b053fb8dc617b29f5c28f052a312a3b5c76b0bd94f9607b8723266d20661cf8818a7c71f741e253e1a44603dc3918512a7af167c0b653b78f9a38da9dac4dd25854e6e1cb80b104854e5e05894769d23) (q (ReplayFast.packedGroup 6 0x93c15e8178ac2700f496642bd857a05caae1c7fb10560b02a8ac3a9076235da973c21d06fa1f2a758c0f728cd32c6353939a857b0e34b5d81a52d7a0cf433482bd0b263df4a8986a51962058475892fc996319a443292fc857b0e34b5d96bd2c26069415e8d411bb6341c5ed8d770f1e0e0438bce91028e592a160c29b0632570a15ec669067a1e2c658833d0cd25b241c696b506c60d7cb5d96bd2c26069439196f50e2e19f435382bd2c561fe43fd87ff1042486c3f488e90e620b02161c3810f510b060d2838d2d765af419e86690e4619f435382bd0b425b242c692fd031e21940b080f70f121d343df82c1143a344ca8681110ec6190469a821700ee04f42a386bd25ce34a2160d51505860b041c096c2aa2b0d0c14d8d752a2a358a15ecb9717b22e9c5e3838106320a6c2bd87a911b2208c15e818f25fb572c3c447178292090c382870d02ba128cb7b84ad0e2d32c61c696bb2d7a584c0d292fd196235046ed8d0717b635dc1c2821d0f1e3a440a3954d8536589297ec33d071a5aecb5e96130cd20694b1385a12c561ffc474954d0f061d343df86bd0e0a5a84ae581b1000e00f497e8216ad431744308961eaa9b0e34b5d96bd067a19a4b0996272c561ffc47485a1034a5bd4aa696a10d72176cb0f858d10ca3ac40b056a18cd20cf427096a10e1558aeb09946b2c5555362c6838d2d765af419e86692dea1c3438296c92d6a0d8c0a481a52dee1774b0f8eb12a9a010c0b056f78d9612b491756f58ba21854b0f5627ac4e2dcab31c3351e5559762d4965d25b1579618c82beabc302b40b0424f849e573eaab8172849f093c0bc559b840e1e22ab8c3b903820ec42d08f2b2b360c22127c173071a573c1c696bd071a5aecb31824f067a0e041c6814907960d8c14095e52c561fe4a60d21b0c9e55c2127d663071a5aecaf0829b0702584c3c78dd91a0653045eb8e21028e1fe43ff87cb11d2093ca9255cfab9e5af46825663834a2e5cb318cc0ac970a6c08883191b871fe43fd87cb1056092c1764caf8ece1e1264ecc9d1b8632bc3448dd6993b592c3428c9cac97592c6564e638732398ab79c82b05d91cbe1cc872f0f5d5bc61cc8370a9770cd41844d99a976366466e56ef833e084ab3ec73f2cf95bb611e86750c221ac2b75c01b002a0332b74c75f26590bc618c82f0adcf0e2cb6f56e58cfa09022a7c37f028a207c41288330fb6153c93047f385361fcab36c37f01f259b493056e3ad4a15c291fc387247d5b860208108adbf0edcb5a471f8e3e13f4155523d876a0e2c91e56cd85365b32b6ed31d0d6d353e1d88d4eadb70a9c18456d983820ee4ae853cd8aaa4f32b6bc1c10772490ab6ac447010913fe27f872091cf0eacb218753022a239a123c789048e1e2ab69d6d301be03847eb55f1abe20842b69d08f01b640fab68c019001602d293ad21711c249d295bc38b0d4a4adab67c6bd0f6d5b3618c82baac871674b2156cb8806116ab54c70d09621c12913d227244603dcb5455f787024d22475c38711d54f8e19195f724c1229e453868e91d72394475966b27c55b260c3818904253666a5d82811b315b1e19983caad8b00e405a56c3863235d2b60c1152d395afe90b88e11c42549405f96bea4ff0f541ec965724fd5a8e10996a3042d5afe35e826ead7b0ed4b5a56bb87665ae619883caad6f18d42f647ab8e7a1eaab5ac33d0795584eb098ccf0756341ab59c38f2d631cf42c587aead5f1b9c13356ad8cda085aa9dc3b903820cc4b5687ff11d23ceca92874d0d7a54eab56c33107621684710816b017e042cb55d6a71db15aa6391921cad4f0d9479554b7877652dab35c3872cd55a9627c84f705555a8e01e954cad431af4b4087bead3f01ec09e569d87561d4c4738f26ad371c8c3c156998ad21432b4bc23d2d0b1844b42569583920992b49c2ff04c95a4611092372d1f08fcb46c0432d17182c0d75689854e5a1e39892f0a4cb1b9c9325685807a06bab41d21711c253341b29274a47b088491e88e50ff249d2b40c74d0f1159fe9318567258559f61f98618acf71cfc39893faacf31b6474d56778afe4982b3ad22722860ae491156738e7e1e2ab38c39f078948f61c3857f0f9a486c91e5275876249d2b37c03b021148fea4f923f26914da61d49368a47b3a7c91e87a6a8af515c80f546180965182b36c7ef10460aeab35c7cd2436489c15a9222acd3045c2cf82f129fe05aab33c8dd0fb64982b32c00b0026020ab31c1a51a82572469e56618e7e17b2affc57f070e57fc74f55f380865212a95d5f32a562ffab2fc3db07aa1432396c04300820b4a394d5bf1bb1171639685c50e514fee36e93faacbb131420184f0acb719dc26256598022001c05b5657803a003c05956558b420ec40b555b3872a1d243d642e787620b9a710c3b11c41353e1e292192b7d30a6ad98d4f063e30a2b26c5a9245d4dae36c936aac971a346e055bd880651f2224c449230151f62d495bc834b51f4b26833b034a523c644d64b1911594e08a8111179d594635e80bf04d154a6a948268ac9f1fa43fd564d867251f2931c3eb24c551f6a3e8178ac970a146144227844e5482b24c18b0312099a3a3d2290e8d591e2349478a96b0414a5a5645a9fe0bb2a70d52507621684a70562985a658a40d656438ea61efab20c6df0dca17b2b1fc4f50b12) (ReplayFast.packedGroup 6 0x1ec82441518ef218143d686650c12197c30586630efa314461b81511882132cb83808b00f6401c8219017208a4b8481257078f5a151c62391e98b025362265c7ad186e31342a487ad188230dc62884f1099645248f291e9235a460c970c689056600ac2e2d2e10b89054633286630ef218143d68c370cbe31443048ef7189a1354bbe85890a26143407b856709ea1274623809d0b2e056457b970702a2494c2d9577d8a86311cbbdc58929b15de68a3841522891eb61c787acaeef04441d49560aeeb161c0b057738b024872bb8c57f0b624944911539daaf21ac43cc939ca68f4cf49a3816aaedf49849a38ee0ad830a6cb604ebd8b320dec1d285b71116223444b88e124361f74a8587a5078a1d3439183130f0d0a8e15196411d7921061c792ae8f67530442046978d2e5262354c6a90e8a1eca97cc791043a4be494555d5875e3b72acec32f2ba955de2be959caa3f0ceca8f53458e864d1239dc3990e750986019826089ff0dfcabb42278192089a154c2a909fd56b636f95acaabf0dac012867d06b2090a407c061101d058e0a38162a92b1684aaf544f8216513a459c57711650b6e1c980fb292a0b6abb6c7670a6d5dae1d7893aa9f71664a7d85b4ade75bcc44557138b525c4a616cc2d1826578c5aa5769a52222e4b025161ae765c54866d02508524102859d161216609548665767870a1e92bb2c5770af224929d4c37b2751206e062881aaec70e8c770576180e24c1aa78c0c529e13f4e06a80d101b23f4abafc5a90a715d769ac82d29f9b038406f8fccaeb701cc20757598022001c0595269a4d216dababc6430bd95d562a48c98a0b70ec49554fe1aeaa3f8406d905aad7349bc29b50c9ad7243240708fe08cf717b4112867aa1935ae4864573dae764094b9e9040aeab034406a8fd4aea7159c2ac8510adcb5b944744edb9db616daa7dd4fb11155d461ae835305a94dbe9b784c4ae9f1d0c28a573f830e5cfaba6c5930f655d2e1d292aaac7358e497a57498ac615b425d57478aee15d462053fd87264ff2ba2c07b02815d0e21891acabf757ec0fb81fb1e5125fe4c5827d12fd5d0611f804301695ceeb9d91b508324742891d0372246049c877573f831608fab9ec417205d5cee212843123495ce64408754ae6f19f4012573581b641eab99c12d22455cc6303860b05a95cbe06f8fd48343068402482d8ae5b3f4406f9014ae5725e41448988ab571554ad54edd8b323b7289cc393292a0b5c16a818701f5403689c900d03b2401a89cc1ed03c644e2b94c591092d07560ea8536ae4f09f414489a8ae2f061cb8b572581462b72b91c54916d95c861fb800d0bd95c7e144827d134d5c769b48a54ae0f15dc2bc8af685970b2cb834b3d8aee15e42ba8b3cae37182428640098012001c0665719ae320a3c13c8cd6ae332fec13e8c22ae2f06241085715a38e478c2129036ae274dbc25d571186260f12b87c37b078949a6934816aaac3166cab0816a95cb02940508ae4ae1b14ac468570b80d601b4b0257098aee15d45e5566189ea51e4250853897c72f8cb305707a4fa0b3428956f3a42e4b02b72c8830b6d5ae606a80d9206d5986b30827904ea2f9ab30cc5b050a2fe28b0c25704a64582b22c6a709c24e5aad5c55909755536aa6827d051e2d3aaa6cb7f04f22d5240dc3ad103554ae4ab89372a2225c2a84c4d709a23392a7fc4e50109530644185b897c70a2413e828f17c551362a4807b09ae10ea291c5970a453a4603d8ffc9b330044a264259875a051c12c4d058e6259823d5c58b0f5520a61d881111051340e1c387cd24363a7ca84809d2dc92f5e2be926090535914adf4259a42e209c419816704b20bb2177c4f51ec5093e12782ef024a54aa177d6b902e605241278795024a16b46cc92b5071a0edc1e586db0dc248e43e28313066e1d34ad582ef050233045c38d05199e0ea41c0829b1e8e0b0467d94c110510bbe6818bd71ae634f4aa6824b074e3a4414d94ff05dd55366818bd71bae35cc69e83a7028e1e3c1c0954d1d215ae612783bb02e65bccb29c38d2d7152aeb2994aaab57164cad555c38752570ab82c3f70a2558deb7596370bd9579e03195e701095c0e30881b0ae0319743c456ff871a5b7a7b3cf670362184424b41a38676068aae2c19d2b895bce0928d98ad3b163428740f1860203c2830cfd3211604d483056698032004c066471ba45e1c6c2b856379ca60074066558d897212c42295491831a007c00a811f06211cee355873b0f5903c6078871d05554fae14d8f47875259a26ecc58b0a19228608b969c8e530e5ca48424f8e5237641278293189d1ca612781a50e5234f41498c0e8e53093c39493ea903f16341cb80ad1e8d1ca6b1b838b2d621ca4b1b824f02e65bfc1c583b507960c4cb638293044231345ae8c1b070249d414d881f11a62284ac64729849e312c192963707165bfc1da96c71ae60a6c1d58bd70e52574408887fb03665bcab7fc24f2a555bf61cc96b0ac870eacb21546b875e51aab1bc24f2c6d5a0e1dc9682adf70eac2d081112c4358840b556f98ece047ab7bc38f2d8f0eccb6356f58b523d8a450c3970162524411e80f7031e0aea0c0c181114206e2b61c37b0f4d596602292feac971d6427d8536ac571c8c3c056278eb21d8ca8656258b1a51e296bd65926e50af631f92d6849f))))) (q (q (q (ReplayFast.packedGroup 6 0xa4461843178ef21df4331860b0c0a18243328151020e0a0c077874d062e0a446054321852230e218bc31704fe0a2c1488bfb17d20e5cb484317874a1674a85829111d62bca077c74d01de1d9c3b08d811b122ebc1d8961b1e7503be6118d1b1a920c5c8d0919d22861a1434382b91afe320c873978f0b12143424e80ef01625b82141c5ef05060c846a48c23055a0c7c143432198461d9c14f8d81034e0b5464184cb0d0e47fc8ed914f0a3a49bc8984287a2ee46748a186850d0e00dc7cd428385160a447548be8820f0544332865f0cc60a0c0838c35064e3612083c28306421de43be86630c16197c304866502a20a1c8dd8c4b064e041a625cc2b189631143b3831d1839312e2a1904318951fb6bbd9048850f1994304865f0ef20a1c20a842f0fda1de43be86630c16197c304866502a20c8414181070636375c3bc877d0cc6182c332832105b21d9c14f82d5099618243059785206a30be033938e850f1de43be86630c16197c30286090cca05443d5828706420a0c08385ef063a375c14f81a7064e2fc48ff868d185d375e1938c1c820f5d44615810700fe0c7c6a887671b26151c824808900ca019cb0242839bae198c32f8151050636126ebc3210ef21df430582d90cc61824332919522ee530c01d8dd685071de43be86630cbe18243329195050630d43f6d0430a92312a141c6090642041c3bc877d0c160b6408286050cc6197c33287ab050e4654319917706f60b6407b8dd716660a0cb3887ed26790a0e1418d5b0ece36a26ebc415085e4604990901e85070a0c6eb87610a8e356a6ebc5471b690a0e28c85d50f6a1ddc14f81a705aa132c8c08283082a3252190c65f0cca05441908d2118220c9c3bc86092f1e197c33183211a561df43028665232a45dc2138415085e46748c591811bae407c7078d310f5b162424e43218cc6197c3328151064230d41478d8486431de43be865f0c0a18243328151230e0c843d6877d0c1618243318665203a45cc83f9194a2e7197c0a88317056635443b39190a03b45dc15991448f5b0c94bc791950f5a45cc6c68415085e1624a45917d203a383c24e43218ef21df433186090cca461c19091950a2645dc20a842f2302407c034938ea30f18243be86630c16197c33281511856461ca1b8c1d062a466aa1bc6650efa198c30586090ece4644159919ba32a45dc83fc415085e41fa8c8c6090c1645348a29779085e4fa480451878cca197c0a88c2b06461de43be91a0a0ff407c8a19181057201a49c790e69baf11e480f918b2302383c84047ada33646448b98427082a10bc23c918722fa4074707907e89970d4c1aa88b91ed60c1a143c1510cca182432f86630efa1de46cd8db318a201fc19382870116405a143c5490a8e375c8f48dd082a3199430486050cbe182c331877d0ef21eb40a884cb050e36cc03e808b286e405cbc885490a8e375cbc98dd0a86f0c9418f8d43286e35e2bc9c52b1fef160428642878ef21df4331860b0c0a19940a884cb050e01f47fb808b20914aa68ad841522b13fde33187790efa182c302866502a2132c045828700fa402480f92a90b4a198c3bc877d0c161814304866502a2132c045828703b63fdc3b395dd24de4e04a774ff783b601f4aee926f1ed65e4c0988ff6af2710540988ff8af23404420a9012a553197c12787790efa198c30586050cca0544265828700fa022c2a49048850f1eb4a6b8287192d36862cd85b725523cea265c4cb02a2182432f860b0cc61df43bc97891b41235646a902a9b4336842645607ac0e40240ed901eac0f57748158f6b082a40d26d0cda12986144c07b8da90a8a093c0b78b33177e167c089934707620ea46da87611ab536863b384f50a1a16042c4824f09e23684b03854923d9581eb038d5aa86f0a7ca1b578f8ace1564286578d8212144abc5c5810a1a157c2e04da189ae13446d057898cca5e1e331808aa2d30e24ba883ca833300dc982819903b60acc8b45785aef2456c0ed91809db7166476d57818b121432812c03705664d7246ad14503e245da265c4cb02a21994304860b0cc617bc3be902501165e04343868500f240ac804901f006e0f8c19288d4a2cf45248d99167006e4d728b3d14923f20acc8c5502582a21994302860b0cc61df4812514fa33a453c0ed9166a04b40948a781f123395e0e7b587672701132e0a886650c16198c3be808b099346548a681f12091054633286090c0a197c30586630efa1de40a884c91dee132abc0c08b2987530cbbec139085e45daa61d02b203e1054904c131206a22e480044cb8ef21df4331860b0cbe1814304866502a213242f784cb29864824343824f2efa535e1c594d6aeff0d7c1e5577d97d2150c2c494d917d95dee20c9707825a475445c912c89971de43be86630c16197c30286090cca054426485ef186a312c26594c3a37611b4617d14d240a465401b93052939132e2a1977b1889132626594c3186a312c2a494c3186a30bc62584c92e0d530e617868523fe1a14904d209233a453c8e094c3082a476c45c8131226130be6178c3d0a9230fc6178c3d09aa5c1e27891ec8997132c61a8c2f0d0a47048ce914f29864822265c08b099601ec824854723d230ea265c4cb2376410c970c6852381132e265842f204a1a14821c5470b02143427a8c44a04b022c82744cb8116) (ReplayFast.packedGroup 6 0x107c8f6431b884610d48e74199a09240fc20d9034820f041c82481371fe5041e09c813321ed013e1418779009e145c18b4057820e473c8d5842723a9013e0cc80c70c66104433786ff0e021bac017821f00ae112425583e52f0622e40278461085e0c6a230d1c1238a45643388320889346ac21791d487cb434421790c280af031c319866f0dfe1bac0179035209e414445c84ab0ce240047f1805706425e0c807432184ae078431481bb117e50ba18bc31720564124213903e862f0c5c21a842f23650c5e8dd842b23d90a0e3198779018e00bc0cc828308220c5cb839048863704b489643178822031c3198779005e06641418139241200ba143c13120010a0e208866f0dd6087c1ea83f708da0a0c20d842320a640fca548e4f0dfe3f5c8279051046a17e4338868f116222d446287d5298a40240c3968b035a0ab41c8872b04861c3ca2e4283a092107c27091ec843f087c82484192375087e20a84232055041e08391bb082647b2083c3f90836041a0dfd77922990666208808a82a308ac11b8f792299023e2c49395243a157c2b484f70e3652641b2835f060e1f1c3bb402f8efa465479c8f37005e023c2088199037e054480f84c32302106c8c594a9210255cc06890bc82a310440a841bfa32a012401f90e7026a407a0ccc08f005e1df48ca84110332407c0a8c423230222e40a8419983ae3cdc79c84c3041a081c8c0914322ae106c030862f2316389ca54919d2102065440188431f524cc485e84b1233d023e3be8f39005e3cdc047901f098646048ca844f007e4fc48ab80610c5e066488b93a510b2205c045808503ae018c0dd825321790666017877d011e407c01f947082bf1d9c08e408f805e1df406d9081295203848c5402f8efa1de48d0919522ee00bc047901f1f2e211c96880d501c242f48c584ab230204bc88b815f00da0c14935817f826a439a0a8c12f222d023e3be81512316023c06f908082c718bc971415fa5ca455a047c77d005e1de48d091770bfe031c01c815f233a058c8a18037265e211c4268851108623143ea817f03ae19b433482071f6e455c1158199233e5124998918100ba22e404741999086491ca07879b23021c9c25c85c91f5242f20bfd1a102c6450c01b932f10a21f542ff8199037e05fc0cb41bfa342058c8a18037265e21443ea8847108618cc0c8948d22ae06fc8cf94492662460402e93e90a6a023a0dfc6fb15de503c22441999f6e05fe0ec948d22ad058e10682ce82bf1df40a8918b005e1de48d091770bfe1bdc23983e31096213445788c502be1a3c2e5872b055a058c8a1820d2d15058e3bc877d232a46848bb85ff005e05448c5847307c6212c45786f702be1a3c2e3884725a218cc7db81d703b2455c93795cd222e1d9c927832082bf08ac1198f7922850546017877d0ef246848bb85ff018e18cc22881510cde1c0437f919d233e058c0af908082c711e401888071139057e01c8e0f2ae6460485e935b117a1b120a8c02f0ef21df48bb81d7041a19a48a18fb7045608cc118919d2102123c2e98f7d017100be3be8779234245dc2ff91951e6e3ce4208842f084e105480f918b230212ac45c93e9217a445c254852b0a62015c250919f0ae205440eb820d040e450c8ab80372662204492b880507d200bc015826108da420411590e702be02e20a8c4ab217a383c0689080820f46cc20a91ce81d345dc098911c811f44d488b808f2201039e39585c9290d031e33297870009023e01b949c800b182400291bb000a41243be866301de0014bbd9194800b001407781070c12181430585ef0efa1de4047977d018e414c804901f006e0acc2e2949c818f1df430480ef2efa40aa047c08f209e10bc8e0408faefa1a1c3429009205600ac01b9304800b03bc33286090c16198c3be8633000a023c46a84c9085e1054b0390090ece076caee903500ea074a047c7790c0a18240a8808f23760014083860b0bde453490291ff006e0acc342868726b9023e00286090c16023c0f59144811f0544083808f0d0e1a1400280ef0cca182430586630bde1df43bc8633084e10548b380c70ece5734bc28199227a22e470784ab095241d4858910100ba454401882e304b618a41f49235037d031e20a85ef27d2464481291e0811f03bc33286090c0a182c3be86332382453c20a806703a6476c3b393e8800b054407786090efa46548bb842f203e03bc3bc877d0c0a46543049177082a109c1e6878f020e199430586630bde462c8c09143233a468425588b927d2383c0bf80370d0a19fc343879f0f3a42f488b84a90ece42041f48057011e467c9c08847000a455c3f0846101d2039c12d80c7043e058a0a8c0ef0efa5e240a8807d203d0546bc48283050e03bc0a8860b0efa132418f85471b2a1d9c6a942878c0a1eaa077c1510c0a198c07782870f56361a143c0ef0cca181433182830f5630da141c291020d03be08381510cca1824302860b0cc617bc3be8779050603bc18b83e518160a1c18d8d1087cb0c5c3bc877d0cc6182c30286090cca0544083828301de132c60a831522ee46748a186850d0e0f92265c1070ef21df4331860b0c0a1824332815105060a440774321a7d2460218bc1070ef21df4331860b0c0a18243328151050603bc3b083210ef21df4331860b0c0a1824332810702a20a0c0778767062e)) (q (ReplayFast.packedGroup 6 0x3c62295c52f0a563c747788f190bea4a8c79084b1278e3972297c6210c463be2295c7990f2a14ac31c86e90dd64f7c7ac452b8a5614bc7aa81e71f3d14be17283e90bea4f6c79e452b9df2110477a45178f321e5c0c383d50c2e17b430d86390a2e3bc44718f090b86389c37c8efc8a2f145c26788e30b861be4295936d1ed2389c7ae452ba416389c7c644cf9e6a56442f885c30df2133a28bcf6100c23c9447184cb1f3e1be493845098a124a7c7b645098c424a7c7988f0d11c63ee42848f511c4e500c7c3450983ce3e72267cf2d1c4e3c82265cf991c4e3dea264cf010dde39b2261c62f03b23ea4910802a894f0e3c3d744918412022a245c067007a07fc04344898c265dca232c86f0fea3d3a230c3392c7511262678685116511062fa841726210fa6311865087cb3dac2509478872b0d94b4943298d7e4aaa18dc4db018a0a0a18bc6a70e110b461c2868711650a0e2cd85771cb1087e2cd88b281df03bc319866e817b0e542c280bc837f0edc3e241a182224b0418c813e82a3118c94340e7859a57ca047c1db05a1013e0178411009e023c0738151040e459495488b90262441a0a8c08f082200bc3be94c30fda46ea074c21f089240d2073c7790efa00bc027808f01ce03a40a884110342087c81591ab117204b488e41a1826204dc88e90eb033300ec96641518ef200bc0278669011e1df407380e903ae1044319842f082a054445c80571eee40d47ba91e1041a17fc0df80370566527440188091016210c45b88c5109e1cac1f485cb0b921c3c2368fa9218e13c425884af094a477c12a86c703721ed416f87770a5e16fc2b841518ef200bc027808f0efa039c07484110332054410694c283331de4017804f011e1df407380e9026244d20a8c779005e013c047877d01ce03a420a8151026244820a8c779005e013c047877d01ce03a42ff81d702a200dc159949d0262200c404912910862314255872b215e17247d441518ef200bc027808f0efa039c26480e9882246ec90291ed0fda075c106914d006e5274401884301d222e48ea862f00c23ea499883e481d352744018843225a224c171805d23aa06dc255825308c1039e0eb8411098e0c5c02b820d040e22e407380e9237648148a6912d006e0b8c02e949d1006210c99881b72406094c25c90d081d3109c07440e7a2b2109c8b2408f809e1044017808f0636039c0a89165040e066482488b9025a0a0a0a8c1510822106c0d088b902620a0a0d0c199040e456a0a8d1ed22be081c09c903e81cf023c208802f0342066401f80e723da04c4966912881cf023c0d0844103323dc42088589009e083418d81d7005e1de4244920523aa4534159860102a2200c421934311260b7c89680e70a22487427c95d281cf039c2b7415183265314119909526ca47fa073c779240a08348a68601005e0acc33481d7018e18cc3ac81510a66168c896889305c6039c4088329100a0f04a62817502b242520a8c5031ee20f549868491090e11948ff9095048217b437b81511389122604781a103323dc406384110b12013c106831b03ae00bc3bc841b23c2451c1598601094e200c4048843118a1cac2e494872242122c29984892439122e20d91e1091604dc876448b8822451c1598601094e122c0cc44a783265314119908926ca476a245c8031012210c462872b0b92521c7c9912089131044281927b08833e3c7ba841b1f41068618d808f009e1de422081a109123e3c7d08eeb086a083470e4489811e0c6c20888b9050600bc26195d7011e0c6c20888b9050604c40174441a40a47e47e384350986414a0d0c02f011e0c6c20888b9050606841ac84c30262575a073c831105e230c42180e6850744a48968ecf086a130c80041a18c661de43be80c70822013c18d81b3031e00bc14181a105c611020d0c3d503420b64ba882d52ed20fdc28183670e3a16242f684650ae214c472f87768883063c027877d08824fa41084441805e0acc18d808f07aa013c3348411018e1de431987590ece14ac29885ed1a2a1104261848907ee4e54232930c888315747c785c109aa344a141c18f1172063400a800d081e0fdc3b3864f06b23f1c76782d505660a0a18dc08f07aa104401780c70efa1de4319835b0f2e1e647d18fc91f2217b421a841b030e0624a768e1f1eee3bb478a93e911720acc3b38ed105070b8c503408f87aa1044063863329520a0c255831b011e0d8c1ad879706da1e6474084a90bda5c847e281870312122c1228eed1e2a09bc7df823704b6269a047c283082222e4017808f1d9e04c47d0408f88220a0c2538441011d129e14184c3005e1226024810686370a0c20888b9295200bc84a813120e1023e25388b9018e1df43bc863307ee393c2448481261a487494980150952023a141d4a9009e075c208802f018e1de4141831b007e083471384cb2132422483a909720ee0acc30082330326200c4218893259a41c2265c31b007e104401792cd010a018c0688460899304c48804461a1a204c485743e5a1a212c4901431b818e00bc02786690822041c02483f70a061424240807b2092387c70e85490ae216f412742838822081c083804907ee140c28484810636412470f8e1d026215c41419000863704e40968fa31f4244b42b882838a6622ea027c02f0506013c024803f020d06660cc831b23aa) (q (ReplayFast.packedGroup 6 0xd40f383d70c7e0af42848611064212a425582511cba3bc47928f1900b24af2190c3fd1e8a10a47bd425184a23c0475d8f9d1f32188c42986f104aa4b6a128c42d08663acc77a8f4d1ea23d0402e86f50ce212ac1908e6083cf0da41b18307082200f41b687970ac61e542b4852f0a72079c3bb861707ee18e4133840904a23be475a8f6d1ec20b8c3788255086633446668f5d09da150c6674251884210747808f9d0996094437885f11151102679284211e390946030889326623b1a01ac1b700b6000c10481ff041a075c01a852f03ce094478e8eb502523a4c285878687fb10b42198f4087cf12a47a041b7807a06dc0014251884210747808f251f3e132c03092e90be21bd445441e783ce105c2108f4483cf3d842168f3c836f104496641818de23f1202dc00300b61044b09405b841a07fc78282091e523afc171836306da075c01e8003082200d47b28369060e224c9de82651ce2094c5be881510ae18bc03093f6806b01a4001841128d1000e1068003006a016c7b240358006083401a81ff281e3c1202dc003041a075c01a884304123ca40ff8f0500b63afc3cb8795030239c412980591f5206dc974861b05be10247d74181841a07fc104800308820f5c0eb803510863ca478287990ada0dbc2b1855b030e12e47d5862904aa06e40c082e5057a3eba0c0c55b0ad2060202dc05d11260b8c9988f65036e145c7d54003806a4b44421820903fe075c1b1836903ce229492b8003060e016c31186ef04a20174a4393311cba3cc479293a509723c72128c7970ac61e542b48eaf1caa094476583e71d6a14e40308777266218e476343e78f3215b41b785630ab6061c1eb863f057a142430886151d663b0c76484cf09563ada128cebb05ca4db40dc8eb504aa12e4763405b800607fc75582091de204c4780400383fe000c30d82510a5d000e0eb803510861e5c3ca800300b61bbc0dd93af04920b7c1f383fd0c7e102629a877687fb4b440eb884326624ebc16f81bb04921bbc2b687970ac6156c3ca856907fa1ddc31c88d725010ff628c83ff11ae39921f3c2df04120f9c46b8e5c87cf075c01a884325d2235c73e405b800607fc01a92d100b60ff477c405b83fe08240eb81e7114a495c01e836306d2016c18482510c763c3437883e71d164f9c77a844325990f9e032856f08120212128c3d70f321e5c2ad8569030e14240c085ec80b70f5c3cc856d06de158c2ad81870c7e22e415e8509088e184430a8ef51dfa3c242678f0e8007075c0ff8209006a079c452925710861e642b6879706de158c2ad8795030e0004001805b07ae18fc29a82bd0a121ddc30a82df04a23bd49978f0e84a31bbc0dc8249119e39849978e7a80b7000c00081d703fe082401a81e7114a495c421805b00c214ac12883e704aa3db431c85091e7a12c46fd82e108da4b249ec8f691c6a08e499243e783ae06e416f88d684a30db41b182670c7214241f38f3c80b707fc001820d006a4b441b6836304a2099c032803d010a18e42848ef900b6563472d42519df2016c72d8531119d000e0ff8209006a4b44421800304a214ac77c805b1cb514ae37780611cc9094629581d704a209242ae806103720b947b9455d86d20d8c1848ef9024214c628c92d284a30da41b182508a573c740308ef085c33bf40308f5c80070da41b181ff04120c241b682e1000607fc1048035108600f429586ef1cfa0b9472e452b9cb6036477e84472599000e1eb836906c607fc104830903ae00d4421879906da1e5c0c3852b04ca14c42ae86ef04aa39e431d85090bda398430884a9000639d42398e688abb0f5c3cc8797030e396c12b8f0d0c7614242f68ef50c2212a40018f0908e63bf2298c1d70372332c72d844701b23bf2295c36906c607fc104830906da0b869ab88d684a30c2446b40359146211c10481ff041a075c0f38f291e0a00d47b29341041a07fc0eb82091146079c7828847006a3d94711820d1f5e00d47b281ff1e0a377c1048f2903ae1e643cb835b06c6061c12a825304a2092c7d58e710c7212c49ed8f7f05c25ad42848f4908a614ac2f686110c2a3e9c2678fac8a571e343ca8a4f15120f0c3dc45098f321e5c0c383d50c2e17b2267c5f907c711cc1f14035841a07fc10487990ada0dbc2b1855b0ad2061c1eb8441006a3ebc15e81818c2a143201ac20d03fe08242208f49079a0f5c7828f2903ae1e643cb836306d2061c3a6862d05ca0c2426785ed0bde184430a8fa71f5a00d43888e9d03023eac284851784a612e473845099e0a0b9431681d70372204c44087550a3215bc75f81311f29060612a86710301133e78282e506da0d8c31d82671f5609546658409199a3e5428f81371d7e15bc74e444187ae3c14794879906da15b43cb836f0ac60d8c2ad8369030e185c22182bd0bda3ebc184863b05ca099c7d582551995079e01e87990ada1e5c1b785630ab6061c0f383d70882185c15e85ed0c3618ec26788e30b864a7c37c8fb91bda3e1a220c79906da0d8c3ca84411de23c6431193a327be3cc437586f90c761ba49398f2088830f5c3cc8797030e11042f6861b0c76503494f8f508883184430a84410c463c2478786f52789110647194051f79079e1b683630a12145c295824904ca11040f38ef91dea17d495184b11df9079e7118f3d03ce3d82220cf1d0882) (ReplayFast.packedGroup 6 0x131c029850903f600b431d870683f7014c263850907fa014c263861707aa1e5c0c386cb0e0d039e03b867d098e014c284840503f61bdc264845b01cd132631884c8880b01dc33e84c700a6142432386f301ce101422d40e780a6185c01a80030ada156c2b4927d186a126cafd80e7035a4e52265c1ad0a21132626397488883000c01e94248813019c04143fd8c625d221f3d2dd2e910f76333946c835b011ca50405b933a0a544c540538a7e000c3e79608806b104402983dd00b649f401a405b87ba014c01a83e700b6000c023860b035a0f74029841106da0d6c1fe8445091a090a1fec3fd1c023d7421a8f6087fb0ff4702841b1c110ff620f84231ef50f9e1ee805300060f9ca30803487cf156c2b48f0280b70f9c1ee80531c1a3d94211805a87cf014c1ee83e7099238021f3c053084a11021eec4110006022a0c0c7010cdd014e208805309960602190c2551801014e1ee802d00a63d240fdc02d0ab9014e1ee8411086e10e420481fb07f2000c0c38f451f0a185c284927d045614c430d863b08da0f9c7ce85090c364f2c029927d08da000c7c2822b114a228c45688431f760c8433886ed0d1d0c861fc832119ce0ff21f3c3e71e1a19c437688a7036d10261ee83f91e8a000ca308743081106061ee8dfd082200b470681811c0a000c7c2861706da0d6c67383e39182090a1eec1870f2e1e641eb83dd0bda18ec30d853107c610a421885f50822132c7028df51c2a12ac6f486f103ca22a437744cb80064c8a1eec3e3085a10c420883dd00d238221eec61507ba156c2b4934f1c12000c04443e3800600b42978e0d08224c8a016c1870c1614aa001c003005a08041f184cb0c86142426785171c1a14be2178f948a2f10c42168e08899f37f47a484391e89132e1f18517005a08040018e011eca110621c8f6087c714bc28b84411eba00b41008f6507c61e643c980db1c6a132c37586f51ed2184424786b08997110428b802d07c608047b284cb03ae133a220c02d030e14c430a84410a7d133e26785c2899711041f1802d03fa132c78c444187c6145c01681fd030e185c29884411e3914fe2ad96988a631e643cb83d72ead14be07083e38a2e00b4100800303ae1e643cb81871c1a38041eb86430a1217b46fe85ef0c22384437a85c3114a228c92b88b70a5e385425483e28a5f383470886f51bfa1874338852f07c70f8c702452f895650bc6f445178006387c28b802d040207f42988f288a2f00b40eb87990f2e1884212852f07aa185c96e851700531e643c993390b861bac37c929f1f0e00a47dc405580aa4cd2297c02d03fa075c29783471e3114be02a81d7251a132e09c8f44857b1e5c3ca8641060a1dda016c00303ae17140168df509963bd415e83471df10af678083d708621e642b6836f0ac6156c0c3852f1e220af430886151e123c3c37a94331f2d14be21885f52b22133e4529257099d132e001802d1bea132c0708efc899700b40018df51e02036c06a8e2b1cb6123499384ca89931084704402d805a14ba128c0df1bc907a6702818188663822016c5c5005a060421280530a7d060601688431146204492b85c50c46075c0c084c907ba07a428585cb1ef6094421b929e8b9704d475241e98a1207a42048437280506060c084c9899e3d620c0c4c707ba13242f881810b86104421c84451f3113261ee84c70c46060432641e983d210dca5f41e99eba18ec9e58f86805b014c2e281d7005a10e4218842503d10c8637793311f0e3d7425c8e68830306041908f76881317c42f98fbd1f16339c7b741e9a6620942016c5c503ae07a47ac802d0bea4d7c92483e883d3014c0eb9331099207a40708f8683d313242e2850903ae102431c80db0bfe172c0f492890c52191443294031c711916a018f828c53185c3cc8793059a066c7de8e49092a1ae22e5c5c500a613249cf85ca8bff03847c645cb8a1218ec0708f5c8993075c02993310b8a1bbc28484c91146036c2e5863b0bfe12c473245ff8b8a014c9cf84c88b97185c72394ad281e3db2264c1d700a64cc4284861707aa1714204820b0f3215b41b785630ab6061c2648639057a3db47ce889f0ef63f02264c1e900a64cc437785090c2e1e643c985cb0c76132490586fd0051172e284864519ce3ee20f4c6f503d1132694485090c8a12c473d850b1ca204d426445c79e0a014c7d59331102a036c71f88570c2e52b49728f648b8b102410585c51d7e082c0018e0d025e3e522e2c409066a082c0018e0d06da0d8c06a85c51ce2171c13345c581aa17122e3c0e109623dfa2e2c8d71ce1157630b80db1c7e52b40708f7e8813000c20482168a6304e47ca44098cba061c305852b0a5e3ce43cc87970a1217b4220856306c61e541b485691eb210642988309081219b45448a310ea614dc53c44099e22075c1b683630cd219b420482671f8609544f045318ab615a43bc850c8a5f000c70f452b8f321e5c1eb96b68a2f109402a939e899f17d4218934a899704d4745444182723d82204c7990f2a1ba41248e2287fb12ac73a43e79dfa3bd477c8ce71e110c8631d850907cd09467b08f451f3a18ec28441e7a5a24eb20dbc5f12971016e7ca84251c1100d601a8e091ec210647a24035806a37f42118f3c806b10542178e008007075c3cc856d06de158c2ad818703fe0824001805b036e)))) (q (q (ReplayFast.packedGroup 6 0x5a2405c3af29f5201e1d28edc8fe3042c3a6853c8fdb16443cec0b109391c3e1dd959c8c8b13442db45c3aa161d3436243218db24aac1d789de80a31604028832109de4e1a227c3d907aa550a190c5c300a20c84074800f07b20f6c00e86450b7a1c04276844f14ea15c43c9835b06da000c542823f136602dc34680a51c8519169c385c381d21fb225ec20d035d0f8e02b892a80a3014427183d707aa11541908017001e170a028c0e90b4a3bdc1f185bf0de629d454085e50bae0f641ed8a850d621a140288fbf0ae10f8e0748a811dee29d426985a50bca175c007801d0b8216142c38a850d62244405a83e2889f005c00792f301010f8e34280a321190d1e552951113a10c861eb83d50642138c229409f80063b8c7d38fb9013e390a190c3210b4a4e9a190c34701d20c84527816f122225442df83e30c8a113c3c98a89150a38841c3857f0ff21f3438743e3801e005c0748321149e02140b784bd07c6263a25ec35906c21e741e543e380f238721a3c0e90642293c0b78911001e005c04283d707b20f5400e80bf0b4a12f426f8a75016a028c1f186451bc638cc71783471c790f8e1eb83d51bca38d471883471c7d0c8607483d7002e003c19084c70fe219141f18f771f66021470f834780f20d1a3f8c00f003a052448884df14ea02d40518e4a864303a41eb83d90b4a0c8425e86bd017e4e440a48587089e254454483a324291c3e0a980f70e1d1fb62c28587150a015c48847e192d603144fc47b98f722a6434689c68f731a1434389b68f3f168c29c479d8042003c19b81090e1d1de61da8f328e4f0f543938415084246fa393c3d707aa46ac21691d88e3b015c562470f87aa0f6ca0a47078466130a074c00f0822005c04280e88df3530446e46f7ae76108c21c842f234d1bd620a8421204d1bce39e86c68ddf16b40df40e987ae0f5407446c787aa0f6c6ec46c587ae0f6ca29467f885a40c2322c3d907b61912329c59b075249a230dc3d707b65db2190c5a528b5015e19085fb0c360f5c32980571f4210547ba46538c360f5c7d184151eed015e1eb83d907aa0f6c02b86458b7e18a62de85708c370f5c1ea83e3098e015a30ac589093117fe2138415205917ee0a781728be31424a4f45db802e003c04245cb911a16e2265c183030a1f2a18dc3ad063511861c48460894f15fca808e128643129c26583210ade0ab40a78021002e003c1ea801d0b122a3ca4f87f511be488c391978c85e30a6c17845c787ae005c00783d50b8b115422985c38cda020a2aec5510b6d142605187f089970f541ed84cb2cbd0c8619083d50afe145c28485b68a2f0f5c1ed85950b36165c2cc895d0bf625da1f1c5170b7e0f8a28bc3d523650c861908516899f0e941e24321898e0f541eb84530cce157425384c70f3617942ef85d70042005c00785e907aa007455d83210d622a3c26792e08adf069450e455d898e0f541eb84530cce131c26884db06422a6229fc66b010514be26889568a2f129c53e8517098e13441908a748a2f129c53e857f07ae0f6c28b85b70b2a165c2cc8a790bf62a2228bc3d50a1322343e6921b27c24cf2267c47508e639ca253c3d507b6160425384cb8a1e132639180f729d1129e1ea83db1fed113e3ca85a7245d112e391851488834edc44644058f2a193a1fec67d07cf027473943e387aa3d5c7ac85bd245d0c861ec83d507b61624286948b09321c8c33e809d2bfd0bd62a28a7885c30e34b638951258228c2166c4eb28d9094617a93c083f717442ed86b483730b9412a81b883f35c5c4c441e5a08207bc803408d870a1a1c2bb87a680a7194c28740358b0a129a016c63f112900a602580031c76518a001c029011a07ec7908f7b00a614242b1836306d215a40018f7f005a18cc31b8537061204c409b8eb702723a5c2b78e04800700a404681fb1e423dec00180350f9e04dc74b4035805202340fd8f2100a6142430d80351f1607940fc940483cb0234014803500a614240019461055a3dec7c585f303ca3e1c45288c30e561c447c6863f0c823d746f78efc83f7000c02994610c2e156c2b482cd0995079631d863d0c723d7417082511f19039e3b18536805300a400180530e865182014c00300a600a430b81ad00ab156c2b485108053014c28480e70c8218e40fd844b089a00d4afd80290b8e3832014c05303f6113422595fb0a12039c3208639087e186c30b803503ca00a4451884300aa3be4ac78f6c80ab014c284861b006a01520f2c1e51c01039e02981fb0896039a0fdc00300a60d6c30b8f8506da11141f1408d80a61424046863f098e18e4ba4408d811a07ec323805301cf000c94a9460811b039c02986170006156c2b4808c84a31c4431592ef0e5507ee07380530006185c2ad856903f6023604684ca83f7039c02981fb089e3e542208f65098e142430b83d5006a1e643cb8f2904a20f9c782425183c24db4a248faf0c723eaa0fdc4c700a6039c2208003009615b42b18e570111039e070800301ce3844167825083cb37d470a81e52891039e26380530a12186c30b8035000615b42b181870cfa039c0fd83fd1c1a1bcc2f883211c0212ec31e8df503ca5042190ce0d06da0d8c298863b1bea1c1c70a826703ca0c821fec4c70882014c001804b0ada158cb0b84bc83f7014c2638509005a0ff2073c67d01ce) (ReplayFast.packedGroup 6 0x33435e83d907aa0f8c2cc8893114e15e495585b7068222343e68155013a1852453c893052203341f1859905761af41ec83d5124a15dc95585b70682223490d87a70cfa522a449c4e1052100de2fa803703de522215dc3d907aa131c15d948a910f02fca7042bb85221bec353867d098e0aec06683d707aa221c26b84531511221e148888711d21ffc449897128d61b644ff4893910e23a43ff88e524360a442bb87a7070a24dca3586d91351221e2cc82910d7a54943de83af0db224ea3dcc7b915a2272c3448a9e8f5b0f641ea87ac8b8f25ec4c888871341145e2e38970895b000c11f40a7814e224a220c3d707aa46cc8e7841723e50a4628b829101d2110425684dd122112b6220829101d2015c25684dd150912b602881570af2110414880e90f26163c45384ad09621b9c26e922f13c225440628e7e914f0a44263805102ae03a435e84dd15124aac1d889508883145c148805102ae1af449888a70de6015c2b784c707c62a7c2cc92ab0b6e0d0422048a79262145c14886bd114e24aa498c051133a055a453c05102ae131c47943e387c62b6a28bc291029212b4a6a805102ae0a4428b84ad114e1af407485e51262175c35884c7131528ee535974b15b5262e4128957131616dc518c5990b3625da4c5c88b111a238490d952b2a4a0d1c56d495780060db41ad823e9263229c26384dd0e3a2a045428a8906b60db4001859905a226cc058823c8b8f2acc9eb89fe8a2f1e540a48291095a5352170c3d907aa16440588498852301440ab80e90d7a0f5c1ea899d05c2145c56a8a8914e2114c33682911349145e2e3805102ae145c07483d707b654941d888e90ffe220c0b5810b2ebe24c47708a7892630f5c1d8805102ae145c0b680bf251e0f6c0b5810b2ebe24c45329763155924c61ea83d708a619b422a805102ae145c7ad8957002e0f641ea93750931171e07483d707aa25ac4a8894b08a619b4148893085c301440ab8517133a03a42e38a89131625441d89525255623a42bc87ff05c224424abc05102ae16641eb83db12ae0ec40b5810b2ebe3b845464a1d8bca175c1ec83d52cae126424f858f0d6523ce2b78599255616dc1a083b1111a23cc9db89569333136c4cc49f9826643623f9c5790fe527c6bb192192b3d277e2bb9776938f0e246f949c181f20a6cb3681d921a526762d687950b5e05cc6f394d49333134454c49019202015c4ff498b89b6135c540496387b20f5437f86fb2e5125762d9886b1121246e2a281132ac1236695d83c4918755bc4e548bf9cc649fa45ec105117903361eb801707b200742d686d5098a049406648ad8cd60212412c5770aea2a7a3f9c5b324a613fa38ec1490b2248ba2fdc3ad2edd15be2bc85751229113eac583ca86931a8ca89415782ae555c2fd42bb8b1e113a138c6672b2906be3ca938882af15bc2fd824f02ae297c0d7871d158a09c41bd83d507b60aec0ae815906460f1441f921b089656ba15dc2bb0cfa0d243f6c7230f3b1634b2f471d8746258a1a4c24f035e2b14138815714be0dec45682c311b2237c41187dd0e3a0c8c1a4471d958a055c52f837b0a9f0c8c1e242bb835e0e5c0ab8a5f246e09f44f8427b87b20f5435387ec84e30f641ea85730af615fc549891b0d4e1e720d7c15714be0a244e04157835e2704138833d02ae246c1c689c104ea58ec4f84271850a26620d7c56f055a175c007827b035e09c213dc56f04f6055c48d8963071a005c00e833d2d7a5b1c4f880cd147649ac06281110632429a13dc1571176246a138c15712360e344cc858d04e2056411e822104f227c2138c3d507b6143a0abc5e50bbe175c2f488c313e21c740ab8abb067a09ec4cc4157917e053c010800f02121c7445f8a1d066628ec14d815683a31a94a9641578e3a0c4c46189f1117e28741bf88ad0bbe005c007815705760cf4199899903a228ec0da81ed03de3fa486e86670111055e38e88c313e222fc50e85d7001e20943ed833d066606bc51d8157074e086c2a7415784e20e2c45f8a1d06fe22b411f823d0d4a0274562857f02ad09c638e88c3067a27044f8827113311c7638e8ac50fe64adc12747f3918627c42f285df0bae17a44e087f304ee2aea3f9c8c313e2087438e8ac5071e22fc50e837f028a2104b0883cb15262b2c1ce83b31e9e1e443f98a3a8e3b1e6c38e48c3876a22fc50e837f029e22b42eb8021001e230c1e5838f07162b144e081b12cae15fc99e80a10fea237c08488eba0be417415982330f51230e45685df0bae005c007833d0666230c0418999035e074c471c0791fd207647f348d58d4a4b1a461c021001e042245fc2ad0add22b607b88ad01ee22ea45ec3d507b61634ba748bb87aa0f6cb4e48ad923603e44568a1c916f0e6c0b048b586565102456c8ad0e390b5e1c4874305ad22c61c482d68bf717ec48d48af853e0eecb0a48ad87aa0f6c3a4858b0a2922a61ea83db0b16143a453c7930292164c917489da36611e484742d7853e0cac16b4893922a24942f285d7001e0f5400e80bb0d7223eca88868d11ba470484b888308ea16e2432c37b2b6d214e14f832b109f0ecc18345cb80f23f5a053c057153e17942eb800f07aa007405d86b91396029c7a79087212e1f3423985ca909b199c386484b8676066c16c4847a4a616e2418c91114ea029c4d9482f817e)) (q (ReplayFast.packedGroup 6 0xc6cb598ada8c8b01440ab8281127627ac28bc3b106533b842a29568810f01440b9805102ae027c4cc8931146200042f285df0bae0f642f480872c6e5accb2e88250b6e222c446921711c2486c28b8645117a0ca2322c3810fda1e92194c09f00a2055c1948a1e8b63131c170407d876601f2225c32b25210ca64eb8a290643166494542cd89b609c61d7832883cf0ed4921409f802e177c00e838b2d8e021c9368001001e027c19e86690e1653fc10b40cd8222194a04fc017001e020c043809f01d209c413c89e0813f005c007808304e203a44c74087803a0e2cb6380010bbe0ed411096bd2905015e2cc8644803b5acc00e8087098e01440ab809f019a015c47d892105a216644ce892a819b2b4414689ca817703e4475409f80a2055c066801d2cae021c26383e30b320b3447d89250aee16dc446921b03ce544433e87ad122901f61959496803b1b14b598149013e1634917800f003a02dc9fe805102ae021c39388250b2a131c2db888d243654ac0288157104a165404384c70b6e223490d87cd1116238490b80cd001e175c0d885e50d720f5c00b84e50b5202ec04285490c2a0c842d883b11e7605ac03e903520121484225472782ae20942ca84c70f7216b42d485b71116223490b921b2a561c9c3d38381070a26b2393cadb15661c761d88ee08d8b5acc362858d0bca175c1ec83d50d6612740ac88ba8d8b13840434615867a543a301c5772ecd176eb18888c8b8f44ec0f581ef03b245522b7c3af25f114fe2cc8597157114ce1c796b487b7051c3c883b12c390b362bc80572ad6230a0f3c7cd2436079c4618924846f539404640bb936629d4a888a84810f021c00083d707aa511c04380bb059a08da1a3c6670e1508de00083d72b560f5404394230bca175c11b40bb810e17942eb83d907aa02ec50e9729046f5acc35941e78f4e384c1c288fa817702ec028815709ae176c1eb83d5068d02ee0288157019a021c420809f07b20f544d98a89150a16642bb838500ae2444b94871d0cfa1e9c46e88830aee0f5c1ed85b505ea1b14299975e810f01440ab823703ce08dc1eb8017001e0f542e380bb239646c429f80870c2914fe19e83d50b8e02ec8d883d7239615bc11b853f040e185229fc5c7017646141ea91b10e4e452430181d7000247d41eb91cb22ba01843db933110222014a62853f21191ede1ea85c7017646c41eb91cb046e1852393c5c701760f5c8e583d5236215bc11b8f790c2b40ec20c8614817708dc2f285d70d72555c074800f003a02ec418908e8adf17942eb87270ade1ad2393c5c7046e0f5c1ea91cb236247bc20b861594ea26cc007801d016e4c2a2e3c67d00021c2433e800107ae1ee4ad5952c8a7f4c9425f423787aa0f5c22983dd0a7e171c29f83dd07aa0f5c22a8f79229217942eb86b5001e0f5400e951323ee02ec44e8237211d171e2f285d70d6a1ee48fb45b18b8e16644d2456f80021c2a29fc3d507ae1154229805102ae005c007853f1331027e00083d7013e5d22166c3d7002e0f5416684550cd64dd204fc7930f2a01442d880e902ae027c26384dd13662a1430a8a88813f1e4c2d885e50bae1acc39380e9000215bc3dc809e8b63139427080e90f262a144d987270bca175c35c856f14ea1a342d8472786b60d8c2ad965f0efe0f2a30ac59905a22a022d8c3d51e9a0f5c7b480011f4e105c04f456f801e007405b452f8fae1e9a11bc237136d12b61b684ac8523005c040922f06b60db4001823c814f44dc0f190048003000401bc05102ad000614880a70b32000435e80370ade555c412852e8adf0a4405380010d7a23ca297d6e52a4a5dac3de444b9326285c0c889ba8523134400080a705221b644f286bd0b320ebc3de88e90ffe51ac29741e789a2135c53a40a7852203340008aa509a20a4406681e714e200045528575014e003c1ea83db003a16c484780b52aae25dc56d859b0ade16dc514888d26b205741c0921b08961e922d8c291014e005c00e80d12b46432a1a3d1b3239e106481f41e785221b6414880cd068d029e14880cd014e079c53886d9068f09f45024321954a0d1c4e88adb1e9e544c49541e7814e000414886fd03ce131c35e974b0641029e053800105221bf40f384c7019a1af422085b125560ec41d589448b6325dc2b7c59b08822924b7985b688830e2445a42bb846641d20f3c8252a2615ba053c2910dfa029c3d583c10522131c00080cd0d7a209451d837b2e960f8c514832303ce0f141d086d91409079e41f921b0fda56ba053c2bb05221bfc053872703ce000441282910dfe131c06686bd0882139454444418b324aac2db834111162234470921b0f6e1e943a6962a83cf00044128291098e033435e8adb20b625c2053c2bb098e029c0f380571445029e00082bb104a029c4818441141d029e00082bb104a0a4426380cd0d7a008400780a7021216342208a6b14e20e042cc85b1111a486c3d287232cbd110614884c7019a1af41c696c70b72222c47084412eee25dc24cc3ab2555110652495251289029e41284c7117624ac48680a725560e2c1d596c7120d0aee14886fd0f55079e42384fe806f1b641484001857611b414886eb07ae0f641ea861512c616444499729093246cc8e791f3088218842fa803722920b3c0eb93df2912228c00081e68c2b0a4445f82bb0522) (q (ReplayFast.packedGroup 6 0x18d43cc879703e200e42f641f18ab615a4303850c811f000c7768f590c3e10b470392c480bb00fc9664059805e016431a808f1da204ac0f84059805e3f2c0018eed0ac615a402e8fb30bee0164ac888a310860a5c768853b26323dac78a4297805e0174047c08f1c3e04d40f8cea5036f142c3c0408f80e64e2a02cc02f1f9601747d9861f005a158c2b484390866387c7c880690952389c255840f1f8a3efc740853b036e49544518f151086096c02c81ba80bb0004017802d0f321e5c2b185690c12394c2f69721081e3bdc29d8039003e047419a8549132900e600f802d131a0cd408e402f805a0c4c01c802f1f6500e645c8ed1005a3e8c0018eed011e387c41d8f1503be188c02e8039086610b47c88f590952389c2558fc51f7e3a0433886ed04b64e3201cc02d011e387c41d8f1500063bb40ef80690bee0fa445288050ef63f241308038811f22e4768812f1f4500b679c802d1c3e04e47d1402d9e72000c776836d0ac60d8c1b4856903d600b4031806700d2019474082651e2a3ddc768830704a60b8c0f88fcb0a8214846664039a6fe3a92016c08f1e2a00b43c482bd03120bd4298402d811e3c5401c804f011e3c5401c82bd03123e8c3cc8fb3085a3d64016878a80733e8c79c829703120af429885ef117200e417ac6070f0900e679c8fcb00063bb40f58fb32b222294402810f1c9a00e496642bd800206247d180031dda3ce40f5835b06c60f2c3cc836d0f2e158c2b48f7703720bd415e85370c8249bc18285ed040e1e2c30686131f663efc11f8f5904664acc63c831519050af67d18f7703720bd40018eed1e7207ac15e8fcb0a36566c61842f59f463ce414bc1311da106e600081890f321e5c21084151f663d6431b86090bd9023e7d180031dda3ce40f581b91da20bd47bb942b011e2044402829685eb0004768805d1e720b8c1b1836903660c1c3cc879705ea18fc1ea804f018e28bc2f643d583663e8c0018eed1e7207ac3cc8fb304261e2c3258985112a3d6217aced103663e8c0018eed1e7207ac2b185691f9614ec28f929d0426513a0dcc1b31e720d6c1b183cb06d206e4409888105ea22e47e583090c5a0b943c4800100063bb40f587990f2e4a7431a85190eaa1c447e486070bda28ac4c28669052a28fa17acf391f4606e440a8857102220140018eed03d63ddc972829780063bb420d8421082a3e447d98f592952389c72681951f7d07c60018bf71996013cae541dd8c721e5c3ca87770a320ffc210804f1f6506e60018eed03d606e47bb862f26863e947d482df0492235c74041b980063bb40f588b91f9618b40dc8fa91f8a12e474041db83ae000c77681dd1e7207c40ed829683bb00040eb80031dda1e643cb855b0ad2022c70f81f503ba3ecc78a81890c6e17b43bf971a852f387c6178f1484f70c8c4f841af82c2143c28880450c26121c1fb40e98002090c11f809324ed027e00083b904420a7c91582a1029a557c39680232e165a52043c36506ae0b4a02dc633000a19ba01bc0010c22565a010c001052e020200ec00b2635005e00b801d211611cc841401d88ee11e48d64017a3ca424423a91b6801f0a7ca664001806e12bc0748001001e24444ce802112565d94492837b002e199c336892109b60072007c00f0f3900762cc85b7112e1f7400083a5003a0f14193805a802f0f5c1ea8453098e3af2007c8bd0de61c8c0a4858d133a000404383d70a8a003c5118adb15660dd41918599074a0f1441e809f12e1003e4ce80010aee56bc46988dd11be238444187dd10ca003c2ca85990a7e186c524400f8002021c07483d7002e003c1ea85b7098e06bc2e282f4835f131c4ce80e90b862a2426d83dd035d000604384af003a24342a2899d14b229c478386f30f3a16645078a6b0e460e042bb87a511a6237490b8883000216da0d7c1af15a9021e257801d04f624342c68086800300041eb83d9098e0f8c25d4087803a09ec4ce84ad14d615dc267888b242e021c00e84af121a05247d1964c895b0074257955712190f8e2d4808684f712bc256827b133a555c495427b895a26741f18adb00020a5413e828f05122b5450289a513a25b5c13d8a49154a219426887b2895b12b414485b11396153cb9345b1895e555c47d454f874a15dc1bd8f0b1dba0a3c44b874d12f61f7443283c5135e0c4c19181c107724a444d644ad874a007413e828f0de616c40a483970a9e223444b921b0fba12b44bf89ff0aee0decad787a7078a1c8c33e83231d42275a256c8970fba223490d83a50bae26842bb837b0f4e21941e2867d130e0c8c256922b1305175e00096d70b32222c44b87dd111a486c90b83a50bae29142bb837b2b5e1e9c1e287230cfa0c8c7508a088baf219496089708b6312bc00089012eca249447b8f0b2dae225c48387dd10c9153e78585b90b622092010c021001e22a436387490211133e00083d707b216d42dc8595098e12ea257c5af003a505a170c4db0b710a46a0c888c82af0dd42a7409fa42e23842dd87f12a15021e00e8a7112961c7452c405186f2133a00ec05102ae26740438051003a000404f92fb02e6164405882e1095e0a4204fc087013e00042f285df0bae0f5c0108017001e0f642f49637098a12fc2d484c709ba047c042864512d61f845568a81022601ec7ed464580a2055c3228977140a) (ReplayFast.packedGroup 6 0xc549f54037877208841358149072e0dc415282a7006e02a405680228d073f4c7e68fdf01b6416217dc26b05f609922ffc6f722c217fc33dc6f52041191e47795d1124d18ce1b48389000657d2311c0030f321e5c10996c9038a07722e3c2130b8e25e230fc011000e02d206ec5a9080603722efce0b02d50bbe114869681830bbc06081788b63150c2cac4d70b710bbe17785de897f3d8c41e42ef818235445d483a306f612fc68a85951af609ec0ab8d6d107a168c1774595975216c42ca8d6c8b6303046a8826d077a09f466844bf975203046a88f071ada165408985b11af50596a3e84bf02161af4acc40c18c662ea42cd86230c3e223c3f4888b11c2485c3238313071a53c466881251af60ec471095251e763b840b580bf0d7a1d346b6810b2766030420684031aca356c2c8854900f6050c82480f702c9188e5d48149147e131c2688d650b22118c3118d7b0f2a0edca8e85ad0dc204943e286db19a21c6c13a8eff016231fa323c64718fe09d46688651871a58ea311c4630762166c26384d71ab6188c0b68ee1017e35b42d484030d75188e2cd92170ffe222c47495250d7a57b46b686230c9715142da4647975205bc6b9859b071a58ec66894f1242e222c30f84c709a2135c6b28d5b0c8b02c4a03463382de35ca0efc1df0f89187e30f85b6895f006400984ae8c5b1dbc3b481dc8c57151477d46278b3653c2311c5772d6635e230fc579164e15dc2efd5571af10f86201975e87bf0e940ab40378442099491b80370479043611080a901925482061c5a7037d03062cc857509a216dc44688691116238490b846d0b5e1e445208a3d1752051c1d8816b1c42549479d80c10186177c085810d017e1af43a6862518fe4eccb2e80a50806117c6ad886308fa11fc1f083df0e261a0c3e9461b8f9a486c91345ef8a2239dc28645eda42e16ea2f4c4f5262917961ba857f27c5177e710946b29b654922ebc67d0371171627193868b8716142d185c10f561cf4bb994d929de01246f6413f827e05aa2d8c5a1076205ac3ff88e9242e20f42d88d7906f63cec1e2874d06260c8c3c287431a2916c6b588399051231fa2cac5a70a32048408985810b82138c0928d5b19a201ec2a380c51ffa579c85545658b4e16143e281df0f8d156e21093f30c55153e0498041000115061cc872f0e76496434c81dc83bf18e492c867503bd14fe3b08f1e85070a0c1a088b28a6319a438544cf8b42133a297ce9f1c26027433e8e94899f0ec490b88e11c421ef405f86bd1e3513062d193ce830318140c040018002487a151c001054512f60009720895f000489c42db80020b6a256c0010cf503ee00080fa890f000468244798002589a23bc0010e8d11d6000964088e700049fd444f800259ea1ffc00109810fee00086ca87d3000472f43e3800253aa1eec00124510f66000949287af0004a1d43d5800252ca188c001261d0c3e000876a860b000471442fd80023c8a17dc0012b2d0bd6000950c85d7000436942df80021d6a15ec0010d3d0ace0008736852f000493341f580024baa0f8c001257d07a600087b083bf00043e841dd800217b2011c0010045076e1c4844e839b00fc0348443081e193c1fb41bd8c3e17cc32641bb807a12f20dcc5770b3214ba0b2d37302c1058ea1e830b0399048e07593aa811f1e643c986050d61017e18e8d4e80b3000c02c8ed71dce0ad474340599d460acc15c8e8e80ab18dc10395cc807312ac137402f83d210dc21c8f7a805b07640f68df4800b00e47d9805500723ecc0178f77005a158c2b480050efa016429b8fa300be108c20a8e1f1eb2083c01f830e80bf3b447e5836306d2108c0dc8e1f1e2a0c4410782eb1831001601c8fb3005e3ddc016800500b31df47e5851b1f45001601c8fb3005e3ddc0168059000a3f14313805f10b2205c0478f1500c24cc2047c5630ad24a8429c405f82c60ffc78a805f25423b42002c00100b200e47d9802f1eee00b40018eed0f321e5c2b185690c62023c4c6877f0bda3f242f786091eb21594752816510aa058c78a92a1185e00142a0408f8c621e643ca8205041e3c5470f862f00c2058c42c88170376092407086e90dfe3e4202cc0391f6600bc7bb802d186208141078f151c3e18bc030816310b2205c0dd93311f8a03841408f910dfe36a201cc02f1eee000c77685f71f46108402c8fcb0a3600e41fd4059805a000c776805903be07d478a883b1c3d016602c8fc5005e3ddc7d1802d084218840018eed0bee1dec3288fc9114a228c40292d104c24e949ad8ea51da23a0407582fd00d6203c0918f150a3220ec6f58e1e80b300bc7bb8fa30842188401680031dda1e5c3ca80591e2a18f404782fb10761dec3bb8e1f1f9214640fa8deb2666227a047c0010f3200bc7bb8fa300b23c5431e81890c8e34143c040598842000c77685f703be018402c8fcb2b224ccc315405980c2000c77681df084218842fb83e9037a228c16f92d103b900e600181ef1dd900be01680031dda158c2b4802f007201647d981df03ea3c5470f8f6b24aa14ea02cc03900ab076c016877f00a900e67d1802f1f96158c1b183690ad201647ac80391da214ec28f8f6b1e2a0c441758d57085a10bc7d993e91c3d00e602c8f59005e3f2c016808f1f6600e421793791c3d00e60008073005e3f2c02c808f1f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec19e8333045a0ac60c481871e2a0764776422d8f1a1e4c3ca81871302267c4d18995130a0e042bb829b07563784776822d046620ccb1640bb81120d6c1e540b381120ce431940898112062c0c6838f0e250226044818b002a06341e48372811302ec3a3867d0ed60aec4e48089138a1a144da89c9071a23e42bf838913560d640c380b302be26f4158888d0b124efc32784c71372165c2db40898b8e19a433380888b8f06240c385c685770aec3b54089801a0054044437386e20524059808085770e343a380b3030e08d415d40b3801a006c05940bb8e8e1dac1e49717071202ec4bc86c7135502eeb8b838d001a006c05d823501660dca34bc1b522050dce0c481870466029c0f0907281770e341c48373001a006c47a899f0afe02ccaac86970fea237c47a857f1302003400f8187021202ea3b5c18b031a1c4e38983708d8f0f241c683890312061c36380a703c207dc80146c7803e00340848189032207640f686c71fd11da62bf96671c251d1e0129239071a0e241b9800d003e061c00d80b30e8e04243b4876b0d2e23d44c0899f12f23a7c2bf80f90fea237c1e488ea8ed71d1c0c48187079208423b4c01f001a04240c48187050a1b1c4714747801a0054041874707925b223a3c20f04951cde45696c88e27003400a801b029202cc04046f3831606341c5973f2e6e0dc2357c6af07325cfa25ec3330979009e1c5800d0316061c00d80272e7d1bb6144829513891a7e941936e8bd72714a888a948a5f160427a921d0ef614ea25ec189002a007c0c683b30d3e1cda171c28f052a267c1718acc856f1f3490d852e8563486c3e683812cd659d2125c189001a00540c395f12d91057e00f800d056205bc08482b7031200540c6815f023e1bb412588ef12da25642bf84bd12820ccc42744bd81f2062418c811513821bcc86a424b82de057c12585810e76169477b84bd0b81092e1a983b3049512f600f8015023e06240c5801b097a22242f5424b873a0f1c1258905148628d42bf976e8bd7003400a808500360f241c5873701663f842f5811106321c4a2f5ca350a8e28ba25ec5e70bc2176400680150bd6006c05a84bd0102582491c473b8b021712277c4ef068d1cde0c4818d109d1c4e86a81351fe91bb600f801502be047c2c0893d142a044c2e2800d002a1cec508415f8b02168c27a815f0b821bb42874151800a0542158c17125320ac42d1815f0b8205242e284a1000a51e20afc5a3002a007ca77815f09811bb62ec800d1bda10fca568e9507ed1b163278463000a0c56931815925850ac600f8015023e0adc39b82b1141624f450a9763242e1ffc41e88e9062a1b1479d8a248d8b282c29f8865140d0c56505893d0e9a0c5451285a70f8a0ef4389431586f606240c6827d0ea6567c4ea8a0706264c22158c01f002a047c0c4800d062a251c52a8113056229b41d896550ff61ffc41588e905ca28ac362874d061a524419a83b901062624b7589db00f203147ed46c59e76251a172c75305e10ac618a8a55128e044c0a382b70e6e0e043c785a70a7e28ac15882e505360ea43fc87fb1e8e1f2c415874d05da1f141de86ec857f1c8c15f431582e21b1414a85a7003e005408f8315155254fc13e89e6862b14fc2d38587001a005418a8967128204542e084ef129a1cee04285471d210c5613e81250a7e169c2c389f52e3e27641cb83150b825cfc3a686fd0f811b1639d82b70e6e1d1c0ab883d04fa1cdc1918381003e005408f8189001a061c36281d700f2020c800901f2b720cfc3be9491209241541dc851f13cd1d6e2d28e6e8d8b485c191801f002a047c3624747870225cc13d8ab48e770e8c1d289728d8b1cec4ac89e71a9e1b1451a473b86460634bb196c1127224b4b3189408e6f007c00a811f031a2884533896d155e09f4147829513f6267c566966314860c543a687531c5a2b5a397c3350e4f19b43c3471384fa275237fc5a3274d0adeaab801f001a042477b85850bb2003439e8511056e144c2af83f709de1702379c33d12590b8e33496c8856f179c2ec96b10f560e6435a42b1ae3a28aa13fc73d2439092e369824b05c6007c00a811d127a044488b424b85c6007c00686d302120ac4379827f1212092c79c923884970a6c0c48015003e061c1ce83b5076e047447788fd124e051c08895bf0f22435488190ff0ff20adc12587ca84ff1bcc171801f056206240c58015031a3ce41b886ff124e0ef408e88ef11fa044488181b511ea09fcb64866912391bfe1ba8d4f11dd1bce07c801f001a1b4c08482e321cd1bb612589da8dc30dfc9f146db91be1f740ab46b98b565ba2171c01f002a047417142e586320c7450542e3803e00343698109056206240c5818d0d720b8c1b8839d06320c7450583b5076e275449e8a2502221684adf90d30ffe0b9447482550f7d0b8e74582e31d091ae6094813722590ac60068015003e052436981090d72047436d82b1127a04447568e83026e3ae2158c01f002a1ae408e8f370312061c37082b11d4e0b8c76946e19d120b8c74146db803e005435c811d001a05243698109120a281c07c8e8d1d0604c474c46b986c2062400a801f031a1ae2369c18d030e57d2365c1490f260e6c91c46c7935603e447c46c5877206240c596be8d771dcc9cc46b9860e1a7eb7c83088d2f25e405088f4862b) (ReplayFast.packedGroup 6 0xe9c0fc818d12a625cc0af895e83f3062456b8a9b1582057e2ba815e831b19f408883a7045a15dc2cd816b0ff2486c0c681f9142508b60c48ac7018a566412a90a483f30e043d341f793f6278c4ec87bf13da24e42bd818d89a2194a00dc38b0316061c11e8027016206340c3801b06725d72084c18b031a1e541db8370804f04244fd802705022b32084c18b030e0e2c11e809d2e7e19f473988fd004e0a0448e40bb814e1f1c0068187003602ecb9f824107320e5c04e939113b6299c4848e9f0fea237c9118723016a1f4413c858914c215bc4c440bb814e1f1c05d8109073a07dc0c3867d0312003400a86a50d4e09f44fd89e306f615ec3d3828f11be25f43ee83c506261cdc1084109821207de13e87d113e907ae3c996f0821319f435286a7021209f44f14109804a062c0c6810906e20e5c9c841098f2a00143db827d13f60dec2bd828f0f4e25f446f866b0fba5c44b6440bb8cfa009405387c70bce17640c4800d002a006c4ed81090476096c53380bb14a21ac413c898903d60214208866b03ee48e49ac81f904aa3c520fcc1891e2a276c13c818704a63bb47408fb31d4a3f1425c85f700663ddca3992ce83ef276c13c8989001a00540f580850cd65b2400f96eb03ee0eec515811d128e044406290ae83ef276c13c8989066a0efa0afc4d106e64aaa084c67d0f8e062c0c3823d07320e5c1c88a6712121da450540bb813a02c47398908814f08b43e3800d0316007c0c3801b014e053c05d81f714ce340c44681f90fea237c70992230cfa1c8c1209213016a04242c4815f243a1ec452d41f98afe062c0c38e9f24c202749188a0a83ef09240c481e705761de425c8005082206241588f151c463dda05dc793057602ea053c25b0f8e06240c58187014e0ed40f382bb07161e544ab823d0bce17640c486d90d6202c432340a7845a1f1c2f385d9001a062c00a818712120e5cb9f823d0162294435880a703b226240f5820f010a13949e441eb8312061c10a866b0e02292c0f0c07b099a40fa0ecc189001a00540eb8079010607840ec900e83c3061c80440a783c2003400a81f903ae020c05341e18312003400a8187062607e40eb81e103d607dc041900283f3003400a81f90e6e2622116c7c70316061c11683130786096c9c883972e7e08f433e80b105c60b5446985e70bb21ac41198313064e0c7412589a3130a5a0c49642e386260b8a05dc1870732235405d46cb829e4e42116c5e70bb2062c0c3825b27220e5cb9f823d01621ac411685e70bb2096c9c883972e7e062c0c3823d01621ac4119867d03120ee437986cb06f60dd4510828f2a3e267a379c96d12a62504432857b275220fa374c3bd06e11b2e0c4959f0bc220fc5508ad724361abe2bd96c285ab003400a801f031a061c00d87a32d861c8c2bb857b05aa057c54745e18e26567a1e3c1890316099c13286bd110d07b614d88a0814f06240c380a703b207b480542bb876a1bca12dc7b90f261f1c1cc825b24721bcc762425b8d961f1c1cc85e70bc2062400a801f030e006c3e583c7076a0eccaef87b30d5e5bac37493590f5a047415d837304b644cc09490fc85770ed415d89388d971ee43e583b70d951f4e2b384b30a6d1f4614a828113b51b2e36581728f971ee40bc47c78b8e0224b95828f050a26c212dc18922ae467c85e911704b61efe49c811113b11ede1d283a1140102ee006801b0f6e02ec35780b48f7302f40af47b78316061c3d980bb073208f23d9c18b030e0e3c11e80888f6318ac52a47ad831a061c1c882d28f3b15dc48d478d8f9a2234315477385aa1324169476b8b4e54fa3a3c74d26291c4e41e921711c21aca376c75f0bd11b4e1bd88190f491b1e2cd92c08d673884b2895248c674124896812721ed17ae2bb85b48b8f092c044833b02be05e22b7c189001a00540c38669042a021405983eb2f1d0d6e1c99774869f00143274233877a08b60c4818b29c505f62c988b681771bb4530828d1361022605d833901120d4c36940bb811202ec1da893904ea24ca05dc0bb01120edc1da89cd04ea280205dc0bb01120ed40be822d04ea09e44bc422d867a092a0bec9a707660ed44ec89d50f22051c088817d0ff259520bec3b3076a276418c829b06fa0e74410834f0f9502ee04483b507660edc1ce96b302fa272456b8a2112da290c05d89fa82fb08b404483b507660edc1ce878f0466051c2cd817d144a27345238a010702087414d87cb0ff24b020bec23301120ed40be82bb93aa0ecc1da89d9002a007c08e811106320f1c88b417d845a08cc2cd857701120ecc1ce817d002a007c15d87bb2a4a1c4431286c106b61c9408e856f11da21fc48d97388adf062412a8111220d0dce12b825521690d6e13a89aa857708cc47487ff28d508ce11685770f1e5acc04483b507660edc1ce8189030e24cc49e8973128224e41c285990536087415d835b11a654443d389530cfa0dcc3de88e525ce08cc77443738d7a3a6a1adc8e110661ef412a8f12857724e44b989330bce17842ec86b30dd2259c15d86bf0d0e3ed215dc29b070a1e3c1ce836306c20874973856f106623944698f270bd6193c554422d82be02241da83b3076e0e744de8ac712be28dc4f68a1901770a6c0a3879125ce1fe4adf40b389d65022044c08901760cf405982b112f102ce04480b302be)) (q (ReplayFast.packedGroup 6 0x1702381c67d0e05188e1e683d109a61a14a80934887cf0fac311872326aa5e3c33e83e725851fc637a88730a491f5e3e6949e8e9305143c887d72aee2f5c2ce80f7141a295c3a497728fa305143e847ed82de23c223ac39b08e914261e683d12b4a15f428447e19dc22a2a3ebc3cd07a60f442be80a310c61fac43395a508fa134c53147d3a94a11f23e8c3d307a215f405194a68f97245c18a8a8a8f8f0f4c1e787530a5105b60a383d307a2154c400816a82cb059405f816d1c2e1ffc3a688e9288a138c20187c1a6a257b23dfc1052ee514be2d1852e8f7301a401147b786f6567a3d9d65502d60e8c53747b1a9e223fc37395368f5f1d7c98a40d3828e0f4c1e8855310021fd40b680d302a91eb62bf857b1225129e34284a682cb100c0b247a38ed221ec400871c8f1b05bc48b476987a60f3c08985248e6f01e419281428e3708841aa82a5047e48dc02180228bc30ee40e082670bc20d94189957080af15ec02b471987165ad200dc0e70b1a0524201801a8e03039c2d4858d029213d429b931500371034002947908d211ac00d46f587a20f4c41a467589be4c7a316c3b92a79188e2c494e9244603dc46e95b527dd17de33384eb08b917ce1d98f2b2a8207041b2874d2d9e099a28fc57500ad077e1db838f0b1e077a28dc51f0a36442a2f3c1a51a51171e023968a8acb136cab6454fa216445428d910e83df19d4b2d4197857256c40cb401f8bee07bc326401b8036007a2a0c01b0e0114ae00d85e683bf006c0ef422d803608b20c6c01b031912d600d854e890f006c31644798036150223ac01b0ac900de00d8036813f006c04f40e9803603a2000c01b00010a8e00d82a288e7006c29542db80360b6a171c01b05c5113e00d871a81f7006c07d43fb8036121a1f4c01b08f10f7600d8474878f006c23943738036113a182c01b07f50bf600d83e885eb006c1b942eb80360f72160c01b05810b7e00d8304857b006c17e42b380360bd214bc01b05d509ce00d82de84b7006c15e423380360aca0f8c01b052d07a600d81f083bb006c0f441d980360772011c01b004506f62f9872b25da06f2044c7190f5d006e0ec80890036171a044c25b133e24b4044898906f6006c4bc828b133609cc4be823313460f1c02f84b48113022400dc22b003514e608881b5220d12d61dc8984894b168c78b436d8b320b421b5c59b05a10d5e36a95a68453238490b85a1045205aa168c4db05a10c3e08596228453541479d4177833e4b1a00fc4870e0100560c48178801b05dc36c80e70b52003400a84f504d2007c9c086f329dd007e134876707724cb413594b1072a0d5c1b5836d003d039e27a85a90816039a00fc2292d0e0f5c243865f0f0d005627a80150ece4c54002801e802b05dc36c85a9002a007c1b1836d04cd007e00f81898b021d6a00fc00d0192032c0b984f50b5205242c68701052e51e4468850f08d214dc0738894802b13d49c080e728f5003636c84f50b52007c00a800d03125924187826906c20d8c1da811d265a14e425a929926c50bee0e180cb04d105de33486d902ee0cf438582ef89ce05e20bbc6d90cd21c1433486f50db21d64b6484a505de1764311878b09ce19f4012826903861d9c3b185a90e6e05dc2c6966085df13d49e6957905dd05de306824b05f60ed40bb473789ea16a429a926b098a57e42878469112a5d4a252c6690dea1b6427a85a92d521764385867d0c46139c25280250ae21c4e2c681728e03163414b921c8deb19a427a85a90dea1e64ad684690cfa00942b88789067a4a6237ac5a9265a13d429b840d0dea1b6400f800d061e047237ac4f50b5214dc2058669090e1e02379d3812d711aa6a7e95310f811a9638586750e190c0e9cd867d116500f610b803d04250bfe18182ff06e119ae152952e889701d422546478c2e06b2305c64f1ed5179e2c5873d0f561a7434887af0f020d5432b92f103b9176606396728b774a643ad404f8f0a013c3c542f387365d3207ac2f905e603d227fc78d09fd15be1bc883d107e485c3e685bb0256054a2b0d0e3024e405a25ec5af28690c3e1dc830e895f15843e940b38b1202ca13dc37504f512b621186f4872b0d741ca447786325b02225c00328c909fe2c5827e87ff0e2cb1d43f9801612ba1f1c3b30895048e020812287ab0cbc45743c58b1e1aa2125c35f04950efe0608b268377182c0dd43bb80063b521ccc0031be10dce05683e286230e4ca5a430fac9211da177c5a907fd0b8e1fd84ac85ab1814b5042c1865e0c4215dc3b32ca50ac61d482c084970db41ea423b87d64fb20fcc5af03f205e2116c38f076e077a0fcd6b3014d07de27a83e083bf077c95a418da7321b9c177830e82bf16bcae740a78aee2d840538c550762057c62397470a9a152c08985451dc21fec90b87d9111614942dc83f9098e135c26d8c3718a2199c1f58452814f15dc0af8c470a9a16bc2a280a702f1062e1db826c82bf15dc5b0857915ee0524ba3815f18aa061eaae834e82bf15dc2bc8af702921014ba3410989f2143a05dc2211961029e5b083b704da311c08980a7296e307a053c3b704da311c1d48ef30e9a1bba013c8d90b69006e3e380a70176096c1c5973f0316061c11e80270162006c25e867d004a04240c48015003e05bc08e96eb03ee06345238a33146e0ebc0af418d8312) (q (ReplayFast.packedGroup 6 0x11ac0f8811b081a53ba253c3331e4a193a059c64f08c613843cb80050166096c1f5865888f7164c90e422d8b2608b211dc14d031a034caab823b08ca129c23d8aa70316297223dc78f0aee11ec1a6895a894f2ac40c58a6888f71d7c38044658782077a1e2c3fb08ce150211dc14d2aae2b644ba80d304762b221a6c3d307a2051c2cd943e829b063448b80d312320d342ba85771226248c3c9814c869b034c48c834d0b321e441e983d1287e051c478423b8b3608ea1a6c929069a034c0bd434d831a062c48b430b81a615dc2bd8a908477051c1e883d30f1e15dc41a888d0bd506f61e983d1028e50fa0c6c18d022623c4232818d037a077e0698178837b0454089810b0b2e0f341e8838d128616340ef93fd02c224fc07b823b12aa15d426881bd0b6a0294446834d126a21a40f882232ace11ea11dc58d071a077c0b080f727fa24fc1e683cf047616e4448834d10c207c4a268467276a253a11dc4c709ae08ec4a741df8782165c04e81bd12aa02c405580af126a0c2c26381df09b6135c4b78969129e0e14b058463298e175c4ba430b87660f4c1e785b9050a222c49788710662148c3a6830b061a0a940e38022869b0f4c1e7888b111e21c43f485230e6e1d3449783312aa106f61e683d10aea13440de41df92aa252442084db12d1063623283cf07a6165c29287d9111e16d42bb81df031a555c4b741df91e206361e783d30b2e149443d880110ee21840a3881502d64da4b2a834d0fe215cc2ba8577031a24a44858913124616b40ef418d82d60eb4b2a8169031a1eccb598ad8831b02fc1e683cf031a513411689fd153a2a0c2d6925e845b16b4116418d94d228b44ee8a5307360f140c6446581a6119456480d312c2034c2cf876910f620049eb812513dd1196069859d0f46258221dc27d13dd0d5e2ce83ab0ea604543e38319053620b20dec95d08f9034e06981bd0e7611942538a4d14ae29bc2a389490b3e044c3b4887710f62184400843b02d2133426c80bf14a60d5c53144a788ca034c39d83d3079e05bc2538ab7150e25d42cf81130a8e149443b887b10c2200421d816927ae133426c80bf14062a8c56985a526d5129e0ee80d30e76129c4ad894f0fda25bc2a3857f2c1625a426c85f10876255415b885c894f030c3a681dd01a61cec1e984a7156220c40898ef3075a04944fe44a7a572034c253960b0dce2aac14089e8894f030c3a6859f0f1e051c1e983cf07a2044c294887310f620d4400857f0f61119606981bd0e760f4c1e78465149a295c2ce89490762044c2a388191dc1119623287ed0762154c23284a701a61cec089816b0ff61f643b4816f1049154e23280d30f19129e069859d0b42256a232c4652d66053c2538ef70f59129e0a284a70aa63bdc4aa45538f22034c1e983d10b420ec441a87f91dee1f82253c1450f220f4c1e884a70b3a20d42a987f90fea1c74a4f896e88cb1e4406981bd0e76293452b859d1dee119452944a78f22034c39d8a770b9a256a232c4cd094d05f69b9937f02f90d16206808481a706f4069834514de160473384e7024a298c14089dc868b06f439d80d3149a119452984cd01a606f42328a530f221d244858949028e16842c381bd0eb6555c531834514d11d260de83cd07a215f42f880a314d211f42c2886f0fea1d6c3a445cd899a1684253c57d0fa1119639d80d30b06001441b4345879a0f4c1e8857b109d034e0b785cd0b46034c2538859068a247c27386fe868b15f42f8857d079a0f4c1e880a308fa21bc43587f51c6e0d14232896f0b422b62232c1dd08c9129e06985cd0fa6129c1e983d10afa0f34051847d10d621bc3fa8e37068a2f5c0c588130b425acc4b7481390262b623e9c0d30b9a1fb442b87d32d66248a3e9c147079a0f4c1e8878f0af611ec43388630b42062c49440d3898e17342d1873b09a61f4c2be84cd14fe582c2e08585099a253c5418a872a3216841d8838701a51f4e266890e8fa30f341e983d1028a028c3e944658b0a3e042e0867d08ca1e4442f87d109ce247a42fc5a109ce25a2232c3cd07a224a4569857d29ce11ec23289ce90b31cec42c84cd2c1629fa42cc1dd08da1eb4b058acf123e17c61e683d10be117362d1873b02de3bdc539891312aa01ec2e6818b09ea5acc5518a9d0f5a1e442d083b11ec605b43f5812b2679188e1c0862290af19f43428f811245213e34294d28f5b1eb4491857d15391fc61e983cf0fe105360a6864e908f168c996483788c637fca3c414d829605341e683cf1ebe3d0c20683f5004520c655885471505209648b8547121d20669588524837b06240de473d8e7a17ba40bc7670e0117361e683cf0b9906f614a81bc8c7f00142b841bd837a3bdc54b41bd852a06f431f812504fa27da31fc4e70dfe18fa36ac3f723d118fe0de873b0a13169c36a925d09ce3b942e095ab0c7e55120dec509037a1604236873b0b82157c39e87ab2f164e84288450989ce1cec14a8a7f037a1424aab891e8b9b41248dd93f523a906f62c082950e761d6c2e683cd07a60f3c1e88a7f15a625a45678791074a051c2d0857b06f605b441b887d102e23a446e885f02620c9c09683231e761e940de843c8a131334284443b879a0f3c03d843a902f051c1e983d10af654e43db48158b3e1da49589762894f0f341e884a6902702f4513480f8b0a) (ReplayFast.packedGroup 6 0x1496a3595bf1999148e0b980a707b615dc2cc8b85075e59145e2851f09a2222c44692ab11c2486c35e87bb0e9a12d413c8b5a896b0cf433487050f0619f439192d4894f0e34b6343db97a633fca3592171116147cb228dbc85cf066c919815903b5029e0538ca502e60e3417382852d7a310a173cca504ea33ea053c599014e05cc29184a70aee12d41ed82d10a4a14a46b682e706325ddc4458d370a92147c6d493451b7514a6a9d8c45064a3cfc69b4525870a16641688577076a14946b6811105d25ddc32988d30a92134407086031b5236ec9f296fa8a4b1664168953b050a31121edc599194e136c2db888b242e56fc1ed8c7a8a4732a41468dd0896b166411784a7096a0b4413a8cfc896b3184ae48ca6894f2dc41688bd0845f2f4c67f95c91ba1029e0b980a7045e0c4c328422f871a5b1c18984b50a46129c33481112d024c5a053c173071a1494b6384612d7a04843c88529028e0ec42a982851832311c60680a72b7e0e1414d87f90ffe0d4490d822f0f4d154e63d8ca917da04442bb80792b32194c80086bd098e0d1c045452996e20a145ad452582e60e34b638121094e12d40889117067a148e2918c61050a2ff2291c27504f22fb225acb7104ea2e12253cc7b04ea333223ec07d2ec20f8a232c2b30e3507462c981d085fb16b417e443dab864b0217ec7c50eae0bf221dc39103360a7c3b943fd87fa4b1a202c389053e3cbc1e843ed853e0cb4ab843e78d4656ca1edc3332d050f4e07e926287a31fe44728f3b2caa1d34085807c879f0de4adb40d789ba0f9a069c0d7029e034c0b943cd8e8658fa1abc3fb0f06197cb4481d8869f14ac34e869106971d8c3ac81d8861713d4b7a414d88c64ed20a1c40308c61374af540d7829a034c4b08143029a034c1a58ac3123216340a4846514ba0e340d2830b01ae0d3c55340d7829a034c2328a5d1232050c0d2835715920ec41a58ac3071a0c2c2318a1b0702035c2a38ee114f61fe499b84dd298e486ca9943c5835e15c20a1c14d01a624640ac814286af582c127414381a6053412780d3029a050c52e834b15862464082838d0b1a25841858a1b0702035c23183572c16591427089ef159226fc9f692c3043a142c53d83db0a8e0a6c5538a39066632ba185c1470f1e034c1e983d115220c2c1e689ef078a582c56485a10caa51aa1e2c0d3078a286a1e6c30b01a62a4450d8357078b188c55e435781a6582c0068ac9154e5b1c1ab8a388287034c0a68143074625820a1c0d3029a25840a680d3079a2a4448c81051436050c55e815704f620f455388e109ea0f3c4f783c52dea2b221e2c4f50b1a05243ca875f0d7216ac9dc853700e615c436e86e307890f3e069814d12320524a9384051591050e069814d12320f3454881051436055c13d883f154e0f3c4df8143001a27ba0a1c147029a034c1a58ac30f1e2464973829b02850f3e069814d2c8a24621e6c14d01a60d2c5618919079a1a344df83970cfa48dc21d43cd829a034c1a58ac30af6034c0a68919020a286c1a58ac3069b1b6cb61434b81a60534aab891884ff1374a6340dd89ea03742319263096a4b0a0a6c14d01ae15242a2890f122e13d413f87af125109fe0a688f1029a035c2a289170a925574487423baaca4b620efc4030f7a1eec35e874d0f8106f605580af00450636303860505e505360a680d7031a555c56c85490a8a2a0c3768ab0831b053406b818d2d66077a0c6c96f00361514558401b89ea1c0400d955b2ebd05360a680d7031a15242a28975129e1bb44ad418d8b361e3c2bb81470dea1fe41e883d310c6222c06985b702f2189c26d8545031a280c569800d156d0636b05812513ed053606b8545029a16642bb878f079a0f4c1e783d112b6051c1d88863106a216c44588e50ff216dc3de8e21098e1af405f9439289a015c53b8a8b08c61f2a0a6c0d70a9216642bb878f07a60f440a685b71116218c0a384f5129e16642bb85b7111623841e883d30f1e218c1a587470f7505b6b25845307da0c120a6c4c7029a1344539955d12a9053627a81490d89035e0c6823b01ae05340b685770b321e441e983d1069a50fc1a58edd0e9a15dc2da889110c20f341e7944d0bd2253a0b6c79112b615dc1a6414d8476035c0c6814d1562256c0b68a8b079a0f3c0de8aab09b616e44488861289a29dc26e83eb236506f60698187908205e20b6c7910aea0d320a6c23b01ae16643c8814d02da061c54e8575037a25ba0c3c149030e25ba0b6d5570299035e11d814d031a034c55380d301ae3c1c50d83190287205c51c40d783be050c0698961076216843c881490b1a035c51c811102da09fc561834f0615035e069814312c20ec42d081470f220f4c1e880d708fa218c37a816d10b61fe4085812728d627bca9d85a9132e10f4ae08a7a887b034c1e683cf087a19240068abc88fb1634aba80d30b1a0e340b084f5029201142888613069e0c2c1fb8ac30f2651e423493150eea07a21a7d4dd069d035e06981430b1a25840a484a701ae0c2c561879308f61cd43a2947908d207643ba840b26a1050e06989610b42052407b81051436068451c852301af051c3c885a10dea1fe471083d107a6218c3f3814310ce034c1e684a7019e035c23e8a908a47034c07b89610b42041450d81a1147216340a484a706162b0c3c985a928f2)))) (q (q (ReplayFast.packedGroup 6 0x54422ebc4d72ad914e6a30849c878757f4a4f43478b361f7c3134155814e3bdc0aa43438d4e583a174c6d909ce14c20edc19b03b508be36c84e70e12081438541558a72029c0aa8d9517a60a54144827d051e37446548cff188e1dac6ea96d9068e35bc09083750786044469c833b222d055629c8dbd014e2f4c2eb8dd5045e0ed40b78b43014615f40aa8ca90706556414287eb188e0ba4a9d8d6e82ab0ed411095d107fe49d40d983130fd6055493083431a7220a42208d6e845f2f4c67f822f28d609e43ff8c4711d2139ca9286bd0a61175e09283b70a7233fc14095631ba115ce2f888d08a73060c2b98539024a17ac2fb837b052a0a2414785d716e22fb436c85e08bef0dec1448c7b00be2dc22f5c2891955173e3cb92968ae7060c0538539024a15cc1e085ba8ae70dec14a828f1ba62f44622805f2db235b2069c0d30b9d1576069887e8aab034c44c4539814e06242ae818287b7027474a418387b6060c2f54523825647f20c1c0a71dee060a102c67d004a18141c583ff04424bec0f38695040a18dca3d81d90f2e09420c1c1830312029a269c70b0cae520a0f0c38b2d8d0616342960283070784269855503060494291418381a60e1c0a2878f247a0ec42b987eb0fea1f6c90b88e111be56fc79d95252446384c31286710bf21c443aa88c726a6060c0c2835089a707842fb84d30aaa51acae487f90fae36ea269c1e109a6029a291cdd3247e36fa269c4d301860b742aa85a52a36148c05c86031b764cac64d45238b4a17dc2aa80c32a365b9c16e86a90a46358429c8c3a8a4748fc2914603a47e028c6b6811120e117de67e923f19e115565e8923f178907860538ef7014e155459c84e70bee2c5c36c84ef0a622cbc04581e08bef2b9cb058b450b420ec4a3587ff11d21ef435e82790a622bd22aac0a71dee2d0459c8ae70c0617dc2aa8b448c072d041468b048bef572458b83b5044249d44699349070211845904555824a15522f5c17107b7029c0b783da89a7374c1408d00899f38843fe80e287b7029c0c480a70bd60f6c6c984df0bee118c5d981251b2e133c46984d309b23604961934502b2347c99b8723259517de33e8687272e321a269c1251b2e137c26984630b4a161c0a480050ae217dc1468c868bef02c4394850324f117c6a1c84f905d50f6e6c980a70bd62ecc2f883da89a72ecc149828d184e321c33696d90242353408895990de244921edc1251b2e362c34284d30af62ecc149828d184e321c1ed96d911a604846a693490f4204441c08723224e347c19d949a8be304946cb8d8b0d0a15ec2718293051a309c64383db103e234c9a487a107021c8c68f810503465c122f5cd930502336a2f4c3eb0bed175e1448ca68abb0a5413e8cfc88ff1a3405288db11ba21ac441855d08fd0bc61d382f08b9b02c40a64573a676527c64d455585022c5a2a9c381089114a6445888d11c2486c3de87a70d7a1c0a292c7cd24363cbc74f95851c25145612b80e2814f029c0bc4499863a5162202c0d3070a0ec42bb85b72556222c44688e124363cecbb387a70e2218942fc868111350f6e90b88e12b7e1acc0e08d4c868f017c6b796d9051e311a181c29f1e5d0a0e1958404819b02c492640a7819a093c06680a72c16373a066c0a702e60d1c06683db093204942cd85771ba6136c16885b71956222c90b92c11ae20a0c1498c488507088426d859b06623b64b1e80bf1a760a0c1c08685060636fa24cc12517a90f6e0928dd4819b0d1c053817307b6126428a838d2dfe15dcb63852309b60c6c0668ccc8a4733f413c8c448a2b340418d8dd289332e141408bd087b733fc1408dd0868f05cc1c680a707b60d1c24c960b0b36051c3c783b50a2a312403c84a71ae20ea408892c1063e1fec3ff87e9105605042a48dad08c2199c69d838105360ac41a882ed0e9a086c0d9878104ce1cfc39882968a2b0ed41c696b489332f54b0896df2d8e54fc2aa855f1c5a1b5c1da875d0eae1df4a41824b2af21c121edc0a702e60f6c24c85230b3615dc3139217111616dc28a84d12c1659146df4515871a1454291d60b1a01145628a960b04f2312228ad6df04ea32aa24cd60b17a90f6e0538347ac163752053c1731bce029c1a38dcd049e069469a8381179e0e341ed8cfb04420ed405d8db90af649d446987a50f4e1c8c33e96c70e3216349268957047e05641b894612d4a14521edc1a51a6a0e045e783b10f220e34a358bcf028e5b1c6b594ab06320a6c6e14347814e05cc1a383db04420ed424c852524ea222c2914525844216645e8852309b6223490d8525070211845ca4525a6920c0c5e2449984422f4c6e8927509b6222c28f85b91b7a15240588463276a36aa1edc22f0aee0f6c291888b242e149429183b306661262291c5770b32015c2db84c709b6135c6dd86451b5112662cc888b111a485ca66921b28d60d9414f8cfd197e136c1c08303269233c21edcb85059a2f421a3c599014e05cc1c683db04420ed405d85230aee126493a888b00ae16dc26384d70db20d1c6cf44998aee0ed41108bc500ae1344446921b2d8e2e9424c86bd08c21c64a418b950cae0e04a7987048a4702ec1da822117a636f493a888b0a3d0f6e053817307b6148c2bb8599094e149490b87ff111623a402b85b72a4a131c26b86bd0e121c2c35386671b3d) (ReplayFast.packedGroup 6 0x2840a68057284e062c0ef8dc919462cfc995847e83bf05341668275193d028602b94272c1602840ef834e8143028402b847b0a92006c1f78bb888f71a04aea434f90362f32050d4272c16053402b80a108f609d41a745cb8116172a1a7c34f194102860a680b919462cfc0ef80a1212911eea138057075e09d42cc814d16060fbc64884d70a925dc476d87f30e461d3423d8c6e90cf5acc6e34551831611fa28fd6b32e1111feb598dca83bf15241f78da480af13440af805703be11fc052851f051a342228fc5750aa111fe0ef8057029a057ca138c6518ce48fc57c818b18d216642a98f0718ad077e02b815f0aea509c0ef834704ea062c0a68b7884532dd491f8adc83bf05342ba859904e216dc446921b068e21aa02bc14d02be15d4a1381df0316015c686886708fe31a202bd42702be05340ef85990a3e222c44692172436015ca88956d16360a141c68c032d76334c9608b8a80af147c445859900ae0e345b2921725820ec41148c5880af2be402b8c6683bf0534a13818b10e6077c1f782752ea9077e2ba8873068e05342cc83af0a3e222c47081df04ea5c8a439c5b9111a486c3e69427031605340af8575068e21bcaea874d04ea2ddca4f870115b908a61d983332d6a08a2438c0a52e4921be5f0951116f121ae5ee951116e9219e686951118d1213e2cd85752582213c2a98cb890c715245c048618a922f0a42fcf2f15d90c3ebbb8cd2845308a4701830e8d1318f4a65458b8d0a1a245bb447b86721e120f4c793106e11ac2c58149102a102c20681e908f521761df8f4f18fd0c3e47092170b525254b2a830f1e75216e2cc85b71116485c2d494951b425954187c567061d21665ba8f4f15d1215e13a82811969213e5c4977719a10a460948290835b0e5c0d6409b83ea026a0c2c57b030915be2bc856e835f159c0d74837829258923c6c37f0f191ace2b186b283071e6c0c142e587560b921cfc3a3073d20c60a686488887110c9fa482d80c64dd234fc2211db1112e71d844a8c3716a434f45df870e186a2acc5a92cc10bd61d185de835f15640d7423984720bd2172c11505c9027e1c8809e87430e841d283a3171908ee47287f91e765494b2a8e210e9a1af408580bf047520a607c934687df13d42d4840309ca199c98a964b08a60fbc1a58305241911ee0f8847a8aa317aca88868d0aa25342028c31d00a10d3e1a787aa82f7555c0bd48259b1a0a34642481d852a09f41448c649033084ca348216804308840104465804a1194aaf41d5a4b60754baf48179e0e05ca35fc6bf1015075692d81d4902b1e64b2342e787160b9c0b948138c4a0564a97476d8eda5b6a3e9d27d1e9608fa0d6c729016206b23d8c2212bde08843d887d28a1f16241f9850e839f073ca7e86370e09203682b80db1fb90b9e19b977f05cd20061d985ce8ffb4a94ba242a789f6502a010c1c9054e00841b840378ef2072401b404384420e2c0214401804a1004232c67d1ea50a9e15381cb08c91fc65e697771ad119865fa834716a117f685c80d520290c1e27a85fd010a019403494ee85c7198418382a705c519ae3128159023304643354043a49a010c11f47ed8c6e19ba3f0d68f04851f7e81b80db211505fe3cb86ad12ad041e083901f02fe46523ecc06d00c6085a0a6c14d28411f5e110838b29ee49323e9d45104791c7e2e8942c8ad715ac38f47d1829620323e5d3b10ae11f1e0cd94af24650536a1396b30299143619e9700829b053428686db8b52199c27284030e161c34b2586d1056514360a69645284e0e2c36d83cb06be0d8c0a484f50b1a039ca3c8469035e0fec0ac850d24fa08f236dc14d000a59142d481490b1a1c0436d94790efa1c14251870c8f674c04035840d0a79191e600834716bd06b611e877b035905360a686468f6357bc9ba477b8486184411e46478b520524a13838b0c8e0f2c1b184f50b1a1c042b885d908d20d2a323c5a90292509c19e84f50b1a1c049ce877b0a1a144432394768f5f072408d937c8e3f15a438f83708f5b15b4af680048137008c312809a8e0715dc2ba8cf687c32e345c58b7b17121c0c5c1434587c20d14baf47a389b6134467a46618cc25bba161d24505851e3614d80f92bc91e0e21c842d20451dce27a94288ed31c2c384865705651d063a0865f0f151d8e27a853700e64cb23aec29504fa0a3c600439f874a0e7c5d6475797922e0c1668bcc89771994b7743f188c6138425d404380864bd20b6c3f108a5050e27085a90806199c0b681428eab052cb1746e98f2a08843744749825246523a3c2430482011c0fa474580d649aa39ac29504fa2e22369c7230da51c6e2ab94808e0716642a946ad8d5a1a6c0ec4539a9ea14e237ac46703e11bb6b45946108b1053605881490299198e09791828cb7196c33181d88dc7465488b812f203d1b6e27a83e927391b5ea3094850a191b161f08004829b193c0a680048d6715a429b46ab84421a62354c1d90d4713ec3904699872e5712312c0a90c491a063a687008ce301a4b6a41b5836a0bb20efc4e503bd196615282ea8cab5acc3224653825244b2324c6452d66055222ac3eb08a919160aa955702e118960568022878f1d5c1e343d389f20f4a311c0790c070c940a045f78d561a640ec42df8bb20b7a02bd49f24a6015a069c81d01a517ae2bb85b724a2)) (q (ReplayFast.packedGroup 6 0x6c324854505e20fbc445888d11c2486c793801b17622f2c5d1846103c22e0c5b795d52ece1d34391807d07c65d8445844d1806e006c32483ef17260bc444588e11e4e0fbc5d183ef09a22ec45b7838d07660cccb5a8b59064a06448a1807928ad13460f08bb0853b1e441d795d510721d3c3a8829c86070cbc18143d58a0e1c3c34483d4896b04540898b9e86af1d84283832f06ad11fe089831f0d2d11263ff88e92c850d063a1878a861f1af431642f18b2e192a116c11505e100de2d78179006e16bc116830f09a200dc2ba801b02aa165c2a285b3111a486c25a85d3068221ac2c591fe868315d42a284d10b2e16cc446921b1116485c9eb891b0682049423f828d0892319a187c037061e154e2d7822d845a05ca295c1d102e50c3e01b8125006e0edc41894212c165b9c4e385750a8a13442cb85b3111e1fa401b830f0a562d8413894b7175514ae2ba854509a2165c2d9888f0fd2223490d94b70a5657dc3308271171d14ae2a285970b66223c3f480c104e2191a187c5750a8a13442cb85b31116485c9eb94b7109e0c3a293c27116f906d61d381b48a3f0c7c88b44b5ac1600da1abc6cf0d920d5a1d0c3a102ad0a7614e855c87f3066c94243e1851a323a166c28d191900dea1380372842006c324838d059a13442ba85450b2e16cc446921b2d6615142cb857510de5ddcb6385ec85cf044c0a042cd803615d432485970a8a16d444787e90b5e078409083e1138e1184173839d059a246c1388bac87c307842cb85450b6a223c3f483f907c21c6419e839d12362e745d681150632445a1fcc07904e22eb468c81130c0506d618f81b487c32d8cbbb8c20859b30141488b6284e3045402b4037a8425acc01b42438ea6149a0d3c28d16ed00de2ba801b0c920fbc2cc85450b6a222c4708f2709a200dc2b783b3071a0cccb5a963b0bd60a1413c8b6480b301f41f1801d00e24c1cb144037803619242ba85990a8a16d444588e11e4e0fbc25a81a708c200dc0608bab0aa62e3a01bc461044215d400d864907de0e340a4880104862e6c5ee827107ba0e34110877b02b20ccc1da8149103e1cfc02c803684e35b5c1498b60848715d42cc801b0c9215142da888d2436222c47083ef04864d242a983410f7a1af4b6b829316a1090e11083b5071a05245cc8381103e1e9c33e8957006f00dc32c8370834f12d4268801b0c9215d42cc85450b6a222c4708f2707de069c060827116f9069e00d8649096a13442ba85990a8a16d4446921b07de0e340a483b30666090c5c48b8b07c21a1414f87a12b06069c391827307f201f41f18071023d090e2cc801b0c9215142da888b11c20fbc1d782cd2baa1ef43a68f3f17ba0ccc2da88910fca223490d838d17320e043d287a70e4609e433e86470e5e090c28f8bbe896b006c32485750b3215142da888b11c23c9c1f7838d03c22eac25a83b52d7a2d4c3d88079209112d62cc85b5111a486c44588e116fa0ebcaea87bd0e9a1af425a827916a5090e2c68161048603f43a381c727a5010e97d81e70086072c2fb451f813a01ec28a447f98ca5444684447b999a4b045c243ef8762246a1b7c7ab0a561a74348827285230eb448d423b85820dbc28f40a18746126200dc5af003605e2013c3790af2166c1d183ef0b6a009c148956080af01e418f81408037006c0c5814d0142015c5e68dc91946166c168847e8037053405080570b3208ec00d8b6f05a25acc5e5401b8036508211dcbc90036053464f859908f62cec2c9823b2ad9164eaac8c9e8477131c3e6823a8aa3176c2dc45338a6a1e021cac3310be50bce07383fa84974c7438d4233866e58ea114d5ad03b107a694d96c6831b2dd43468bdc80af015c2d78169831605e202bc4d102d202840a6805716f20a345ef4057829a015c0c6828d052a2daa0c6cbb505122dd202bc057029a15d42cc85b7111a486c3e6818d051a015c0a685750b3216dc44687cd243606341da81e90a662ddc2a982291e0e2d9a0f4c14d05262d320c6c86b10b22dd41cd82852d7a2d7a0b4c4d1014216bc0c6817900ae05342ba859b0b6e223490d87cd04663d3c1429511051a222c90b81e9169237740b48c52846705342ba859b0b6e0ed44459217258232d4640876706660a4c1ca8bf2831b50842ba855082d316a42c9879302920ed419881c1072a1db43ba823302d2092cb8693bb0d6a0634308821284971dd40e08ed904d25aac1259385023614d43078453103105a61ca81c105e602fc258816904ce042cb5342f3838216a413496ab09464ab2119c2f32b5a08cc0ec818d2d450e560e095410612042c41783948bd72d842f58b4c8d030ee496f45ed9afa17ac640456f96d217ac5d545518d023682010c0030041147e197809e87df0de41f7856f2b3e1fac09885ec87df48441bc856f026e567a0f4c88b111a485c3e692c110b902860068057a84e028402b96b30e05015e02b80a1284e07a40c58cf883d3015c05083ef0f4633d40a68c5f0f6a1664168956d19ee2c543ab81e910b50fbe02b80a1284e0fbcb058cf887df015c050859907de006c5c143ef80ae05340508c5f162a55b41f79508814302842bb8057284e154423d801b0a3d11eeb598b3c83bf555c6e540a180ae509c05081df0316372426d834717990d3e26d86f90119077e0ef80a100ae1ed400d875683bf) (q (ReplayFast.packedGroup 6 0x1620a1cb5f02862d321a4c29706ad096e2c497812f1e125c27b825a86235cf42ba86f7095a19fa181c41f23a10b1e8238ffd0a4240ba15ec28917e10a66b988abe84671d2c16383d6843b46e42909118827f0e2411941018baa17443bb40e593f23ff206ec3030a8a509c00780dd01ca0ecc09f82d681cb151408983ad05221534779874d0af215dc1f183830dde132c5948243169503761f19427001e0c0c19c83890a3216bc072829f01ba5aec23d81730b220404188962908fa0af472240dda96e0a7c1f18383067215141c4851905ae3cfc23e80dd0e9a0bc41a495d510be2232072c3e3284e003c1818383067215141c485190b5e048426883e707aa11ec265821d15c22da40728bac843b15dc1788883111a1e3c1d38243022a2de45768ecd043a0e14797829906a1132e19c930288f7271c1af8cb102e50f561f3857705e2223490d854507120f5435f808d16f24d342928aec87cf2eac1218be087bf2ea40468b6887ab2ea41218bde843319b410c413f81ee0eb42cb85190522044c2a6813f1de60c4c3a694972ec24a4201bc46d006d0c0e181864887a3096c72243cd8b5e379c14e43578e121c2c32b825a86070c0ca10401b853a006a1a4cbdd0d7e2f82181c6610035050e0468b6081bb15dc2bc8aea80fb136c1a3402790820f7a007c027001e2dec1f1807d19862104662857701ba32fc1f7864e81bb003c013818b198e0f8c03e8cc3108233145bd859b13a6053462b840509ae050c65e407d801e2dec06e8cbf0a8a01f4662857707de5ddc66394b719710376007807d198a003c5bd859b029a0b4462b407dad66009e0078b7b19760e8c1f18027161e01f41a48cc50aee246c007861080fb003c65d82951985003ea13807d067216bc1f183e701ba0c0c1ab83cd001e0f442a280a687a315dc2cd85b52eee222c3019217199a1c7466a400f9a1a2c6c0078cff111618aa1e6c35701ba0f8c1e0862d030615dc48d839d138d0d5e2d788168607509cb05807c81bb0f8c03e83e707122e2c2bb8303171a166406e8f07170a090c79f8b7c86070ce41c483b703160d5cb5a8b8516fa04845a781150a3d01f61f1838307aa11ec03e86890a92151419c83e3070601f426a859b071216bc41880a70cf6177c1e683d10606132a2efc5490d8e1fe43a185890bbe58fc5894689867213542bb859b0b6a5ddc3018cd50d120fbc4184603911a222c19c838907660a7c18194cd163913562cd8d091a1a2c6c1d8800f0af2246c4458cff0b6e1354aae8cec80fb0f8c1c185af0c5a01f42a2860280fb15dcbbb934d0b3615dc2da888b242e19ec1d88edd2caa1d34085807d19a20b4462c462d87060ce4686800f111618b47838cfe801f485c3638cd30766003a23dc3d5171a16641f18383171615dc1c4868b01bb2b7c2c4847b05e216d42db8b8510c6131c06e447b8b32222c44692170606177c23d824316f91a2e2cc838317162e24168934d16c90f562d783d502e51a262bb859b2eee16d43448c5919a24dc444643d58d1615dc1f1838307aa062c1e081830a8a0bc4bbb888d243652dc668808d269a3162345c3e307060f540c5838319fe18b444592170a4f1b1ca5b8cd287ab062c5c48b8b170a15dc2a282f1111a223c90d87e9011a2d94b738b4f07aa149a344cadf1636277c588467b98d2342c1688d0c8cc3052414e416382c6214a327d60b198d163e1c596ba89972c7458c8af906da2c6a13fc46304fd00f6109803d2e050e0e2c7957e853b193c002815389ba037606e81f681cb0ebc3c8821d070615e40a28efb29f657540dc888b111a225c36087530d1620cc3e684cb053a03940a940ff89f203fc9ca4659ac8a0f8a325cb0d1e4e2bf2323c723109518e678386448c5b16543158ced268a2c6a308c8310512315a1e6c3cd199516562a485948c073c1c053424d828e04446e1816704a60934a8b45ed8bda17de2fb87830bb517de2138433086a409a2f9d0392e2a108481645eda19a40da24fc04907ed047e039811e893718e40ec44678cba07621fac49f09360fd42338022899319940cf821888cb0dec0c2886d2691112632f8296871f139c155c6d90ed107ae224936883cf197c350870c81130c143b44087833648cc3e384c9010d010e01a8f810c1a0e3c2c28793076a08841ff846503d602240b782c70bee0f740f38043038a0aac00596d10fad17ae25093628bb746bc8f1842f2071164e25582688aeb5cf437b867a8adf05241cb86e88abb5954283c10b108d0fe61c883f889a30edc4e343e3803619242a283e3006e048424c912c832f18040cb4499822a044c5d143e3a96e077a1efd60b03bd090e2a2859907561d4c121854d1db9077e01b83df28420f8c2bb81de87bf057c01b83e30aee1534a1083df1795090e793811504850f7e00d80371b7a1514089871d0762485c779883d0ea6359c79f8d3307be12646c74057ab8e015a24cc0371a66006c6de8545071a2f2c089871d0ff61fa4415862305ca3104b5d8d6687c75084aab803700360f8c24c8dbf05e2222c90b9763179912661f1942109a200dc00d84990a8a0fbc40387531e7e2e8a24cc3a50b3236f45e2837b09323cfc6b044d1806e006c32483ef05e22e4c44b87dd07bd0f8e01b83e31b2250841c6801b006e36fc2a28bcd0fe20a44199963b19f10f8ea1084d1006e) (ReplayFast.packedGroup 6 0x35e013814d094e035a06ec0b30c9101f60a6942700fa136cb598ddc80fb053403e96b301af35f45f0829b063205340ef85910d8e1fe490b8821111616542dc8db70a8a0fac41886492aea32dcb1f80f706fa0afa03ec14d2dee3774007814d03be011c1468cb6808f0ee41cb81490442173c39480b1047a1dec00180470fa209aa027c3970292013a010c2210772173c14b8020809f043436c802184420ee42e7924303960084159823e806f16a4abd80cb07e213842c884630f5a1d542058571037a13ec1e8401bad662cd2007c14d003603740078b8d0b3201f45c581df006e2b7c27f883116ca035c2eb8b80806f037400d814d00fa2e2c00781df070215dc01b83731702218c2ca807b111a225c90d87dd0f4a0e843918b7f2092013c19e808a81bb50840a483e30706006c0a980dd284e090c1c681872d8e2e3a0c3c01b006e054c32c818707c613842bb82f1075e16641c085290cd20b7a0c3c14907c60e0c01b801b02a60f8c32c9427071a21045bb824317560eccb5a84f082a7006c0a6815304ea2de200dd42100fa00dc0a481870036065c1d883e306e61e7467684d70a2d065e007859b029a34342a2811304f615dc2da956119c6223c1ce838d0fd25ad43118c04830f052400d807d006e054c3139217111616c41f18373052215dc13a8c9682a7196401b401b8036192203ec3e3030e00de0a6807d032e00dc0af8bdd038e2ba406e8b9909fe20c45e88b7502a613441b641c78aee11b40a68bdf17120ebc4b28149053a03745e88b9905e215141c0888d1122202c76e81b924361f9436186c10e9e19f43d2827f0e4a2efc2aa84d700f622ac28a82350d1d00de03e8037032f071c2cc8197106201f410f828109aa2d9210fc1970635071e0cb883107c601f40a68bd516f2198426d814d15da15e42a8815310c1065e1f184db00fa05342cb821f032e003c27f854508ee2b7c2dc8b7d111a223c44b921b0fd21f741d08b7f071a0ecc1708b8b0aee0e0416887a716ca19f4058872901ee03f439b8b4f273609043a38365044a067c0e342e1801e053426d85450b72225c3ee83a12d662dfa10fc07d029a087c1c28b9c843f01f40a683e309b613fc2a28aed0b72223444788971042486c3f487dd07422edc1c696b317c202342bb83810f4e2de433e80b10e5203dc07e873716c64e6c120874706ca0d7c112818f033e071cb668bac838f071c13994ba832f136c19088e911063b7a03ec3e300fa087c17089f3065220c467e8c65068e34240cb84d702a633aa1a3c59b0f2633f42318153091a33ac2eb8b1886530ec4194879d1a110ca6007827b2d66337a170c5af02e60b8418dc3d507c50b8626d8517043f01f41f1859b029a342c10f88311a0231a42b286611639087e03e814d07c6342c26d800f0b360b84686867b0aee0e0410f85b70cfa223c3f484ff0a8a044c58e827f0e5233bc07b969e85c301f40a68d0b09b60b84b598ce280fb0f8c03e95c9063615e42bb8329068e05543308b46868f0ca41f183cd0ca90ca61f1862700fa572418d85790aee485c44585b102be2d1c6d985cd04ea32ca18dc6270ffe23a403e95250d7a031470b874d07c6206c1a384c70a8a0ca418d81548653131c32a831b8b520a74a2a8763270501f6313921711160f8c0a6807d063615e45a485951b6a173442b431b829a206c1a384d71b6a054c2a28dd280fb189c90b888b07c601f426d85791dbe0f540a68b450b2a054c59b42fd8dce0ef4ad442e187460ca211bc4b50c890536a1381250aa60374b05814d001e062c0aa85970a8a08dc5cd8b990aee0d3c2da8b67111e5b9c3f48b5104e252dc5c742378c4e206c90b857711160b846a1414d81ba0f8cb0585af046e05340aa96e7063615dc1c082f1111a486c3d3867d02e602c42c8881f076e16b417e8463037e031c29c967c863705340aa84ff0a8a0c6c5ee8aeb16c2136c394832500f216e407b92a6863715142cb81130a1e1fec90b87e91116188c0fc85b4846f0edc0c581550b2e1514275857705e2222c4138525046e0c6c5b285ad296e1f1428f8b68863715dc2a28597046e0c6cbbb94b718b11496178888b104e13fcb0583b70a4a2e2457485ad296e1f1428f80c08a4b0bc4a5b83be89d7062c0aa8545076e13ac26d85b91116485c413850f171616b4a5b87c51756147e3a6822c8a1f189c29344ebac1632cc13a8d08891b20dc32443bf9116223490b87cd26d20efcab78c7e85cf151417341b58a8a1ff40da43738cce13ac2f483eb07a6114c03481bd25861bd4b3f42df84f209d45a641a9a62606a40b04223aeb24dca0dac59709ae150c2d940b58dba0dcc16f8784808b08fc12086190446011424680b480af015c0da43499a321b1c5ce42d58a1e4e5439883488363587c01e82d50362001c9364037806e2f221fac58907e9081637d8204880b003c66040dd855a03720cbc5a1080900ce019819689e30a145b044d58aca2b7a268cae917be135c2cc956c89970a74278447b97820d3c5df436d97822f0c1b68bbe80db01b423d44ad9a2e34e4af18d46811b2f7c0468be0846f136c11b44978e461cba135c3dd05d609aa23ec87115ca2dba23dd38103a618dc22d43e7a6a218f4af541878b5e061a1c2c385284d0f563308648870b0ab423080dc87070a7432440e781ce076202cc29f0712))))) (q (q (q (ReplayFast.packedGroup 6 0x3ca55424f801e093a23bc00f2a2911b60078c9c8817003c61443f5801e512a1f8c00f2c190fbe00795a087c7003c63143df801e2e1a1eec00f199d0f560078d1287a3003c6b143cd801e35621e3c00f1ae90efe0078d76875f003c6d343a1801e373a1cac00f17790e160078bc68707003c5d3437d801e2e5a1b9c00f1b050db60078c7086d7003c69f4353801e35021a7c00f18f90d260078b72868f003c6564329801e303a190c00f17fd0c6e0078bee862b003c5ae430f801e306a17dc00f18990bce0078b0685e3003c59842e7801e313a170c00f18790b7e0078c3285a3003c67942bf801e337215ac00f1b810a460078bd884ff003c6d74271801e2f6a135c00f1b89090e0078dda846b003c683421f801e36c20fcc00f1a51077e0078ce8838f003c64941b9801e34f40b28b232d663bdc6a18d31293e1fac90b871d2caa56fc69b810b1a2a06763b3884682cb003c0b28d45033a345469e8587037205bc690831d0b4617040a484e31a5601ecb7d80f7037b053490e419d801e34f40dc87670a0e003c0dc87671a7a05bc69081651a8a0674b2a41b9837234da0bec06302f906e60078d3d037205bc69041b982ca35141d88ee10ffe23a479d874d033b0a240ce8c732dfa350a0cec1651a8a0dec02f8d1504fa330c90b87ff107a23a43db828f2a4a0c4c1878c1082cb003c69e816f1a4214fc2c3827d051e0a246618c1118e615bc0c383972d4a55e40bb40e98b420592012c0252dae03a40da83970339009601283b9072e08840a485cf2dae070419a84bb07b90096012819d871605c2074c6d92dad009634f8093044203a4ba080218cfa1a84012802081d35b5c34f81c10442024c30f96d125ea5b14074819d2786181410a41b584425bb491b41a98ede1f220d3c605278506963cb879903b1061e0c38190832f161423c4191877a52f20c3c3c72a6d060e1a9945e82bf01a420741538c1649f20a6c81505e5050e007948e81bb17b42fb80dd0bb610ac8da40dd886e5d0a06bc00f191103362fe80d901c23f72059c39703ea189411e407d809e1b6427380cb05f654a201bc5a50ae1009e0d2800fa84216bc0bc800f029a077c06b803700fa0e14013814d173a090c5c7851901ae003c0ef80bb16ce03341428b50804f16bca1a800f029a077c06b814301ba035c03e8385029a077c0a485af02f20e3401380b32d8e12b20a1c0d700fa0e140a681df1a46050c2a483731a5d050e03e8385029a035c1c680271a8e15dcbbb96c71a3103762bb80dc81af035c03e8385029a077c007815f0b32050c2bb814d03be05240a9415f81ae15dc03e8385029a077c0078b9d1a8a166c26d836b0b6e31d44459217008e0d220a9c3ef0705050e5cc82d116ce20c41218047171d035e2d7943500fa0e140a681df0292035c0af8d431736136c28b829d1a71035e03e8385029a348cb598d468157118c9b0407d897a01f2046c29518a501f6007814d03be023401b8143015601f4a13800f011a05340ef80bb071a0ed42c883850a8a11dc5b496b506e606a406b8b528287129ca1340dd87de00da066c6d909c2118c05d838d076a164419881c12aaa0bec13380c906ca07c47958161003a17c47b38315109102aea13808d029a077c1c6807d0292037400783b50a8a1c741f781130ff61fa431196b503f100de32481490db200da046c08d0a8a0c6a046c14d03be05241c180ab001e05340ef9427011a0e0403e81b90cfa03342cc85770b6a223490d888b242e11dc38e83de815702341c0857700fa16642da888d24361e94391800f029a077ca1381b90cfa16440a485af0666050c32487af2c7e48742a084cb01fa02ac1fa4143a84e01f4046800f029a077c1c081b90cfa03342bb85990b6a223490d87a50e46223c3f4888b11c2485c3cd838d0b220e1438e815302860b4423d818702160e545af81a901af022c06b4153819a16441f593372f1e48b424e4143801e05340ef9427011a01f42cc85770b6a223490d8381037219f4066888b242e1c7419987a5111e1fa4470879b071a16441c28b6d00f6061c08583950352050c04583250e6e0ae4802408d80fa05340ef814902a6060c04680c08307054ca13807d029a077c0a4800f2d662f74a9d8c51064a01e414e86490e3a593c1734153a84e05340ef814909b6054cb59838300fa11dc28b8baa82a705340ef8149053a509cb59800f029a077c26d807d0c92011c28b81a681af01e40c89006811b090c1c1407d80fa02340a980d7030605340ef81490165035e1c683810aee0bc4446888f24361fa43d287a70cfa129c06b8545001e0ed40a68bad04e25ad45b140d785e2223c3f48545029a077c06b977700f609fc6af4153829a01f404681df0292054c059818282a7053403e808d03be0e042bb82f1111a223c1b9921b0fd236243d2807b176e035e2a2811302a60b9a046c07d029a077c0a49427011a035c1c08577029a077c007859705e2223490d87a50f4e19f4066819705a20efc5ef4197801e05340ef80cd032d023603e814d03be052406b83810aee1e6c0a681df001e165c2a282f1008e2234447921b0fd21e943d3867d032e0b44046811304fe061c6da419785e2223c3f48545029a077c5bc811304fe32640c3c07b036a054e15a813c81af0a740c1407d829a077c03e9427004e035c26b83731b6d) (ReplayFast.packedGroup 6 0x1fac90b84e728d6388466580bf0db23f4c385805504d105ee021828d18f1010e0558d49079a03c46ae94e71cc6356c02182811995052e0558d4902de0f32078c0ab1a920f34078816f164903c60788ccb029609d463c414b81e2332c1e6814b174251ac1e195c90ff235546ad87cd0d4e0f6c74f414b815635240788ccb1abe5b9c13c8c1481e302ac6a480f11ab6052c63c838b2d7a0a4c60a414b81e24cac6ad40f183120f32055c3cd052a06246ad401981e250c495096cb003100be33b875480330be403880f128624a8400c828301ba14b40a5931d24d638ec01780ab07ee184c3898510815702ac2c88172805f00bc7bf8f95086a38320a5c0f12542006414194310a5a037417c8071263a49ac71d814b02eb001401b414b89120fda00cc10b03660be4a18801900e2052c0e986ff06260e5410f83cd08ee59543fd833b1056548c0fc414ba862190c32083e681e30be403882032c6a4954a18883b2e250066a1882f9003216ac03881d501e6047200cc0f105f201c4a1881f3263a49ac08e80f30f2a0ef4150814b003216ac0d481d303fa09740ba82db072605ea12ec79502e20d6c01b80b683e716ac17c83b7066e23340d494b081e350c414885ab05f20edc466879500e20f24a9a87c504ba1b74078848706e24c740f9429182f24a6473342438106022c03484528467088417e4163853e0ecc0b1417b8e7208ca0a1c34904ea0f7a053c0a7048605ea06bc14301ad029e05382908487029cb598290814f093c0bc96b304860f1c013836b063207b4053800d05390ac619e865102e50a761e381110752009c1b5829b063256fc3fd882b05da168421e874d053a0fbc3348788853b0cf41f74243ac16090a035c06b260d0a0e14182b1053a0ad481741bf837e12646b043bb834a0f5a1ccc37d064a0c520f1c3bb03c60e6201bc58308c600da26dd07b20d204bc7e844d78b7e186a25fc6d523d20124bb9447f8b0251e223ad12d0e9243da238c471223e45e4096902e88e311c4885812f202511c609881391ff10f8e1f18471026204dc86d44718ca643da1f1d19521ce0eae0959116873b0e5caf043478eea4cfa18dc31b07c60a14190431b84ea0c6a181c7910f1e090a0fac19b047e3b0439681f481f7056411380fa8113079c04442f38242500407242dda21a198c80a42b58562107482042b185060a74219841b20610a7621b843506050a0e2f997150872108c8e442498a3645fa0dfc49902222f120cec19d064e0c7c6a5419d984a0c7460b405b8f0a016c3c540bd856a067405e8dc705e6363419c81bf1b762f2408982491b920ec42ce816f16764d1c07b874305ae144c3c581211ee203920dfcbc9049237241418d6507560ac46e382b5033a0bcc6c685a1022205bc59d81bf268d0a0e15a82f31b1a2f241588dc7033a09246e4828305390ac6ac0819d856a0ac40858bc9022636ec088819d1ac90ac60dc82491b920bcc6c682b502de2f2459d83b10b4220a44334249856a0bcc6c6816f1676030c3a681dd1b8e2f2412481b92cee1fac41382b10a7e3592124c249024a33d2124cbc9056a0bcc6c680c3076e092413a8c9f0672062c29f82dd2dce36ec6b28c3f0f8611fa179c2f304fa33d2179cbc9073a37241a38dbb04f6578c0dc8d6507da0bca1cec2b50d962cec1de84751b8e0dec1a38dbb0a7e35945e4859f01410d1e1a38dc904fa552467a4347979213d415a85a30d962cec78395570372371c19184bf0f6d0bce1478c3e853b05bc59d41bf81ee06863a1977282cb1b4c3df40d399d609f46c2409196ea329c1a381470b3e059402c81bf19160de41d181132ec606843fc87ff03721f3490d88e9017a32cc3c7857f268e3a7c2c0874301ee144427988350122028463f409181220d1c05e8cb30746167c4e1853f196a1eec3de92231c261d3c3a886730bf211c406941bf868e05940d081b907120ce40df839d079506fe1a38165034206e405e8cb30672329c08980590b3e4d1c07b82d70e86048416c878b1ef203920b2c34702ca05bc6454165994e0e8c7709217107a555c659886504f6030479f81648343016407c82ad0b02068465384f5037e32d41d885a1053a4d1c659873d0b850a760858111108e1d9c63f41bf89ea168c2c0875f1cd609b435c84c10c760d842f7867907f506862c0805901f2167c0df8cb50a7e399c63f83a903425dbc2a3857d192a13a464f41bf8226167c02c80f907624d1c65996b302e1016656e82f327222bfc26b8b09037e2c3402c84db160201ec2d1858109ea5acc1838b0b1c3a0a749ce8b030d0a413a26dc3b105e603a627180e882d716841d8877102d501665828113037e2c342d083b127222bfc26b8b0902d61fe43ff921b11d25acc58595c90c963cec57c83330e9a54ec26d805915f5136e17995f71dee2c0a0dfd39115fe062c58282f30b4e546c57e859f037e0edc3a6843d138e2bea26bc18905e5039626b80e5027204dc7f244d79fea443c09a90d489ab162c5b78687179506360c68bc889a3044c08a8ba8899713b438644bd9e6e3e8409c8e1c897705342d4921d265a1d8c935431b84f20c6a256c1130629129e304860f0e19127638f8aee86ab0d54af4447b840610220dccb99037205940b841b9837235140928cc304ea31cc23d8279182111ee0dc96e71a89003e00785e688f3)) (q (ReplayFast.packedGroup 6 0xd404f80a1977e2ee49a48bc0813f003c3f788230002006c3c68723006a54641bf831905361fac41392170fb6051408883a92b7e0964176835102ce33bc0d9821b017e0ed413240879dee003a03ec00f00b20ccc3b387890f0a181c1d9807d0fda0ccc3b387890f0a181c28681a52d760d642c086ff07ca130203ec7670f0a0c241b38581029901660c4800e80a35b44b70400f82e600060288001071a01f41ca800f010e4abc13f878f07020164000807d013e0b7c04380bb050a071a04fc00100a201f4007838d010e4abc13f83810f1e0e54158805980b2077a043c07d049d0146028837300fb3bdc000c08700fa014400081891b09021e0b7807d80a20dcc03e81df076a0e541c6800f004e021c0e38221024a1f4c10f96c72d6a58ec02182df06260a6c4508079075e5bec2b580f72d39021e0288373076a5ad414282de80fb093c03e8275038d01f60288373072a003c1c681d104fe1e3c1c08059801e0eb402883732d8e1c5c021400180021bac127400180a205bc6bf80010cfa1a14a898d86800300040b781d4800301440b780010502335a000c05102de00040928d88800305bc0288d871afe2ebc0a48005000202740528c83072e0884bba805900860ee416080251a36308c04595f7064a01e4469901f04a25afa02cc05102de2ebc2d280050b0e0524adf95e302221fe43ff86452b32486c47486bd2bee3cec2e08d1b0e9a03ec065840d09ae4eca000c16f00a22ebc6bf8d870b0e052403e804300b256fcaf1811102b21fe4322959920e2089c43486bd263a49ac000818508be552a03ec0511afe1bac03e8159212e174c01285cb184501f60288d87029201f40aa871d0ff2486cafb95111a360b04641407d829206f202cc051175e010caf18055837a1912028c295286a014402a95470a11015602a83c101a50146028805504fa33ba02ac28900a250d402c8c990ed6015202cd43500fa1dac02c407d80a250d45e1809f00fa021c00d80511a5e0e8c2f28db680fb50d402881a90b4600140a48587072e13d42b8846b035e0a540f8807d1b69027ea1a805103522f0c110800507221b2c00d81490d02010c18e809f1b6e0dec050854b02c9027e0289435010f539c0bd4055852a3252028c05500a20a245b64055810e09f40288054810f074c02883770512017c0218051052a325436c81d306ee0a3c2f08be880a3074c14a80511b662f0413e8ced04ba34b4a1a83c10476010caf186450e660e3a028c0510036021c9a680510036021c12e82951a5602ec13e8cbc810f0974043829d00a2006c0a7883d11c207d404f804283eb0f04028801b010e0524002922b2e31053e04383c100a2006c0a4800510ca0a44b8c408780a2006c0eb8087029e537c021414f83ae021c028801b10ca20f4470809f9e4e0a2a043c37b04ba027c0438042813f0974115829504fa07e2043c05f1721014612e943500a2027c13d822f0cd2053c1c8833b2a3e21e40438067013a5b44739867d03e9027e028825d052a0f040dc839103360cec06983fd010d014612e829d013e010c028883f0f9a486c74f95a51c26027433e829904fa51fc6724299907e0adca1a409f856a0a6400283c1065e027cb8c42b58532097414ec28f18150a6614c825d286a0a7433482a1045f08bc69242a18d4e132a14ec32d08750a6612e829503720cbc21d828f186909ee276834284bb0a54a1a825d03122efa12ec375286a0e940ab883d11c20c8c1e085a104f63cec12e82f4852348ac02141d383a650d2145c2ad001e161c1c98149000a0f0432285a3020a13d41e2425d82161d344238644845f0de471b87cd107e0e941478295051209f42be83cf00861b840fcc1f9037232f46058c6d29ce0092101cef71a490756a83811703a6320c1468d8483a7541c08b92248353087c6d681a90036555c6db81d31a5e3cfc021816f17860ea49b48d89242e0c7441e970e83a72f0c6d681d304f636220e9c1a9003605bc10f41a9835236dc08b8db5043e5acca838d89051632620d4cdad03a636240ea8d2f07120ce45e18113035230e4045807903b60a7c3a1878b03c20a620f9c74300b5076e0218121063e3fd20d4c1a91785075610f857f2cee1fac90b8bc326d217ec0218cef06660ffc64c8189051a36d20e9cdad17860e1cbb189f104f60a243fc83131a5e561c64c41a98226167c09f8cef27ae1fe43e681a92b0236da0d4c13f19de0eb419b933b268e326407b81da82f70a546da41178f360dbc08b80a682970c9418f8d0e822f16143ad40f1a1ae036484d40aba14e0364886405984fa049414a8cea80ab0a2462e401b82e2006c571805516560bc40558b2f00b2010caf18b372572169c08b812101e242bc25893a680b3015459596c700aa2cac17880ab165e14fc59b871d0ff2486c1c580592a223bdc59640f1818a049458940ab81e22ccc055828d00b102ae17880ab166e03c45998ef715c65724589805516560ed4110927511a62cb4afb8461163d03c617885a300aa2cac78b8b2d01562cdc57180f100b25444469875b0aae3d8a078c2f115c603c458980c529c2385c35e874d09ce3bbc3d995e72da503c611782f08157015459583b72ac62ccc09282811625015614a8b3303120bc2021c0ab1a920f340788d5d03ba357c0a58b251742010c63c817b1ab621046aa80b91e9e) (q (ReplayFast.packedGroup 6 0x28c3a180ff08160c4c04583f302ea012c0d082d9241e0104460829c82eb140c6ff8174814705ec0a5840b0626022c0ce87430556028c93e82d902d21e2a051cc1300f647a42898645020a086c08a8af11ffa028c6cc93591fa90aae0bd8293063e354403d840b02960c4c04587410e8612fc3228185843641220bdc28f04fa0a2414a814b0816022c03d831d1bfe2f945fb8c1d04420e440bd84ed0b7e41243e9821b0ee619120bdc14b0722088403d808b008240fc155823b28ea06741318316829706140a58c1306323022094c1290e16129c14b4095812a0a541478b5e80830104341817102b203ec0bd833f019a04dc864417b808205c40bd80731e0e04820bdc683008205c40ac80fb02564322039c17b1ff5010603b82b5019a03540708e690d06389403d90c9026a04bc84f90a902b2010430f807308a90ad603b813921910ac6826824d20550a7e825824d20510a767c2927d28c21114276947f01b902366168295011a3074af18b5e85330a6485f824d21890a660e881f521810a46824904d03ea40d204ac0951769095608e876b17c5048e09181f503a246f2091d1fb03a646e206ec75d01b9047608e828f05260a14645411d823a0a3414a8be6823b0af461540eba1260744842409585262d52020c0eb0082048c011809504aa0472077c62f01dd021e01f83f70ba2021a12cc62104b1095617b82c484a7095412b8253220909568528255215909262a7824922f214848c942498a3a0922145c21b058d090e12180be8507406480a81a7202d09fe13a834e84db1e2c3c4826d0e1509ee0a7901680b30e0c1ef831500b2576a0c5c6cd031509de1d0827127ae08d2136c715093509761af96970305014e2c08052843b08748d240dd84ba03741408bf884bb0374615425988224b4a000c42f000109462188000849b10b4000423b899a0002117c4d9000108b62158000844f10a4000421f886a000210dc5470001080e212800083f3108c00041f5884200020efc41f0001077620e800083b7106c00041d5883200020e9c4170001074620a8000839b104c00041c7887200020dec4370001069e219800082c70cac0b141518df6069a024c04907ee140c0a841b3874e09320d4c381058506360d2844e831706941ec4185864e0c8c18e8c0682d3182424f4165803a1ada0a9c16904da0d84735875f0f2a12bc23f414f884e000204fc09f05b90516322952d02a904fe110838b076a0dc2072c3412cdd01ee03d800081a713540c640a1a222463409790188097028406940298006012c71d8153087e00a40fe86170c86073403a844b027e03940a781450199053e072813f013a000c0258e3b02a610fc01481fd0c2e190c0e682dd01c2053a072c13f0006012c71d8153087e00a40fe86170c860734225818501ca027c8648137027205947f64185827e000c0258e3b02a610fc01481fd0c2e190c0e6844b01ca432409b8131027203ec0b2817b81b23f6a0b2c15902460fac43c80b881cb039409fc003009638ec0a9843f005207f430b8643039a1a0c25b813b827601f603e972c827704ec07080db20c104ee09f8137027504fe7f680df1f9d0396001804b1c7600a40fe86170c86073403a813f0126008c97a815d03e20592050c0a101c904fe03a804b0126008c0018e3b02a600a40fe86170c860734249813f02cb02840b280e4829f000c0258e3b02a610fc01481fd0c2e190c0e68075019a3f44049802307d6053a0b2c0f311a1053e97a84f902ba23420a2d3012d964f4209fc09307d64d6209dd72f0fbd04a600d84b90e1503ee7f680d91fb1037614780dc81f303e45f58289184903e6142828f190903be030958881bb0a4c13c8cde81a703942b0812b025e3faa04fc09f02725cca061d123018604ac09a8ffa818743bc86b812f1fd902fe06e845d000102d627c87b9272502965da81131b2502860948131025a3fba04fd03702623fea043c069094211fc207407f8db213ba03ec0e101b641e202cc07f0001010e22d82830001006e22b85ff0001003e1888001801e00040b8400fad660164021800f0002006c03e8d2d293e080a03ec0430002006cb3b800f24c215f403e40598002006c021805901ee4cf4ac0800f2aee01f677b8da280b3003c2c0874306720b5c90e878b05b20bcc106808a80870164021807d1721010e021800f03ba01643f588e1242e01f469796551e761c74085874d108e349a03ed5810087003c02c87eb242e010c28c80871722003c3f5921700861464043874306721e143c5807d01de2efc09f8b8104ee2db40cd916880fb0ce43c583890e8219a40458b5700f201f414f81e1157d01f628c93ff03b5010e021815500fa01645c8407d801e1ccc03e8461170209d45b684e7011101f6000801b17820e1c3fa88df1dee0282021c0590fd6485c0aa818b00fa010cadf83a9022234bc0b380c508c233ba03ec4410ece062c00780590fd6485c2ae8d2e80b31fac90b800f00fa5acc02c8155010f4da438e808680b35acc03e80590fea237c3f588270002006c5e08bbf1776027c0d482e5110a010c0f08b6c813f003c3f7807d1776000400d80f90fd21fac41380c3257214fc3a6804327fe08b418c813b170201e405a833d16ad021e021853f035101f603e8043001e0164000801b06fe1fd446f87ef1046062c043878d0e46) (ReplayFast.packedGroup 6 0x1e40b7807b0466011e07080db20d500c60b7800900f601dc0d98027066200c409c8133008e05740ac823501aa038485090ef00b6233c26e8024808f04cc09c8079008e056c03580db20d9011e06d9062806305bc198800900f601dc0d980af008e080c03e806b119e13942c880250ba611b40184047866205bc0578027001201ec03b81b302ba056406a80c9119e016c0238024819342ec09a909c80d700241c6820300d60582057c077008a036c26d407982de002403c81b302aa01dc085812d08f212b40978331008a5cd202dc01d119e4bfc0e0846309ba3d9c108400980f601e4117805b076605bc03b838d004e094c18a80af08060324b34800903ee1bb411a811b016503260a482210d760b9cae8876726f61acc17f40af80f608bc02d8255071a032c064825903e2046405782ea84b3155c3b39314815f058405796592ae90956129816f0635094e15d805a83ef0ecc1c6814902b213d40fb9315012e0c043ba877b034a0dc2117c16f042e01ea101c0770405016e0b7807b00b6085e119821684073f8409c820280b705bc2d4807b00ee08bc11a961911ae13f498a805b047705bc119807a846b01ec061823389ca093a117c07b0e8a07da061c07701c2030a10bc0770d0643240ac813501aa038484f420380ee035440641ed849e035e00680d6836705bcae741af84fa0a54684416ba40a47840fa920682cf071c00091be81ff0ac4824404d809a01ec81a404da302475409b813121da0664890402d8d4a09b2006c4e7001a013418d84e5009a022c00684e7004e01ec101816701fe08d41178321080a0e2c19296c707ba07b4b7d81730c9203dcadd81af005a12320b3c4e70a5605e207fc20309ce0c0c026800d004e09e41fa832905f60e040b381e1061d013627382ef03d21384272800d05de013430a833d0cd249f410b925b001d0136273820309ca009c00682ef02e603fc026838d2bce5ad4b63835f02d60f5413a811106da060c34c823d0dfa4b34245825282d7139c1778173071a5b1c05383812d6a0d7c1018117060619a427084e5004e003407f80c5009a579c0b3827f03061a643e9823d0dfa19c414c848b2165059e14d8319036503fe11a84050b420aec1ee843d067a19a4b40404d85de139c0b9838d03ae0034270802709ca01ec10186eb013a4b5c9b9804d00ca019c03480ff046a10142d096c7067a19a41ee8111063210f40b5910b0ab6444207fc2ef001a139c272807b0406131c1f880c501c6133c3f1921704ee059c2d48111077e0ecc198834705c50036273817305de0e34b6382ef071a58ec273820308ee1394189800d0c9211e407f8ee08407139c10140ff8ff61fa407f422fa86a0afa101d60b02f107ce8cc917703a646020f2c4812619078e8379091026241f2018d07d01b6037c80d918500c61144226918f232e45c4018937721ca211442887d5021e51448a04031a0fa037c8c280db2036075c223917b08a2465c310844d22e2463c01881e30a32147488993291f2643920f1c44722f6114412c91968063215492b8030835b08bc11d80bc83574a0cbad419da2da460c0009014832706740c941a1803a4b320cec19d03f200048d5419da06a07448154193a09246ec0ea91d482eb48040e891dc82db168c9c086f30f3d05068fe81bd23d9047608e91bb23da08b4824411d823a46cc10f902a823b053c000903e81ff086c03d814080af045447380570d7a51bc10d40f9852203e40fc820323f900b601681e281f340d48ec81c723a90376907826e806317d401881aa81af0c541428348811b0aec0b9407f87720884af7406d8b465db202ac11d0b76035a020c0550082138c0bc405580aa01b412a8233014501b61fa823301ad01560bc80a30082169403f806d0d7a1b7c02a84032c96196cb65816d283e585cade4055812a1914046828f052601546a8406d8082028c03f811d2a52032406580dd2c2e0bac036924306ba03e4090817103e253e207cc5a50806016c3e040dd823a207c0b840a387ea062406e405b8eb2100cb65865b0dbe483202ac1eb1b3901160ac804a808305e42c0808b008a010407f807b0802028c02d833f00fa405c049821b26b2015202dc08b008a010407f807b01461d0c02d807d202e58e410d863880b71d0c15680ff0596016c3228f0702e1016e02280ff00f6022c10d8193206e08bc11d8175045603e2022c08b01fe016c0bc833f008a062a0c9c21b201a07949c092a10efa0a2a0c5c645043605ee03d9048808b0b2c3a18581034213d47838773097e05a416494cf008a139c08e4175a08a401c30081931012201446288a50e561724388864d208e1df4820405b82f2022c07f85bf014601ec80b821b0c8a139c02d41298f1648740b491e880b710040a6805a81ff05e426f80ff023a037411080a3011605c40d680b100f903fe0ba869302522f8c04584ed0082028c07f85dd09ee0fec12d82d5092a05c4abe807c82eb04a4b3c8be28253022c27680a302520cfc03e80b102e104a62768317054218c40458041094a079c322817502f637fc094417b894a191410d807b011613b402088d71ffa04546098279199105d610d807b014609f41478dff02522fdc08a81410fce485cbb1954c8253098c0c540ff86ae112409440a382961d0c051840b0626022c07f97810abe3c5c0f940ff8296)))) (q (q (ReplayFast.packedGroup 6 0x1aac1cb82210292159c2b496a506e2097c27c809a8027004c00a81070012006c02c80210b4649ac3b184f5004e00542c381490bb20d2c33c826880b300540098039abb21b8c09c8286804f008400a80130036041c3a2802709ea00242c3814911a21e7a013c01b0026005401081070e8a15a43624021802a004c00d800d004e02ec090864500b2008425a829509a1009e00d8121001a191400a8013072e052402580270072008402cc07b2d5a010201cc01b0242003432280132aae0e5c0df8115022612d45c78bab073e15ec022923b0699009e004819101da1ba2010cff51ffa052cb56821a802b00240099557003600341cb833f002a5dd43948021004e138c01c40578c66015cb00900080af04d409790da80730e5c11087d3001e12a42c94027872e19b410594a90cd2199496393c304d212ac0c940218012161c9c340158012003400d833f00260e5c1108149002a4d9c11e877b0416010c05f810d0b4a012420392f6802b00242718009001a006c19f80132aae0e5c1109367047a48dc222820b001e005426f81b50b25004e0049557003600341cb80210626052c35582e9004e4ef40428269002601a43728675036a00e40dd8151258d00e61cb823927aa016a013c057001100860048587004e1aac01080650b8a0212010c021004e1aac27a83448043002411080270d56161c0a480390ce200841b180590ae609a202dc1770451016600485a50b0e1aac338822100420d8c0868149097212cc05a85708073002400d81210442016401386ab2aae0e5c01c8209041e0ba494292c70162016c9e1887502021e0202dc26904ce0bac1ae932729f101661de96ae8073002401386ab001a006caab8039277a015e2c385c4807300243228121049216941cb858702924994134867502021b7c37286d9036a063404e845f094602ac08a8113096a13440df84651755009e00d800d0081009629e84710c8a086c14581d50439006eaab8397004e1ca401282210772006cb48815104cd006e0048587004e1ca4012839d003601fc041401b804e1ca401c802528c200241cb82212eea1ca4054801b047d00e60138039001f11640074039801208843948587073a015c1dc84a90071015e012824280433904133401b804a0ee411082cf0042099c132806b278612e4258860f0035009e081800900ae01640a4822107720e5c2e7858701fa01b40398077004e091402d85c515dd01de006936680e7015c02c806d001a1e243c587650a1614141fd824326ce00240a4822107720e5c2e78587004e09142de869b273901b62e387cf0f15016e00483b90eca0c343c287890a0a18c431a806d01b901660a4822107720e5c2e78025248202c491b869b0d5a09ccb804057866a00341cb93670059013e2d2939c808f00242c38149090618a2018d279001100b611094f7246d009e92182970d4248da006c16f0011001e94e800727f100260068179049e002401680270636379c0b983b50db20e340f6963b09a61c2c384877d0efe0d9430286570d460eea016c24f001a002401686d9063500b6127800d0012035c127800d004e045c0aa870b0cce01ec23c8121011600c2013c1e902f100360048027049e05e4006808d0cd20cf4385870d0db21b440d8400d82e605e4127800d067a00243288142801305e40f08173049e00b436d802d049e013c1f48179008e009c0048781049e00b402786a10d2a1cc4073400981160fa4004838b0cae060410286fb0566015c1e5835f00b208f42e3813a80b305643d990c901f604dc066405789f61dfc02d872105520d5431287b32aa5013e0168179049e011c1c58027009e015c02c86570cbe1df43bf87e106ca0894354405ba9465a34b45824b02c10166023824f0e1a1c1400686d9062a09e41ef4057808e05e4045838b004e093cb1d83cb29ae073c0c1968d00b20034386402d82f20024127804708f20484016804f01164002027c4e5109900b60bc812108f219241278047004e013c27286670e161af4016838306fa0e6414d88e72c1609c2016c24f008e05e423c8121009e1394013800900b65a141c5806b2826199c38586bd0d4e1a8433e864900e64dd40ac806701e21de401683132c1611dc77087f92436015c1a981eb07a9015e12780a707020abc15c87a90af60b8413582d100ae0f42039c6490b3e093c0bc800908f20484023804f00b60e2c013825d07960c4cb0584771d625882035c8c9105a08f202dc4e50cce1c2c03984b908b5013e324808b043605e40048ffc808f093c0bc838b004e5ad419e866902e65af41af836300121a6402388d72cd21f640118099106e11e40278089001a13941c1837d277a0c647fa404f849e19a40bc833d27a9011e127817902e60e2cb5a835f19620d8cb5e8669067a5b7c0538de7004e011c006838306fa09c41c283df06320a6c2bd804f0b524bf40c7819f00b6564c0c184a3054e0c1202dc67d07d25a6c0d4404f8c9211e409088e704ae429a023c179049e19a419e81e7005900c610d8ffc8013002402381210b1a00c4199806a806305bc03d82170b1a05640048047003a04840b78031004e01ec0d9838d0292024c467920f054a0f4c08480f3016e518404b813f009e08fc2b1939c808f01e40b7807b046a093c0ac84e5008d00c600480310242016c11d81590185016e00480310242) (ReplayFast.packedGroup 6 0x4dc88b40979d9e3b4489690010002071c88e912f009e015a03bc48f25ad00f60ac8222806b191401a8154806f2ec46a5843d1a39007601b803d0096007404f8097043e05a4141401d806e00f4025821b003a02840b48077025e00048844077805a37dc6fc85590c9100760fa81c7049a404c6fb8df9003a404201bc03d004e012c04f8097043e140c6fb8df9006d00f6058821b007e4ef403b803f010a019c045821324fa005404c8155028a398cac0803c80ef110c03b8f7081630eac05881d1029e4604034937326fe438482f84ab01a24272058c08b03ae086c884812b21be00ec9bf93bd00d2019c85b916b22a618bc0778fa8815709f46854049805e12f40838049032501e603c91d48017002c82340a989ca00bc04140a7a5320092040c07923aa02ac8d540798152029c8dd406589a235b40888bd0808b181424e866f008a07ea030c0b52241013e0f28168805700bc2508500803b00bc250930c8017086c005801d005601848eb81db0246013c8f8406183ea09340d391a9239a013e01f8e27010a019429e815500320512015c02b206607d4825402b83f2071c8eb401d801601e400e80610132007600e821b0c8a00ac286815e8057086c0aa8645009e3dac00e800b00560a7c2228214803b002c10d808b0056020414f80b102aa191401a804f0a1637b47f8801d02563ffa058c08101160182040c00b00f3071c09a800121f206dc8de4061801600ac70d8e19005a4a0c03c402b805647c40e3903c8057069c10f904a8017002c0158015016500ae013800b801602c431a808b1ee2083c034866500564dcc9bf8473029e020406384ab00c2428c068906480c304ac09b80612229031e8c4813721e102c603d905480c3008c0d5400b8016086c0368648805745d4098813722360664874400ba3a6002c823808b1ee2081c10681d72372458c8a581cd00c218bc8f5802b1006210c7d49331219e12c4058402b8116075ca64802b01d608ac96b400ba3a607540ef91b923d64fe4a548169001601b484990f5024e44ac90780cf219d030e06180c7206a076c81f40c7843e07e48e740c3a3da41240ef91d4817f47f48dd822723d902ee8ed91c103a247fa05bc0ff02ce47f412891ba816b44740e69128816700bc0124099808600b4183408f8132023a058c175238502be01185ea813706b48f380bc8133026c0d380988137026c0ed814f234d026e04d91ae815709348ec40a983a607448fe40a783ea46fa04dc1d12391026604781f5049a468a04bc19d012e08b413d4097a022087c8b740938c0e031c3c2408f811e46b48d281dd2369023e04791c703a6478a047c1cd044e4742004d41d0011021e043800880a7014c004408d82520022044d41b001100de01b800881074e9c004407f81d2002203ec80f001101e6423800880ef19d4004407583120022039c6ff001101c639d800880db1304004406b8b8a002202dd1e9001100d601a800880b33bdc004404f9f020022022d5030011010e2d18008805f1694004402d8b020022014c4e70011009e26f8008804b170400440238b7e0022010c587001100662c28008802b160c00440138012160436b400f89424d42001c0090b0e05241108397001a004c0018015001e58cc00c97750c4a008c1dc85cf03960a941dd83710ad244fc07a926f0042255a011c33f02420112010c6050c1a1e1a00cc00f021a07c2007c019001a000c00981c9067e019c0388021001d0066004801300ce01c4006800303920cfc1cb80212ee900560048003002600341cb8587002a5dd41ce840900320724038833f0041006600486250cd613f40b640158026005403a807109ea5d7a00ac0fd0c4a003e0018397020600b2001c00305d20022001c009002607140e0858702920054001800f00321ddc08085e30b4a063200cc009072e161c0a487950b4e5b8c374400f8012004c0e08003024200540e28197038600341cb800f0162189400c8177030e4d9ca214021a6ce012a00cc677024a0404358400f801215b42b38013038a065c1cb8221250a48dc3bd820103fe19dc3588485008e02fa001c009002a004c0e28197072e08843ac8019000620dc00792370ef61ab49d8400f8012004c00a81c5032e006400188370eb20e5c058805b0012159c2d1858702924e72001c1c503860e5c00181a5250a255c0bf860f011e0da44098535001d006600485a303861aac1cb8587029207fc94292c7016602c427e939c802b002400981c5032e070c0e086ab072e161c0a480150b46008400c847b040e07fc3c392c70166183427e81a50f95008600485a30b0e0524394817f24d613d4ab285708033002400a85a30026070c35582210b0e052400c810d004613f429d853725060d8c939401b89c6002200cc009002600341cb801b0cda492c0218029250a08649b380190a5d006e00485a30b0e004c0e2819703861aac1cb82210fa6001405f8f890cca4b1c059802f0d610056004801b002a004c0e08121032207140e1800d072e088402784c9004e06940108047273500860258021048e19b4012404f8012006c0c88013038a07041038246804f00240e08121038a070c1cb8221029213240d280370096008405f924b004b4a7401240218fa6142c393401b8012005400981c5032e0e5c2c3814903fa4a1496380b1009d005600981c10386)) (q (ReplayFast.packedGroup 6 0x2c01d8734800301d40a994b7024201940004009878200da001c00f02e201640178075002e00345da80391b3a16841d88791028e02f400184c7035a01f401b801f1b36234c32280a50af6544477095e32b32322c3fc87ff01821af41cb88e91e761d3400e8f3f03720e043d387a5103e19f42378723106a002439784f302b2004c120401d829200c2001c075002e003400195571b35000e03a80bd0af600345da80391b3a0ec401b88d32a22322c012801f0c8a3b84af187ff018223a479d874d1e7e000c0dc8cdf070209e43d284970039009603a8007000a0e5c0068bb50072367401b87e70fc600940628cdf000600ec0158f07020a022c090804a804b01d403d80391b3a2ed470b80e30e9a027438094670c8a029407b821b0279005e016800d002e009401a828116fd00d6006814900060b0478380348077000c1cb800d0d560fe40cd833b26ce0b4c0d182a2804b0a345b54017805a005c02c802f001a008401d803d0146009401fc02f003e001c00281490042004408592832b320054b2586bd012619740ec804908d2579c262403d801a00e401e403b801a00e4322803b007b0a04671403b82260034ae4871d0ff21fec90d87e901463364010806b043601ec09e80f70076555c670403b8af61a14a8895f70f42316c3238cba802f00b402c803b001a005c01e4039a96e00e201ec03d00720f8201ed4b707c1005e01d800d002e00f41f68054807b01d40069557104a0a346468c6b2bee234c01bd21706161c743224017805e01d40068149007a005c03e80350036006200bc5a1007e352c01b95e30e9a005c322403f859a0a3463b8c6b2b7e1fdcafb403d851a31dcaf186388077003401d80ad005e029c01e801b002100f601780a726ce006c00392cd020d00ee9fe80028073054c01ac121046e0002015c149005500ce03a8295015500c61608002805b003c0b8402ba456000a00ac01501f1002e005809480530f0402a402780ea0242011c00b0eb900760058c2a802f00b425d400f801e01c4003400f803a00bc041801b00b200b4007800d02424c7427a808d00a61d0cb6e400f805e005c3b387850f12008c2c786690a1a00b4b59808307f613d4036800f00b212a42e988ca8047005c3b387890126002c038866f0c6a01b200bc059005e008c00b80290105008e013800d0172187c1ff858f02c64dd4028804a802f009c00b858f07c600340118038802f009c00696b302aa174c01581e3002e034a015c47d002e0552013c02700e206840834027801a11040b24023805e020c045966508a2039200bc1130001002e054808b00450026017975300de519a003c009000e002c00ac08100ba0042005c00901f2001e0058333000e0484008400b800e00540b88149005e128400584f9023e004200ac02f002e00540124017802e001c03a8649043606b403d9036802f001c004844300d2057c9b9808b27ba0cf401780310a62191403e871f0436005c04d400b805a18fa003c00711720042003c0090f02001c0a480210299001e003833d02e1001e04580070012022c05b8005002214cc01580571f410026019802700164de43bf877d00b2011403d8009000a00448248e1d04360554016928300d900ce9bc8006804f4de4011c029000d002e19e937903164de400386650cba0694105833d03ae4de43bf877d008601ec0058dff20a6402438880331fe6013c02d401987363df4a89801926ca142ca334019808600640128f7d2a2618341cd814900221e4c01186b5250607bc0be819280470044023848f0a5a519c0cc8192803f0ec403f401d80e2004600e8023002200d40008027092200ec04084a900d24dcc01e801f212a04ac833403d8a4643ea00fc03d021e2014452801f238a0934901401f8c3a1bc400f403da28a09348a6403b807619c40404027803a008c008803500020f8c01d867103e604c403c401d806a022c10780270002007423a4027806a022c107820d0076008c33893bd27e2008c00880350002009c00ec1310039009e8ea91bb229a459486884c30e0e08ac11880bb00ee4252011c011006a022c013820d040e083c011937f00d2018c01f937f00c601a48e791b32292457c86584c3045608c401e908e807f00fc06c90c2807f07340264023806a022c013820f002200040118474804f00d40088001011e01a49bf80bf004704ac875814f21e5004601a803f277a110c04480351c4e00fc000808b088602140eb801100ce008c013809927f249f41fb81450436045430991ff23aa45948a6934302d62044402819504c242549ac90f6806b00d4003c0c3023a001c030807323e6087c8264073838e069c81f40618186047400381412091001e0398059000d015e70e81c71f6100d603080b7000a000402b850b02f6086c09780350522387402180af265901860bd8061008600e43be932c80c3086c01a877f007100060309129004e0184894801b225a0004897806122523b3c768824d03ea071c88e9121010e4002000c061225200042288f71223a00bc89681d1012e4482000c0612252006c8008ecf1da244b400081f9223a4484003802d0ab1018602c84c700e2018480081bd045a077c897911d224201cc003406180e20184034937301be41c2030c4c7224201840ee8f71225d025e8968097011619c4221803b223a436c126912f041e) (q (ReplayFast.packedGroup 2 0x54ad6809308cd000603a800f0002002c1e080090036004c01f80aa802701ec008864503420612004c02f00ea003c000800b00fa06bc03a80bd07460dec2bd881d0066002402f883d11a603040ab86af0f4a0cd4aa781b8801f008c01483c1003a0102006c289004d002e1e0817100ea0a245ba80750782) (ReplayFast.packedGroup 1 0x3052a000c1e08171005e000c1e08059001e000401d800d014e01d401781490042006c0088005000e006494185d32c96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35486 : (runProg 6 (evenMask 217) (s35486,get4 s35486 0) p35486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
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
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h79 h80 h103 h106 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R (R Z6778 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1019,Z4418,(R Z7828 u108 108),Z1019⟩,⟨(R Z1791 u39 39),Z5336,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),Z5996,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z183,Z3737,(R (R Z6991 u64 64) u128 128),Z183⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4576,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1951,Z5453,Z1951,Z1951⟩,⟨Z2743,(R (R Z6168 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨Z502,Z4136,(R (R Z7319 u64 64) u128 128),Z502⟩,⟨Z1402,Z5092,Z1402,Z1402⟩,⟨(R u106 Z2170 106),Z5576,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2878,(R Z6424 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4262,(R (R Z7704 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5225 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5711,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6610,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z6839,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z4462,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5362,Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6030,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3774,(R Z7046 u108 108),(R u8 Z261 8)⟩,⟨(R u93 Z1286 93),Z4618,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),Z5479,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2773,Z6218,Z2773,Z2773⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4176,(R (R Z7369 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨Z1424,Z5121,Z1424,Z1424⟩,⟨Z2209,Z5604,Z2209,Z2209⟩,⟨Z2942,Z6504,Z2942,Z2942⟩⟩,⟨⟨Z923,Z4308,(R (R Z7731 u64 64) u128 128),Z923⟩,⟨(R u29 Z1555 29),(R Z5248 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5757,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3179 u64 64),(R (R (R Z6650 u64 64) u108 108) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z6863 u108 108),(R u65 Z66 65)⟩,⟨(R Z1144 u88 88),Z4499,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1847,Z5388,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6082,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3830,Z7131,(R u8 Z302 8)⟩,⟨Z1331,Z4702,Z1331,Z1331⟩,⟨(R u103 Z2027 103),Z5516,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2802,Z6274,Z2802,Z2802⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4206 u79 79),Z7517,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1468 29),Z5179,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z5646,Z2241,Z2241⟩,⟨(R u124 Z2987 124),Z6540,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z967,Z4352,(R (R Z7762 u64 64) u128 128),Z967⟩,⟨Z1606,(R Z5275 u79 79),Z1606,Z1606⟩,⟨(R (R Z2482 u108 108) u128 128),Z5807,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3258 u128 128),Z6692,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,Z6909,(R u1 Z104 1)⟩,⟨Z1193,Z4538,Z1193,Z1193⟩,⟨(R Z1894 u39 39),Z5425,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2667,Z6132,Z2667,Z2667⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3880,Z7240,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1362,(R Z5061 u79 79),Z1362,Z1362⟩,⟨(R u103 Z2059 103),Z5540,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2830 103),Z6382,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z722,(R Z4235 u79 79),(R Z7614 u108 108),Z722⟩,⟨(R u93 Z1491 93),(R Z5206 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),Z5674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3032 124),(R Z6576 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4384,(R (R Z7795 u64 64) u128 128),(R u24 Z994 24)⟩,⟨Z1725,(R Z5312 u79 79),Z1725,Z1725⟩,⟨(R u113 Z2514 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3382,(R Z6741 u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z6805 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1029,Z4424,(R (R Z7847 u64 64) u128 128),Z1029⟩,⟨Z1799,Z5341,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R Z6004 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3756,(R (R Z7008 u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4588,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1961,Z5459,Z1961,Z1961⟩,⟨Z2750,Z6182,Z2750,Z2750⟩⟩,⟨⟨(R Z506 u76 76),Z4146,Z7343,(R Z506 u76 76)⟩,⟨Z1408,Z5098,Z1408,Z1408⟩,⟨(R u106 Z2180 106),Z5582,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6432,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4270,Z7710,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5231 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5716,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6618,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,Z6846,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z4468,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5368,Z1830,Z1830⟩,⟨(R u49 Z2588 49),Z6050,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z3800,Z7060,Z281⟩,⟨(R u93 Z1299 93),Z4678,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2009 103),Z5497,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2777,Z6242,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z568 12),Z4187,(R (R Z7376 u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R Z1435 u60 60),Z5136,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2215,Z5612,Z2215,Z2215⟩,⟨(R (R Z2969 u42 42) u60 60),Z6512,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z930,Z4316,Z7739,Z930⟩,⟨(R u29 Z1565 29),(R Z5254 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5775,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3183,Z6658,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R (R (R Z6868 u64 64) u108 108) u128 128),(R u65 Z70 65)⟩,⟨Z1148,Z4512,Z1148,Z1148⟩,⟨Z1854,Z5407,Z1854,Z1854⟩,⟨Z2647,Z6092,Z2647,Z2647⟩⟩,⟨⟨(R u103 Z342 103),Z3854,(R Z7145 u108 108),(R u103 Z342 103)⟩,⟨Z1345,Z4707,Z1345,Z1345⟩,⟨Z2041,Z5521,Z2041,Z2041⟩,⟨Z2815,Z6284,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4211 u79 79),(R (R Z7545 u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z5189,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2260 12),Z5653,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2991 106),Z6548,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z979,Z4362,Z7770,Z979⟩,⟨(R u80 Z1644 80),(R Z5281 u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2496 49),Z5813,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3263,(R (R Z6708 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,Z6921,(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z4547,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5430,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2672 124),Z6140,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z421 1),Z3885,Z7255,(R u1 Z421 1)⟩,⟨Z1376,(R Z5069 u79 79),Z1376,Z1376⟩,⟨Z2067,Z5546,Z2067,Z2067⟩,⟨Z2835,(R (R Z6397 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R Z746 u16 16),(R Z4239 u79 79),(R (R Z7631 u64 64) u128 128),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5210 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z5679,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,Z6584,Z3037,Z3037⟩⟩,⟨⟨Z999,Z4399,(R Z7800 u108 108),Z999⟩,⟨(R Z1737 u42 42),Z5317,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2518 113),Z5960,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,Z6751,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,Z6829,(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),Z4430,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1818,Z5348,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R Z7017 u108 108),(R u1 Z201 1)⟩,⟨(R u24 Z1219 24),Z4603,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1967,Z5464,Z1967,Z1967⟩,⟨Z2762,Z6194,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z518 12),Z4152,Z7347,(R u12 Z518 12)⟩,⟨Z1412,Z5103,Z1412,Z1412⟩,⟨(R (R u106 Z2185 106) u108 108),Z5588,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u49 Z2895 49),Z6444,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z894,Z4280,(R Z7715 u108 108),Z894⟩,⟨(R u93 Z1531 93),(R Z5237 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z5724,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6628 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,Z6850,(R u1 Z42 1)⟩,⟨(R u24 Z1107 24),Z4476,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1834,Z5376,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6064,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z3814,(R (R Z7094 u64 64) u128 128),Z293⟩,⟨Z1321,Z4687,Z1321,Z1321⟩,⟨(R u103 Z2013 103),Z5502,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2781,Z6254,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z575 12),(R Z4192 u79 79),(R (R Z7391 u64 64) u128 128),(R u12 Z575 12)⟩,⟨Z1444,Z5152,Z1444,Z1444⟩,⟨Z2232,Z5621,Z2232,Z2232⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6520,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z934,Z4326,Z7743,Z934⟩,⟨(R u29 Z1569 29),(R Z5259 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2456 u64 64),Z5782,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z6670 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R (R Z6880 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u24 Z1153 24),Z4518,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1863,Z5413,Z1863,Z1863⟩,⟨(R Z2652 u60 60),Z6104,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3868,(R (R (R Z7157 u64 64) u108 108) u128 128),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1353,Z4716,Z1353,Z1353⟩,⟨(R u8 Z2045 8),Z5528,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2819 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4216 u79 79),(R (R Z7563 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5195 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z5659,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3016,Z6556,Z3016,Z3016⟩⟩,⟨⟨Z985,Z4368,(R Z7776 u108 108),Z985⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5299 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z5858,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z6720,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R (R Z6931 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u24 Z1202 24),Z4552,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1934,Z5438,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z6148,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4123 u79 79),Z7270,(R u65 Z446 65)⟩,⟨Z1383,Z5077,Z1383,Z1383⟩,⟨(R Z2082 u72 72),Z5553,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u24 Z2847 24),Z6408,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4248 u79 79),Z7692,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1499 93),(R Z5216 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2328 109),Z5697,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,Z6594,Z3043,Z3043⟩⟩,⟨⟨Z1003,Z4404,Z7806,Z1003⟩,⟨(R u106 Z1753 106),Z5323,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2523 49),Z5976,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,Z6762,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,Z6833,(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),Z4450,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1822,Z5357,Z1822,Z1822⟩,⟨Z2574,Z6022,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R (R Z7035 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1254,Z4608,Z1254,Z1254⟩,⟨Z1972,Z5472,Z1972,Z1972⟩,⟨Z2769,(R Z6206 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z554,Z4171,(R Z7355 u108 108),Z554⟩,⟨(R u12 Z1416 12),Z5111,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z908,Z4296,(R (R Z7722 u64 64) u128 128),Z908⟩,⟨(R u93 Z1535 93),(R Z5243 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z5743,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6636 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z6857,(R u65 Z62 65)⟩,⟨Z1140,Z4495,Z1140,Z1140⟩,⟨Z1838,Z5381,Z1838,Z1838⟩,⟨(R u113 Z2612 113),Z6072,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3820,Z7120,(R Z297 u72 72)⟩,⟨Z1327,Z4692,Z1327,Z1327⟩,⟨(R u103 Z2022 103),Z5509,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2785,(R Z6266 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z585 12),(R Z4198 u79 79),(R Z7494 u108 108),(R u12 Z585 12)⟩,⟨(R u124 Z1452 124),Z5159,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2237 u108 108),Z5641,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z2982 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z958,Z4346,(R Z7752 u108 108),Z958⟩,⟨(R u93 Z1590 93),(R Z5268 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5802,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),Z6676,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z6893,(R u1 Z100 1)⟩,⟨Z1160,Z4532,Z1160,Z1160⟩,⟨(R Z1868 u108 108),Z5419,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2660,Z6118,Z2660,Z2660⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3876,(R Z7181 u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1357,Z4731,Z1357,Z1357⟩,⟨(R u8 Z2049 8),Z5533,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2823 103),Z6362,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4230 u79 79),(R (R Z7596 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u93 Z1487 93),(R Z5199 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2315 109),Z5667,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3028 124),(R (R Z6568 u64 64) u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u24 Z990 24),Z4374,(R (R Z7786 u64 64) u128 128),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5305 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z5865,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,Z6731,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3722,Z6984,(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4568,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1943,Z5444,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6156,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4130,Z7281,(R u12 Z471 12)⟩,⟨Z1394,Z5088,Z1394,Z1394⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5558,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u24 Z2859 24),Z6416,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4254,(R Z7698 u108 108),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1503 29),(R Z5221 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z5703,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3080 124),(R Z6602 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u24 Z1007 24),Z4408,(R (R Z7816 u64 64) u128 128),(R u24 Z1007 24)⟩,⟨Z1765,Z5329,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z5988,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,Z6770,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z6793,(R u1 Z11 1)⟩,⟨Z1023,Z4419,(R (R (R Z7829 u64 64) u108 108) u128 128),Z1023⟩,⟨(R u103 Z1796 103),Z5338,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2532 49),Z5998,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3738,(R Z6994 u108 108),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1212 24),Z4583,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1953,Z5454,Z1953,Z1953⟩,⟨Z2744,Z6170,Z2744,Z2744⟩⟩,⟨⟨(R u106 Z503 106),Z4140,Z7321,(R u106 Z503 106)⟩,⟨Z1403,Z5093,Z1403,Z1403⟩,⟨(R u106 Z2171 106),Z5577,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2887 u128 128),Z6426,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4264,(R Z7705 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5226 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z5712,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6612,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z6840,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4464,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5363,Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6034,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3793,Z7051,(R u8 Z262 8)⟩,⟨(R u93 Z1287 93),Z4619,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),Z5480,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2774,Z6224,Z2774,Z2774⟩⟩,⟨⟨(R Z562 u76 76),Z4183,(R Z7370 u108 108),(R Z562 u76 76)⟩,⟨(R u12 Z1425 12),Z5123,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2210,Z5607,Z2210,Z2210⟩,⟨Z2946,(R Z6506 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z924,Z4310,Z7733,Z924⟩,⟨(R u29 Z1556 29),(R Z5249 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5759,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3180 u64 64),(R (R (R Z6652 u64 64) u108 108) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z6864 u108 108),(R u65 Z67 65)⟩,⟨(R Z1145 u88 88),Z4506,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1848,Z5403,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6084,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3843,(R (R Z7136 u64 64) u128 128),(R u8 Z305 8)⟩,⟨Z1332,Z4703,Z1332,Z1332⟩,⟨(R u103 Z2028 103),Z5517,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2805,Z6276,Z2805,Z2805⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4207 u79 79),(R (R Z7521 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1469 29),Z5181,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,Z5648,Z2247,Z2247⟩,⟨(R u124 (R u106 Z2988 106) 124),(R Z6542 u108 108),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z968,Z4353,Z7764,Z968⟩,⟨(R u24 Z1617 24),(R Z5276 u79 79),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2490 49),Z5809,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3259 u128 128),Z6696,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z6910 u108 108),(R u65 Z115 65)⟩,⟨Z1194,Z4539,Z1194,Z1194⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5426,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2668 124),Z6134,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3881,(R Z7241 u108 108),(R (R u8 Z375 8) u16 16)⟩,⟨Z1368,(R Z5063 u79 79),Z1368,Z1368⟩,⟨(R u103 Z2061 103),Z5541,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2831,Z6384,Z2831,Z2831⟩⟩,⟨⟨Z741,(R Z4236 u79 79),(R Z7616 u108 108),Z741⟩,⟨(R u93 Z1492 93),(R Z5207 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),Z5675,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3033 124),Z6578,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u24 Z995 24),Z4386,(R Z7797 u108 108),(R u24 Z995 24)⟩,⟨(R Z1733 u42 42),Z5313,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2515 113),Z5954,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3392,(R (R Z6747 u64 64) u128 128),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6807,(R u65 Z21 65)⟩,⟨Z1030,Z4426,(R (R Z7848 u64 64) u128 128),Z1030⟩,⟨(R u103 Z1808 103),Z5342,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z6006,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3758,(R Z7009 u108 108),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1216 24),Z4599,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1962,Z5460,Z1962,Z1962⟩,⟨Z2752,Z6184,Z2752,Z2752⟩⟩,⟨⟨Z512,Z4147,Z7344,Z512⟩,⟨Z1409,Z5100,Z1409,Z1409⟩,⟨(R u106 Z2182 106),Z5583,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6434,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4272,(R (R Z7711 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5233 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5719,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6620,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R (R Z6847 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1095,Z4470,Z1095,Z1095⟩,⟨Z1831,Z5369,Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z6052,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,Z3810,(R Z7061 u108 108),Z282⟩,⟨Z1304,Z4679,Z1304,Z1304⟩,⟨(R u103 Z2010 103),Z5498,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2778,Z6244,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z569 12),Z4188,(R Z7381 u108 108),(R u12 Z569 12)⟩,⟨Z1440,Z5138,Z1440,Z1440⟩,⟨Z2229,Z5613,Z2229,Z2229⟩,⟨(R (R Z2970 u42 42) u60 60),Z6514,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z931,Z4318,(R (R Z7740 u64 64) u128 128),Z931⟩,⟨(R u29 Z1566 29),(R Z5256 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z5777,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3205 u128 128),Z6660,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z6872,(R u65 Z71 65)⟩,⟨(R u24 Z1149 24),Z4514,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1856,Z5408,Z1856,Z1856⟩,⟨(R Z2649 u60 60),(R (R Z6098 u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3855,(R (R Z7151 u64 64) u128 128),(R u103 Z345 103)⟩,⟨Z1347,Z4708,Z1347,Z1347⟩,⟨Z2042,Z5522,Z2042,Z2042⟩,⟨(R u103 Z2816 103),Z6288,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4212 u79 79),(R Z7550 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),Z5192,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z5654,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2992 106),Z6550,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z980,Z4364,Z7771,Z980⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5283 u79 79),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2499 49),Z5816,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3317,(R (R Z6712 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,Z6924,(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z4548,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5432,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2673,(R Z6142 u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R (R Z7256 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1380,(R Z5071 u79 79),Z1380,Z1380⟩,⟨Z2068,Z5547,Z2068,Z2068⟩,⟨Z2840,(R (R Z6398 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),(R Z4240 u79 79),Z7688,(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5211 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2324 109),Z5693,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,Z6586,Z3038,Z3038⟩⟩,⟨⟨(R u24 Z1000 24),Z4400,(R Z7801 u108 108),(R u24 Z1000 24)⟩,⟨(R u106 Z1749 106),Z5318,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2519 113),Z5962,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,Z6753,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z6830,(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),Z4434,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1819,Z5352,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6014,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7020 u108 108),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4604,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1968,Z5468,Z1968,Z1968⟩,⟨Z2763,Z6200,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z519 12),Z4155,Z7348,(R u12 Z519 12)⟩,⟨Z1413,Z5105,Z1413,Z1413⟩,⟨(R (R u106 Z2186 106) u108 108),Z5593,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u49 Z2907 49),(R (R Z6445 u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z905,Z4292,(R Z7716 u108 108),Z905⟩,⟨(R u93 Z1532 93),(R Z5238 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z5739,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6630 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z6854,(R u1 Z43 1)⟩,⟨(R u24 Z1108 24),Z4478,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1835,Z5377,Z1835,Z1835⟩,⟨(R u113 Z2603 113),Z6066,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3816,(R Z7100 u108 108),(R Z294 u72 72)⟩,⟨Z1322,Z4688,Z1322,Z1322⟩,⟨(R u103 Z2015 103),Z5504,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2782,Z6256,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z579 12),(R Z4194 u79 79),(R (R Z7394 u64 64) u128 128),(R u12 Z579 12)⟩,⟨(R u124 Z1446 124),Z5153,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2234,Z5623,Z2234,Z2234⟩,⟨(R u124 Z2976 124),Z6524,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z936,Z4332,(R (R Z7747 u64 64) u128 128),Z936⟩,⟨(R u93 Z1580 93),(R Z5262 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u16 16),Z5784,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R (R Z6672 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R (R Z6882 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u24 Z1154 24),Z4519,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1865 u108 108),Z5414,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2653 u60 60),Z6106,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3873,Z7175,(R u8 Z357 8)⟩,⟨Z1354,Z4719,Z1354,Z1354⟩,⟨(R u8 Z2046 8),Z5530,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2820,Z6350,Z2820,Z2820⟩⟩,⟨⟨(R Z694 u16 16),(R Z4218 u79 79),Z7578,(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5196 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z5661,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3018,Z6562,Z3018,Z3018⟩⟩,⟨⟨Z986,Z4369,(R Z7780 u108 108),Z986⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5301 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z5859,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,Z6723,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,Z6946,(R u65 Z129 65)⟩,⟨(R u24 Z1203 24),Z4555,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1936,Z5439,Z1936,Z1936⟩,⟨(R u49 Z2693 49),Z6150,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4124 u79 79),(R (R Z7271 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1388,Z5078,Z1388,Z1388⟩,⟨Z2083,Z5554,Z2083,Z2083⟩,⟨Z2852,Z6410,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4250 u79 79),Z7694,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1500,(R Z5217 u79 79),Z1500,Z1500⟩,⟨Z2329,Z5698,Z2329,Z2329⟩,⟨Z3044,Z6596,Z3044,Z3044⟩⟩,⟨⟨Z1004,Z4405,(R (R Z7807 u64 64) u128 128),Z1004⟩,⟨(R u106 Z1755 106),Z5326,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2524 49),Z5978,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R (R Z6763 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,Z6834,(R u65 Z29 65)⟩,⟨Z1042,Z4451,Z1042,Z1042⟩,⟨Z1823,Z5358,Z1823,Z1823⟩,⟨Z2575,Z6024,Z2575,Z2575⟩⟩,⟨⟨Z244,Z3767,Z7037,Z244⟩,⟨(R u29 Z1255 29),Z4614,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5475,Z1974,Z1974⟩,⟨Z2770,Z6210,Z2770,Z2770⟩⟩,⟨⟨Z558,Z4172,Z7360,Z558⟩,⟨Z1418,Z5113,Z1418,Z1418⟩,⟨Z2197,Z5598,Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z6498,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z920,Z4298,Z7724,Z920⟩,⟨(R u93 Z1536 93),(R Z5245 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z5748,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R Z6638 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z6858,(R u65 Z63 65)⟩,⟨Z1141,Z4496,Z1141,Z1141⟩,⟨Z1840,Z5384,Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R Z6074 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3823,(R Z7121 u108 108),Z298⟩,⟨Z1328,Z4694,Z1328,Z1328⟩,⟨(R u103 Z2024 103),Z5510,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2786,(R Z6268 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4200 u79 79),Z7495,(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1454 124),Z5161,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2238 u108 108),Z5642,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2983 124),Z6534,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z959,Z4348,(R (R (R Z7753 u64 64) u108 108) u128 128),Z959⟩,⟨(R u93 Z1592 93),(R Z5271 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5803,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z6678,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3652,(R Z6894 u108 108),(R u1 Z101 1)⟩,⟨Z1167,Z4534,Z1167,Z1167⟩,⟨(R Z1869 u108 108),Z5420,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2662 124),Z6120,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3877,(R (R Z7187 u64 64) u128 128),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1358,Z4732,Z1358,Z1358⟩,⟨(R u8 Z2050 8),Z5536,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2827 103),Z6366,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4231 u79 79),(R (R Z7604 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u93 Z1488 93),(R Z5202 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),Z5668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3029 124),Z6570,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z991,Z4378,(R (R Z7790 u64 64) u128 128),Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5306 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z5868,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,Z6732,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3724,(R Z6985 u108 108),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 Z1208 24),Z4571,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1945,Z5448,Z1945,Z1945⟩,⟨Z2731,Z6160,Z2731,Z2731⟩⟩,⟨⟨Z491,Z4132,(R (R Z7282 u64 64) u128 128),Z491⟩,⟨Z1395,Z5089,Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z5572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z6418,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4256,Z7700,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R Z5222 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z5704,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3082 124),(R Z6604 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u24 Z1008 24),Z4414,(R Z7821 u108 108),(R u24 Z1008 24)⟩,⟨(R Z1786 u39 39),Z5330,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),Z5990,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,Z6771,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6795,(R u1 Z18 1)⟩,⟨Z1024,Z4420,(R (R (R Z7831 u64 64) u108 108) u128 128),Z1024⟩,⟨(R u103 Z1797 103),Z5339,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2549 113),Z6000,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3739,Z6999,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4584,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1956,Z5455,Z1956,Z1956⟩,⟨Z2748,Z6172,Z2748,Z2748⟩⟩,⟨⟨(R u106 Z504 106),Z4142,Z7328,(R u106 Z504 106)⟩,⟨Z1406,Z5096,Z1406,Z1406⟩,⟨(R u106 Z2172 106),Z5579,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6428,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4266,Z7707,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),(R Z5229 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),Z5713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6614,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3569,(R Z6841 u108 108),Z35⟩,⟨(R u93 Z1077 93),Z4466,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5364,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6038,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3794,Z7055,(R u8 Z263 8)⟩,⟨(R u93 Z1292 93),Z4620,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),Z5494,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2775,(R (R Z6232 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4184,Z7371,(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1427 12),Z5128,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2211,Z5608,Z2211,Z2211⟩,⟨Z2964,(R Z6508 u108 108),Z2964,Z2964⟩⟩,⟨⟨Z926,Z4312,(R Z7734 u108 108),Z926⟩,⟨(R u29 Z1557 29),(R Z5252 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5760,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3181 u64 64),Z6654,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z6866 u108 108),(R u65 Z68 65)⟩,⟨Z1146,Z4508,Z1146,Z1146⟩,⟨Z1850,Z5404,Z1850,Z1850⟩,⟨Z2626,Z6086,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z308 8),Z3847,Z7139,(R u8 Z308 8)⟩,⟨Z1336,Z4704,Z1336,Z1336⟩,⟨(R u103 Z2029 103),Z5519,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2810 u39 39),Z6278,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4208 u79 79),(R (R Z7530 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),Z5182,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2249 12),Z5649,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2989 106),(R Z6544 u108 108),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z969,Z4354,(R (R Z7765 u64 64) u128 128),Z969⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5279 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z5810,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3260 u128 128),(R (R Z6700 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,Z6915,(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z4540,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1905 109),Z5427,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2669 124),Z6136,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,Z7243,(R u1 Z414 1)⟩,⟨Z1369,(R Z5064 u79 79),Z1369,Z1369⟩,⟨(R u103 Z2062 103),Z5542,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2832 103),Z6386,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z742,(R Z4237 u79 79),(R (R (R Z7617 u64 64) u108 108) u128 128),Z742⟩,⟨(R u93 Z1493 93),(R Z5208 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),Z5676,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3034 124),Z6580,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u24 Z996 24),Z4388,(R Z7798 u108 108),(R u24 Z996 24)⟩,⟨Z1735,Z5315,Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z5956,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,Z6748,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z6811 u108 108),(R u65 Z22 65)⟩,⟨Z1031,Z4427,Z1031,Z1031⟩,⟨(R u103 Z1809 103),Z5346,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6008,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3759,Z7011,(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4600,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1963,Z5462,Z1963,Z1963⟩,⟨Z2754,Z6190,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z513 12),Z4148,Z7345,(R u12 Z513 12)⟩,⟨Z1410,Z5101,Z1410,Z1410⟩,⟨(R (R u106 Z2183 106) u108 108),Z5586,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6436,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4274,(R Z7712 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),(R Z5234 u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5721,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3105,Z6624,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,Z6848,(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),Z4471,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1832,Z5372,Z1832,Z1832⟩,⟨(R u49 Z2590 49),Z6058,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3811,Z7064,Z290⟩,⟨Z1307,Z4680,Z1307,Z1307⟩,⟨(R u103 Z2011 103),Z5499,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2779,Z6250,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z573 12),(R Z4190 u79 79),(R (R (R Z7382 u64 64) u108 108) u128 128),(R u12 Z573 12)⟩,⟨Z1441,Z5148,Z1441,Z1441⟩,⟨Z2230,Z5615,Z2230,Z2230⟩,⟨(R (R Z2972 u42 42) u60 60),Z6516,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z932,Z4320,(R Z7741 u108 108),Z932⟩,⟨(R u29 Z1567 29),(R Z5257 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5778,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3206 u128 128),Z6664,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R (R Z6873 u64 64) u128 128),Z88⟩,⟨(R u24 Z1151 24),Z4515,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1857,Z5410,Z1857,Z1857⟩,⟨(R Z2650 u60 60),(R (R Z6100 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3861,(R Z7154 u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨Z1348,Z4714,Z1348,Z1348⟩,⟨(R u8 Z2043 8),Z5526,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2817,(R (R Z6289 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4214 u79 79),(R (R (R Z7551 u64 64) u108 108) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5193 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2298 45),Z5657,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2999,Z6552,Z2999,Z2999⟩⟩,⟨⟨Z983,Z4366,Z7774,Z983⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5284 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2502 49),Z5855,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,Z6713,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R Z6925 u108 108),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z4550,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1924,Z5433,Z1924,Z1924⟩,⟨(R u124 Z2674 124),(R Z6144 u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3927,(R (R Z7264 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1381,(R Z5072 u79 79),Z1381,Z1381⟩,⟨Z2070,Z5549,Z2070,Z2070⟩,⟨Z2841,(R (R Z6400 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),(R Z4246 u79 79),Z7689,(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5212 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),Z5694,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,Z6588,Z3041,Z3041⟩⟩,⟨⟨(R u24 Z1001 24),Z4402,(R (R (R Z7802 u64 64) u108 108) u128 128),(R u24 Z1001 24)⟩,⟨Z1750,Z5321,Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z5966,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,Z6756,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z6831,(R u65 Z26 65)⟩,⟨(R Z1038 u88 88),Z4446,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1820,Z5353,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z6016,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R (R (R Z7021 u64 64) u108 108) u128 128),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4606,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1969,Z5469,Z1969,Z1969⟩,⟨Z2764,Z6202,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z522 12),Z4156,Z7351,(R u12 Z522 12)⟩,⟨Z1414,Z5106,Z1414,Z1414⟩,⟨(R u106 Z2187 106),Z5594,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2921 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z906,Z4294,(R (R (R Z7717 u64 64) u108 108) u128 128),Z906⟩,⟨(R u93 Z1533 93),(R Z5241 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z5741,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6632 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R (R Z6855 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u24 Z1111 24),Z4490,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1836,Z5378,Z1836,Z1836⟩,⟨(R u113 Z2604 113),Z6068,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3817,(R (R Z7106 u64 64) u128 128),(R Z295 u72 72)⟩,⟨Z1323,Z4690,Z1323,Z1323⟩,⟨(R u103 Z2016 103),Z5505,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2783,Z6260,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z580 12),(R Z4195 u79 79),(R (R Z7396 u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u124 Z1448 124),Z5155,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2235,Z5638,Z2235,Z2235⟩,⟨(R u106 Z2978 106),Z6528,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z941,Z4334,(R Z7748 u108 108),Z941⟩,⟨(R u93 Z1581 93),(R Z5264 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5785,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,Z6673,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z6883 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),Z4530,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1866 u108 108),Z5417,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2654 u60 60),Z6108,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3874,Z7177,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1355,Z4720,Z1355,Z1355⟩,⟨Z2047,Z5531,Z2047,Z2047⟩,⟨(R u103 Z2821 103),Z6352,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4219 u79 79),Z7582,(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5197 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z5663,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3023 u60 60),Z6564,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z988,Z4370,(R (R (R Z7781 u64 64) u108 108) u128 128),Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5302 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z5862,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z6724 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R (R Z6958 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4556,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1937,Z5442,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6152,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,Z4126,(R Z7276 u108 108),Z455⟩,⟨Z1391,Z5082,Z1391,Z1391⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5555,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u24 Z2853 24),Z6412,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4251 u79 79),Z7695,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1501 29),(R Z5218 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5700,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,(R (R Z6598 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z1005,Z4406,Z7808,Z1005⟩,⟨(R u106 Z1756 106),Z5327,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2525 49),Z5980,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,Z6768,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3559,Z6836,(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z4452,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5359,Z1824,Z1824⟩,⟨(R u49 Z2576 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3771,Z7042,Z247⟩,⟨Z1278,Z4615,Z1278,Z1278⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨Z2771,Z6212,Z2771,Z2771⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4174,(R (R Z7361 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R u12 Z1419 12),Z5114,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2198,Z5599,Z2198,Z2198⟩,⟨(R u113 Z2934 113),Z6500,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z921,Z4300,(R (R Z7726 u64 64) u128 128),Z921⟩,⟨Z1553,(R Z5246 u79 79),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z5749,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3175,(R Z6640 u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z6861,(R u65 Z64 65)⟩,⟨(R Z1142 u88 88),Z4497,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1842,Z5385,Z1842,Z1842⟩,⟨(R u113 Z2614 113),Z6078,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3824,(R (R Z7127 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1329,Z4695,Z1329,Z1329⟩,⟨(R u103 Z2025 103),Z5511,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2787,Z6270,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4202 u79 79),(R (R Z7500 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u124 Z1457 124),Z5163,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2239 u108 108),Z5643,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6536,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨Z960,Z4350,Z7757,Z960⟩,⟨(R u93 Z1594 93),(R Z5272 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2470 80),Z5805,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3235 u64 64),Z6680,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3653,Z6903,(R u1 Z102 1)⟩,⟨Z1187,Z4535,Z1187,Z1187⟩,⟨(R Z1870 u108 108),Z5421,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2663 124),Z6128,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u8 Z366 8),Z3878,Z7221,(R u8 Z366 8)⟩,⟨Z1359,(R Z5058 u79 79),Z1359,Z1359⟩,⟨(R u103 Z2057 103),Z5537,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2828,Z6368,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z712 80),(R Z4232 u79 79),Z7607,(R u80 Z712 80)⟩,⟨(R u93 Z1489 93),(R Z5203 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2317 109),Z5670,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3030 124),Z6572,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z992,Z4379,Z7792,Z992⟩,⟨Z1712,(R Z5308 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z5871,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z6737,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3733,Z6987,(R u8 Z160 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4572,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1946,Z5449,Z1946,Z1946⟩,⟨Z2734,Z6164,Z2734,Z2734⟩⟩,⟨⟨(R u106 Z492 106),Z4134,(R (R Z7289 u64 64) u128 128),(R u106 Z492 106)⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z5573,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,Z6420,Z2869,Z2869⟩⟩,⟨⟨Z830,Z4258,Z7702,Z830⟩,⟨(R u29 Z1505 29),(R Z5223 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z5707,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3087 124),Z6606,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1017,Z4415,(R (R (R Z7822 u64 64) u108 108) u128 128),Z1017⟩,⟨(R Z1788 u39 39),Z5334,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2529 49),Z5992,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,(R Z6772 u108 108),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R Z6799 u108 108),(R u65 Z19 65)⟩,⟨Z1025,Z4422,(R (R Z7841 u64 64) u128 128),Z1025⟩,⟨(R u103 Z1798 103),Z5340,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),(R Z6002 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3741,(R (R Z7000 u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u24 Z1214 24),Z4587,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1957,Z5458,Z1957,Z1957⟩,⟨Z2749,Z6180,Z2749,Z2749⟩⟩,⟨⟨(R u106 Z505 106),Z4144,(R (R Z7331 u64 64) u128 128),(R u106 Z505 106)⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨(R u106 Z2179 106),Z5580,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2889 u88 88),Z6430,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4268,Z7709,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5230 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),Z5715,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6616,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z6842,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z4467,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,Z5367,Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z6046,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,Z3795,Z7057,Z267⟩,⟨(R u93 Z1293 93),Z4675,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2008 103),Z5495,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2776,Z6238,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z567 12),Z4186,Z7372,(R u12 Z567 12)⟩,⟨(R u12 Z1430 12),Z5134,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2212,Z5611,Z2212,Z2212⟩,⟨(R (R Z2967 u42 42) u60 60),Z6510,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z927,Z4314,Z7735,Z927⟩,⟨(R u29 Z1564 29),(R Z5253 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z5774,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3182 u64 64),Z6656,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R Z6867 u108 108),(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),Z4510,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1851,Z5406,Z1851,Z1851⟩,⟨Z2628,Z6088,Z2628,Z2628⟩⟩,⟨⟨(R Z326 u39 39),Z3852,(R (R Z7144 u64 64) u128 128),(R Z326 u39 39)⟩,⟨Z1337,Z4706,Z1337,Z1337⟩,⟨Z2030,Z5520,Z2030,Z2030⟩,⟨(R Z2813 u39 39),Z6280,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4210 u79 79),(R (R Z7538 u64 64) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),Z5188,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2251 12),Z5652,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2990,Z6546,Z2990,Z2990⟩⟩,⟨⟨Z970,Z4356,(R Z7769 u108 108),Z970⟩,⟨(R u80 Z1638 80),(R Z5280 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2495 49),Z5812,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u128 128),(R (R Z6706 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R (R Z6916 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z4546,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z1906 109),Z5429,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2671 124),Z6138,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R (R Z7247 u64 64) u128 128),(R u1 Z420 1)⟩,⟨Z1370,(R Z5067 u79 79),Z1370,Z1370⟩,⟨(R u103 Z2064 103),Z5545,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2833 103),Z6392,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4238 u79 79),(R (R Z7626 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5209 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),Z5678,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3035 124),Z6582,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z998,Z4398,(R Z7799 u108 108),Z998⟩,⟨(R Z1736 u42 42),Z5316,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2517 113),Z5958,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,Z6750,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R (R Z6817 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1035,Z4428,Z1035,Z1035⟩,⟨Z1815,Z5347,Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6010,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R (R Z7015 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4602,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1966,Z5463,Z1966,Z1966⟩,⟨Z2757,Z6192,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z516 12),Z4151,(R Z7346 u108 108),(R u12 Z516 12)⟩,⟨Z1411,Z5102,Z1411,Z1411⟩,⟨(R (R u106 Z2184 106) u108 108),Z5587,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2893,Z6440,Z2893,Z2893⟩⟩,⟨⟨Z883,Z4276,(R Z7713 u108 108),Z883⟩,⟨(R u93 Z1530 93),(R Z5235 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),Z5723,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6626 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R Z6849 u108 108),(R u1 Z41 1)⟩,⟨(R u24 Z1099 24),Z4474,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1833,Z5373,Z1833,Z1833⟩,⟨(R u49 Z2591 49),Z6062,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z291,Z3813,(R (R Z7067 u64 64) u128 128),Z291⟩,⟨Z1315,Z4686,Z1315,Z1315⟩,⟨(R u103 Z2012 103),Z5501,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2780,Z6252,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z574 12),(R Z4191 u79 79),(R (R Z7387 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u124 Z1443 124),Z5151,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2231,Z5616,Z2231,Z2231⟩,⟨(R u124 Z2973 124),Z6518,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z933,Z4324,Z7742,Z933⟩,⟨(R u29 Z1568 29),(R Z5258 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z5781,Z2435,Z2435⟩,⟨(R Z3207 u128 128),Z6668,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R (R Z6877 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u24 Z1152 24),Z4516,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1860,Z5411,Z1860,Z1860⟩,⟨Z2651,Z6102,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z354 8),Z3866,(R Z7156 u108 108),(R u8 Z354 8)⟩,⟨Z1349,Z4715,Z1349,Z1349⟩,⟨Z2044,Z5527,Z2044,Z2044⟩,⟨Z2818,(R (R Z6290 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z671,(R Z4215 u79 79),(R (R Z7560 u64 64) u128 128),Z671⟩,⟨(R u29 Z1477 29),(R Z5194 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),Z5658,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3011,Z6554,Z3011,Z3011⟩⟩,⟨⟨Z984,Z4367,(R (R Z7775 u64 64) u128 128),Z984⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5298 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z5856,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6714,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,Z6927,(R u65 Z127 65)⟩,⟨Z1200,Z4551,Z1200,Z1200⟩,⟨Z1927,Z5434,Z1927,Z1927⟩,⟨Z2677,Z6146,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),(R Z4122 u79 79),(R Z7265 u108 108),(R u65 Z441 65)⟩,⟨Z1382,Z5073,Z1382,Z1382⟩,⟨Z2073,Z5550,Z2073,Z2073⟩,⟨(R u24 Z2844 24),Z6406,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4247 u79 79),(R Z7690 u108 108),(R u80 Z819 80)⟩,⟨(R u93 Z1498 93),(R Z5213 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2326 109),Z5696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,Z6592,Z3042,Z3042⟩⟩,⟨⟨(R u24 Z1002 24),Z4403,Z7803,(R u24 Z1002 24)⟩,⟨(R u106 Z1752 106),Z5322,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2522,Z5974,Z2522,Z2522⟩,⟨Z3454,(R Z6757 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R Z6832 u108 108),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),Z4448,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1821,Z5354,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6018,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R (R Z7030 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u24 Z1223 24),Z4607,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1971,Z5471,Z1971,Z1971⟩,⟨Z2768,Z6204,Z2768,Z2768⟩⟩,⟨⟨Z531,Z4167,(R (R Z7352 u64 64) u128 128),Z531⟩,⟨Z1415,Z5109,Z1415,Z1415⟩,⟨(R (R u106 Z2188 106) u108 108),Z5596,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u113 Z2927 113),Z6494,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z907,Z4295,Z7718,Z907⟩,⟨(R u93 Z1534 93),(R Z5242 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z5742,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6634 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z6856 u108 108),(R u1 Z45 1)⟩,⟨Z1114,Z4494,Z1114,Z1114⟩,⟨Z1837,Z5380,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z6070,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3818,Z7118,(R Z296 u72 72)⟩,⟨Z1324,Z4691,Z1324,Z1324⟩,⟨(R u103 Z2021 103),Z5508,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2784,Z6264,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z581 12),(R Z4196 u79 79),Z7490,(R u12 Z581 12)⟩,⟨Z1450,Z5156,Z1450,Z1450⟩,⟨(R Z2236 u108 108),Z5639,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2979,(R (R Z6530 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z957,Z4336,(R Z7749 u108 108),Z957⟩,⟨(R u93 Z1583 93),(R Z5267 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5788,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),Z6674,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,Z6890,(R u1 Z99 1)⟩,⟨(R u24 Z1158 24),Z4531,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1867,Z5418,Z1867,Z1867⟩,⟨(R u124 Z2659 124),Z6114,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3875,Z7180,(R u8 Z360 8)⟩,⟨Z1356,Z4730,Z1356,Z1356⟩,⟨(R u8 Z2048 8),Z5532,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2822,Z6360,Z2822,Z2822⟩⟩,⟨⟨Z696,(R Z4220 u79 79),(R (R Z7587 u64 64) u128 128),Z696⟩,⟨(R u93 Z1486 93),(R Z5198 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z5666,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3026 124),(R (R Z6566 u64 64) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z989,Z4372,Z7785,Z989⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5303 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z5864,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3331,(R (R Z6730 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R (R Z6970 u64 64) u128 128),Z141⟩,⟨(R u24 Z1205 24),Z4567,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1940,Z5443,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6154,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4128,(R (R (R Z7277 u64 64) u108 108) u128 128),Z459⟩,⟨Z1392,Z5086,Z1392,Z1392⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5557,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u24 Z2856 24),Z6414,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R Z4252 u79 79),(R (R Z7696 u64 64) u128 128),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u29 Z1502 29),(R Z5220 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z5701,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,(R (R Z6600 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u24 Z1006 24),Z4407,(R (R Z7811 u64 64) u128 128),(R u24 Z1006 24)⟩,⟨Z1761,Z5328,Z1761,Z1761⟩,⟨(R u49 Z2526 49),Z5986,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,Z6769,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R (R Z6838 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1065,Z4456,Z1065,Z1065⟩,⟨Z1825,Z5361,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3773,Z7045,(R u8 Z250 8)⟩,⟨(R u93 Z1281 93),Z4616,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5477,Z1976,Z1976⟩,⟨Z2772,Z6214,Z2772,Z2772⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4175,(R Z7363 u108 108),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1421 12),Z5117,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2199,Z5602,Z2199,Z2199⟩,⟨(R u113 Z2939 113),Z6502,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z922,Z4306,(R (R Z7729 u64 64) u128 128),Z922⟩,⟨(R u29 Z1554 29),(R Z5247 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z5755,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3176,(R Z6648 u108 108),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R Z6862 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),Z4498,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1845,Z5386,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6080,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3825,Z7128,Z300⟩,⟨Z1330,Z4696,Z1330,Z1330⟩,⟨(R u103 Z2026 103),Z5515,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2796,Z6272,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4203 u79 79),Z7516,(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1460 u76 76),Z5164,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2240 u108 108),Z5645,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6538,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z962,Z4351,(R (R Z7758 u64 64) u128 128),Z962⟩,⟨(R Z1604 u79 79),(R Z5273 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u80 Z2476 80),Z5806,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3237,(R (R Z6688 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3654,Z6906,(R u1 Z103 1)⟩,⟨Z1191,Z4536,Z1191,Z1191⟩,⟨Z1871,Z5422,Z1871,Z1871⟩,⟨(R u124 Z2665 124),Z6130,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3879,Z7238,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1360,(R Z5059 u79 79),Z1360,Z1360⟩,⟨(R u103 Z2058 103),Z5538,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2829 103),Z6378,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z715,(R Z4234 u79 79),(R (R Z7611 u64 64) u128 128),Z715⟩,⟨(R u93 Z1490 93),(R Z5204 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z5671,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3031 124),(R Z6574 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z993,Z4380,(R (R Z7793 u64 64) u128 128),Z993⟩,⟨Z1724,(R Z5309 u79 79),Z1724,Z1724⟩,⟨(R u113 Z2513 113),Z5930,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3341,Z6740,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3735,Z6989,(R u12 Z161 12)⟩,⟨(R u24 Z1210 24),Z4575,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1948,Z5450,Z1948,Z1948⟩,⟨Z2736,(R (R Z6166 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u106 Z495 106),Z4135,Z7309,(R u106 Z495 106)⟩,⟨Z1400,Z5091,Z1400,Z1400⟩,⟨(R u109 Z2128 109),Z5575,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,(R Z6422 u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4260,Z7703,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5224 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),Z5708,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3093 124),Z6608,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1018,Z4416,(R (R (R Z7826 u64 64) u108 108) u128 128),Z1018⟩,⟨Z1789,Z5335,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z5994,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z6777,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35486 ok35486)
