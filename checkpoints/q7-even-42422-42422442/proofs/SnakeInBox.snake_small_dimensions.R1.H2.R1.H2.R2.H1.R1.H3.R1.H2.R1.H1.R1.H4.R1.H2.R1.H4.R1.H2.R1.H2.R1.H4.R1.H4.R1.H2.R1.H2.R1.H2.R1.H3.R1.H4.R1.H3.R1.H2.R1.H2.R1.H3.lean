import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s20876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139401121836) (lf 57349) (lf 57349)) (node (lf 1450149) (lf 8265105209906579554348) (lf 1450149) (lf 1450149)) (node (lf 102762089264516544363790356) (lf 81373255860236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 210014640652350)) (node (node (lf 1122313) (lf 702640708586242064) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 1130512367248523272) (lf 4362477585) (lf 4362477585)) (node (lf 778333) (lf 135253084520516) (lf 778333) (lf 778333)) (lf 3408175)) (node (node (lf 26939175854093) (lf 963856087935844376) (lf 26939175854093) (lf 26939175854093)) (node (lf 1441187619047702576) (lf 1130512368188047382) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 942147) (lf 3342697)) (node (node (lf 48929945329673) (lf 954848888547082268) (lf 48929945329673) (lf 48929945329673)) (node (lf 128107132035271) (lf 1130522265537675312) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 95668450738200))) (node (node (node (lf 1335435) (lf 1008901980485607470) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 7896161322331974303790) (lf 11745452171) (lf 11745452171)) (node (lf 8117540287063797563540) (lf 130851414065166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3449251)) (node (node (lf 2885804043) (lf 7379400270195359711248) (lf 2885804043) (lf 2885804043)) (node (lf 11363716799950764785684) (lf 738675560435449868) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510321749) (lf 135255500439656) (lf 6510321749) (lf 6510321749)) (lf 3473729)) (node (node (lf 114910844559497) (lf 95661001654296) (lf 114910844559497) (lf 114910844559497)) (node (lf 11953940559313576148996) (lf 13288824902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7852630117) (lf 3416479)) (node (node (lf 990895282651873428) (lf 8265096193911231774748) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15906611409) (lf 1130534361507938372) (lf 15906611409) (lf 15906611409)) (lf 7315726417) (lf 116561319460888))) (node (node (node (lf 9463472261) (lf 13086752822) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 116553870213174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441748167) (lf 108861718052886) (lf 119311441748167) (lf 119311441748167)) (lf 3408145)) (node (node (lf 95118293082253) (lf 7895981161854204739600) (lf 95118293082253) (lf 95118293082253)) (node (lf 2056381) (lf 1130484879860072462) (lf 2056381) (lf 2056381)) (node (lf 778327) (lf 1153055656837546032) (lf 778327) (lf 778327)) (lf 3457353)) (node (node (lf 46732801155093) (lf 123151745286168) (lf 46732801155093) (lf 46732801155093)) (node (lf 13490512007) (lf 2097307) (lf 13490512007) (lf 13490512007)) (lf 7986815079) (lf 702640711203520528)) (node (node (lf 417827) (lf 954849988058710046) (lf 417827) (lf 417827)) (node (lf 130856783577286) (lf 1130522267685158992) (lf 130856783577286) (lf 130856783577286)) (lf 7852433461) (lf 85766403784732))) (node (node (node (lf 2617368583) (lf 123151745286179) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221903) (lf 698134917183275016) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332287348761) (lf 127554489745446) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 87420906365063) (lf 900799095143661584) (lf 87420906365063) (lf 87420906365063)) (node (lf 499757) (lf 1062934733740933134) (lf 499757) (lf 499757)) (lf 123710025179345) (lf 3408225)) (node (node (lf 47830836387863) (lf 6420241642551826022428) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933703852101) (lf 1130512369261789222) (lf 48933703852101) (lf 48933703852101)) (lf 16040911015) (lf 954852740864573456)) (node (node (lf 10847144912193109418018) (lf 783720897457799212) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14027399313) (lf 7674476113383164837896) (lf 14027399313) (lf 14027399313)) (lf 2023657) (lf 107212987432990)))) (node (node (node (node (lf 286727) (lf 1008900885470511148) (lf 286727) (lf 286727)) (node (lf 15637717129) (lf 963865983540690990) (lf 15637717129) (lf 15637717129)) (node (lf 134704738771155) (lf 127552744914956) (lf 134704738771155) (lf 134704738771155)) (lf 3162371)) (node (node (lf 9740205138888510980100) (lf 79168327057424) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686289) (lf 1044920334828765192) (lf 11879686289) (lf 11879686289)) (node (lf 778267) (lf 127556637229126) (lf 778267) (lf 778267)) (lf 3359031)) (node (node (lf 44533509398543) (lf 86865042718744) (lf 44533509398543) (lf 44533509398543)) (node (lf 175926223028272) (lf 1071941933532561430) (lf 175926223028272) (lf 175926223028272)) (lf 1876163) (lf 3457393)) (node (node (lf 237595) (lf 900805692213346332) (lf 237595) (lf 237595)) (node (lf 119311039013061) (lf 1130534360165761072) (lf 119311039013061) (lf 119311039013061)) (lf 7449927727) (lf 4496719896))) (node (node (node (lf 1089541) (lf 13086752820) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 123151745204276) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834291348) (lf 90169885884436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178761)) (node (node (lf 1155085) (lf 6346391609265000529936) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 882790748511567884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 135255903092846) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 936845489248256140) (lf 4295393304) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 15369576645) (lf 14496784472) (lf 15369576645) (lf 15369576645)) (lf 7852564517) (lf 3539325)) (node (node (lf 10551816850382935736334) (lf 7379472335485979164702) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15906414733) (lf 140754334285892) (lf 15906414733) (lf 15906414733)) (lf 1657385143260479536) (lf 123151745310744))) (node (node (node (lf 11074117765) (lf 116553870237750) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 1008916274136809526) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881943) (lf 96768029491236) (lf 122610110881943) (lf 122610110881943)) (lf 3277077)) (node (node (lf 11610988677) (lf 7379481334988652527632) (lf 11610988677) (lf 11610988677)) (node (lf 1400987) (lf 738675560569667598) (lf 1400987) (lf 1400987)) (lf 1843423) (lf 3391829)) (node (node (lf 83418980840614172431630340) (lf 963886874261880856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8486466154191170060422) (lf 792723704772952100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927751) (lf 774708755769425936)) (node (node (lf 1466531) (lf 954849988058726430) (lf 1466531) (lf 1466531)) (node (lf 130856783495310) (lf 1130534362313244752) (lf 130856783495310) (lf 130856783495310)) (lf 134706416615636) (lf 954852741669879836))) (node (node (node (lf 4765048839) (lf 954873085252239432) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 1130484879457419272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 108863462883376) (lf 48933972287513) (lf 48933972287513)) (lf 3309861)) (node (node (lf 10671497359) (lf 7822320286348798918672) (lf 10671497359) (lf 10671497359)) (node (lf 1564735) (lf 738675560972320788) (lf 1564735) (lf 1564735)) (lf 141302345474265) (lf 3514795)) (node (node (lf 30238650327047) (lf 7379472334386467536924) (lf 30238650327047) (lf 30238650327047)) (node (lf 48933166948361) (lf 1044926383417786406) (lf 48933166948361) (lf 48933166948361)) (lf 1908965) (lf 963859940119330832)) (node (node (lf 11745419399) (lf 954857684640104492) (lf 11745419399) (lf 11745419399)) (node (lf 16309199059) (lf 7231790284410349322248) (lf 16309199059) (lf 16309199059)) (lf 2007273) (lf 954849988058832926)))) (node (node (node (node (lf 1138821) (lf 95668450885678) (lf 1138821) (lf 1138821)) (node (lf 1908873) (lf 1008901980485500974) (lf 1908873) (lf 1908873)) (node (lf 134705007239381) (lf 7674638245168773726220) (lf 134705007239381) (lf 134705007239381)) (lf 3227907)) (node (node (lf 9731907719) (lf 954842291477086224) (lf 9731907719) (lf 9731907719)) (node (lf 7717953587) (lf 1098963530357309448) (lf 7717953587) (lf 7717953587)) (node (lf 2056413) (lf 17181491270) (lf 2056413) (lf 2056413)) (lf 3359035)) (node (node (lf 44533509398537) (lf 963857187447488536) (lf 44533509398537) (lf 44533509398537)) (node (lf 581699) (lf 16845684774) (lf 581699) (lf 581699)) (lf 1990891) (lf 3162487)) (node (node (lf 1269907) (lf 900805692213428252) (lf 1269907) (lf 1269907)) (node (lf 119310502109321) (lf 891820488761327684) (lf 119310502109321) (lf 119310502109321)) (lf 16040911023) (lf 10939269144))) (node (node (node (lf 4630585349) (lf 116559171977268) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 123151745286196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106488855) (lf 118757188632596) (lf 48934106488855) (lf 48934106488855)) (lf 3178765)) (node (node (lf 9887652990688889487364) (lf 7822131135164449013776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 516147) (lf 1130517865075179532) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 17181884534) (lf 15101304989) (lf 15101304989)) (lf 3342661)) (node (node (lf 14161191059) (lf 123151745187864) (lf 14161191059) (lf 14161191059)) (node (lf 8412670170696942895236) (lf 16846225512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443613413) (lf 3441023)) (node (node (lf 855771350710796430) (lf 783713200071098398) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 129757137731724) (lf 1130522267014070342) (lf 129757137731724) (lf 129757137731724)) (lf 7852679219) (lf 878288799225069596))) (node (node (node (lf 13221798021) (lf 109955995164736) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 963880277192015936) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571270) (lf 127554355527716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391773)) (node (node (lf 25840603766799) (lf 79169132593168) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362575925) (lf 1130511268139532302) (lf 4362575925) (lf 4362575925)) (lf 1826975) (lf 3490135)) (node (node (lf 954848892909928580) (lf 6420178592157042720796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729259987013) (lf 1044925283906158628) (lf 57729259987013) (lf 57729259987013)) (lf 6912794663) (lf 878297594512916496)) (node (node (lf 10773132750418740527108) (lf 963857187447767070) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436416017) (lf 1130534362850115672) (lf 5436416017) (lf 5436416017)) (lf 7986667575) (lf 1008892084880957468))) (node (node (node (lf 13355786375) (lf 1008916280780783688) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365777) (lf 16845438984) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441764553) (lf 134152230699056) (lf 119311441764553) (lf 119311441764553)) (lf 3227943)) (node (node (lf 11745222795) (lf 8265105194513416765456) (lf 11745222795) (lf 11745222795)) (node (lf 532543) (lf 891797948303196180) (lf 532543) (lf 532543)) (lf 1153045214564942040) (lf 3260771)) (node (node (lf 118208171532423) (lf 783712100559470620) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729796874249) (lf 140748629696550) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 1008885487811190800)) (node (node (lf 11208532105) (lf 1008900880973873196) (lf 11208532105) (lf 11208532105)) (node (lf 16309182611) (lf 114358336749576) (lf 16309182611) (lf 16309182611)) (lf 2105561) (lf 1008895937332641822)))) (node (node (node (node (lf 1204359) (lf 954858789453594670) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 1008901980485582894) (lf 7181017131) (lf 7181017131)) (node (lf 134705007206597) (lf 107761669537806) (lf 134705007206597) (lf 134705007206597)) (lf 3326211)) (node (node (lf 13490069641) (lf 6346382602065745772560) (lf 13490069641) (lf 13490069641)) (node (lf 64325524299813) (lf 698136016963354636) (lf 64325524299813) (lf 64325524299813)) (node (lf 1826971) (lf 17181573200) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 97316511015049) (lf 94561624227864) (lf 97316511015049) (lf 97316511015049)) (node (lf 1630403) (lf 13153894427) (lf 1630403) (lf 1630403)) (lf 8929278100447367282850) (lf 3187075)) (node (node (lf 10478164998020038606868) (lf 7822320292945868685340) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1486246156182241290) (lf 972885282054144068) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 7449976881) (lf 109955995164696))) (node (node (node (lf 2483200005) (lf 123151745310772) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 963886874261880884) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 17181081620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383)) (node (node (lf 9731940491) (lf 774698304234946576) (lf 9731940491) (lf 9731940491)) (node (lf 11584834534455200006170) (lf 1071941932861472780) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 1153040263674527792) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 29139004465171) (lf 123151745204248) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736542807803314182) (lf 16509747227) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443547813) (lf 89619861536784)) (node (node (lf 8191210140077751713934) (lf 7822203200455068467230) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14027382927) (lf 1098987171132375110) (lf 14027382927) (lf 14027382927)) (lf 9224480056519836713138) (lf 85766403686428))) (node (node (node (lf 1543577607) (lf 116561319460928) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 1008923970718318656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348821) (lf 96768163708966) (lf 53332287348821) (lf 53332287348821)) (lf 3359007)) (node (node (lf 9961448974183116652550) (lf 1008885487811067920) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4094074925) (lf 1130517865209397262) (lf 4094074925) (lf 4094074925)) (lf 1585320401457348696) (lf 3490139)) (node (node (lf 116558702747780) (lf 7379409283991684235292) (lf 116558702747780) (lf 116558702747780)) (node (lf 44535120453641) (lf 140748495478820) (lf 44535120453641) (lf 44535120453641)) (lf 15638257863) (lf 89619861864464)) (node (node (lf 11611185285) (lf 7896161313535881281566) (lf 11611185285) (lf 11611185285)) (node (lf 1712273) (lf 1099009161364930670) (lf 1712273) (lf 1712273)) (lf 2023669) (lf 86865915314206))) (node (node (node (lf 11208417415) (lf 1008922871206674499) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 1130500272620437512) (lf 3288719377) (lf 3288719377)) (node (lf 15101272277) (lf 114362363281476) (lf 15101272277) (lf 15101272277)) (lf 3309867)) (node (node (lf 11745353871) (lf 85765531074584) (lf 11745353871) (lf 11745353871)) (node (lf 4228243487) (lf 10403102742) (lf 4228243487) (lf 4228243487)) (lf 843877) (lf 3178857)) (node (node (lf 963857191810515078) (lf 7895990175650529263644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 119310502125765) (lf 1130512369932877872) (lf 119310502125765) (lf 119310502125765)) (lf 7315693613) (lf 89620801110040)) (node (node (lf 15637815463) (lf 1008900880973955116) (lf 15637815463) (lf 15637815463)) (node (lf 48933972254741) (lf 7674638242969750470664) (lf 48933972254741) (lf 48933972254741)) (lf 208914994790460) (lf 94568939159596))))) (node (node (node (node (node (lf 90117) (lf 954857689941966892) (lf 90117) (lf 90117)) (node (lf 11879620745) (lf 95661807009838) (lf 11879620745) (lf 11879620745)) (node (lf 102762974726248130400632852) (lf 90169349013516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 210014640521278)) (node (node (lf 40133315338247) (lf 711647907975200784) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879702701) (lf 936833943771676680) (lf 11879702701) (lf 11879702701)) (node (lf 761939) (lf 17181474884) (lf 761939) (lf 761939)) (lf 3457327)) (node (node (lf 44531361898509) (lf 1008892084880637976) (lf 44531361898509) (lf 44531361898509)) (node (lf 1441187619047702576) (lf 936833944711200790) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 106994141370981130044981282) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 963856087936040988) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 128107668906183) (lf 1044931880975925296) (lf 128107668906183) (lf 128107668906183)) (lf 909419) (lf 95662008287256))) (node (node (node (lf 1335443) (lf 10939187252) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8265096203806836424750) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 135249460641806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3482023)) (node (node (lf 5033287691) (lf 7822122127965194256400) (lf 5033287691) (lf 5033287691)) (node (lf 65424633258023) (lf 747682759690207244) (lf 65424633258023) (lf 65424633258023)) (node (lf 794717) (lf 17181769832) (lf 794717) (lf 794717)) (lf 3506497)) (node (node (lf 792713258540826760) (lf 95661806960664) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97926681115941660810297348) (lf 16845946950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315693637) (lf 3441021)) (node (node (lf 990895282651873420) (lf 8265105201110486532124) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14832771213) (lf 1098986071620747332) (lf 14832771213) (lf 14832771213)) (lf 7315726385) (lf 117653516083224))) (node (node (node (lf 11074084997) (lf 109962102112310) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 117653516058678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804250415315) (lf 135249997512726) (lf 135804250415315) (lf 135804250415315)) (lf 3440913)) (node (node (lf 10537279629) (lf 8264916043329066860560) (lf 10537279629) (lf 10537279629)) (node (lf 1564827) (lf 698140415144149006) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1153056756349190192) (lf 6376054815) (lf 6376054815)) (lf 3539273)) (node (node (lf 29139004465157) (lf 954873077803057176) (lf 29139004465157) (lf 29139004465157)) (node (lf 118210990497927) (lf 2097403) (lf 118210990497927) (lf 118210990497927)) (lf 7047274567) (lf 878287698908119056)) (node (node (lf 1351843) (lf 963857187447668766) (lf 1351843) (lf 1351843)) (node (lf 122059750949006) (lf 1044949473161969744) (lf 122059750949006) (lf 122059750949006)) (lf 13724904574675183108148) (lf 107212853215260))) (node (node (node (lf 4764852231) (lf 123156241842240) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 698136016694919176) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106505241) (lf 135251071254566) (lf 48934106505241) (lf 48934106505241)) (lf 3195173)) (node (node (lf 96216999387271) (lf 954842291477413904) (lf 96216999387271) (lf 96216999387271)) (node (lf 499741) (lf 1071941932995690510) (lf 499741) (lf 499741)) (lf 141302345490649) (lf 3440993)) (node (node (lf 47832447000599) (lf 774704901304713244) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729796874309) (lf 936839992360697894) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959) (lf 954842291477438480)) (node (node (lf 10847144907794593103878) (lf 7895990184446622285868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101206673) (lf 6493893499862860808200) (lf 15101206673) (lf 15101206673)) (lf 17248985321) (lf 900809546275553310)))) (node (node (node (node (lf 548871) (lf 1008900880973979692) (lf 548871) (lf 548871)) (node (lf 1450121) (lf 1008901980485484590) (lf 1450121) (lf 1450121)) (node (lf 119311307530389) (lf 135249326424076) (lf 119311307530389) (lf 119311307530389)) (lf 3187075)) (node (node (lf 9740205143286557491204) (lf 79168461275152) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318457409680) (lf 1130533257969762312) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955020955674) (lf 129755660517446) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408183)) (node (node (lf 26939175837705) (lf 86865713807384) (lf 26939175837705) (lf 26939175837705)) (node (lf 175926223011888) (lf 11007123492) (lf 175926223011888) (lf 175926223011888)) (lf 1876131) (lf 3482023)) (node (node (lf 253979) (lf 954848888547098652) (lf 253979) (lf 253979)) (node (lf 128107132035269) (lf 1130537658700693552) (lf 128107132035269) (lf 128107132035269)) (lf 909359) (lf 13086654488))) (node (node (node (lf 872488965) (lf 109962102112308) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 109955995140148) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 96766955749396) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 24740957888523) (lf 6420178585559972954128) (lf 24740957888523) (lf 24740957888523)) (node (lf 11437512784544503578646) (lf 891797947766325260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761885) (lf 17181818990) (lf 761885) (lf 761885)) (lf 3195205)) (node (node (lf 936845489248239752) (lf 109955995041816) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 13490495621) (lf 16846094424) (lf 13490495621) (lf 13490495621)) (lf 6778560549) (lf 3359103)) (node (node (lf 10551960982613777399830) (lf 7822194193255813709854) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 129757137731780) (lf 936857584546742342) (lf 129757137731780) (lf 129757137731780)) (lf 1657385143260282928) (lf 123158389325848))) (node (node (node (lf 13221601413) (lf 117658683621430) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060967) (lf 1008922871206674486) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415303) (lf 107763145932836) (lf 135804250415303) (lf 135804250415303)) (lf 3408153)) (node (node (lf 11611119757) (lf 7822203192758487072784) (lf 11611119757) (lf 11611119757)) (node (lf 2056363) (lf 747682759824424974) (lf 2056363) (lf 2056363)) (lf 15101321375) (lf 3424597)) (node (node (lf 117108525670547) (lf 1008922871206674456) (lf 117108525670547) (lf 117108525670547)) (node (lf 1646665) (lf 882795697320525860) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 774698305241579536)) (node (node (lf 1351717) (lf 1008893184392478750) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 1044953871208480856) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 954848888547205148))) (node (node (node (lf 9597689991) (lf 963880277192015939) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 1130485978969063432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287234073) (lf 114361021104176) (lf 53332287234073) (lf 53332287234073)) (lf 3326245)) (node (node (lf 11745239183) (lf 7896107262643771342864) (lf 11745239183) (lf 11745239183)) (node (lf 4362592311) (lf 747682760227078164) (lf 4362592311) (lf 4362592311)) (lf 141302345474257) (lf 3539297)) (node (node (lf 47830836371463) (lf 7822194192156302082076) (lf 47830836371463) (lf 47830836371463)) (node (lf 57729259970569) (lf 1071947981182058534) (lf 57729259970569) (lf 57729259970569)) (lf 1908937) (lf 963849490866397200)) (node (node (lf 1035923583015338118) (lf 1008900880973856812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 7305577260705321746440) (lf 14295916691) (lf 14295916691)) (lf 2007257) (lf 954870333990141982)))) (node (node (node (node (lf 1204357) (lf 900815587817930787) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 900815587818078254) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 121510599237781) (lf 82472901722126) (lf 121510599237781) (lf 121510599237781)) (lf 3260675)) (node (node (lf 110510650499207) (lf 963849490866044944) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308920467) (lf 1130537656016338952) (lf 16308920467) (lf 16308920467)) (node (lf 1810587) (lf 118761215164496) (lf 1810587) (lf 1810587)) (lf 3391803)) (node (node (lf 10035389090457605750792) (lf 1008893184392282136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 614467) (lf 11811553307) (lf 614467) (lf 614467)) (lf 1925315) (lf 3252619)) (node (node (lf 1269899) (lf 954848888547180572) (lf 1269899) (lf 1269899)) (node (lf 119311039013001) (lf 1130512371275055172) (lf 119311039013001) (lf 119311039013001)) (lf 131407344877742) (lf 4496818200))) (node (node (node (lf 1409392645) (lf 117658683621428) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 954873077803057204) (lf 97318390292621) (lf 97318390292621)) (node (lf 65426915254295) (lf 127553281785876) (lf 65426915254295) (lf 65426915254295)) (lf 3195149)) (node (node (lf 9887652997286160605194) (lf 7895918111459421437968) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 516139) (lf 972862741059141644) (lf 516139) (lf 516139)) (node (lf 1810645) (lf 1153018272636338212) (lf 1810645) (lf 1810645)) (lf 3162439)) (node (node (lf 14161207443) (lf 4295409688) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 15838961772) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 3473791)) (node (node (lf 999886538786652302) (lf 783713200205316126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 129757137633420) (lf 1044943975603830854) (lf 129757137633420) (lf 129757137633420)) (lf 7986896947) (lf 774708756574732316))) (node (node (node (lf 7231862348606289805445) (lf 109964249595968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 1008916274136809536) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191327264458147414166) (lf 129753378816036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440925)) (node (node (lf 25840603750411) (lf 900799095143563280) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362575917) (lf 891797947900542990) (lf 4362575917) (lf 4362575917)) (lf 1843297) (lf 3277145)) (node (node (lf 116558702747794) (lf 711654506521411612) (lf 116558702747794) (lf 116558702747794)) (node (lf 40136939708425) (lf 1062939682415673380) (lf 40136939708425) (lf 40136939708425)) (lf 108203214782563847118569510) (lf 89619861766160)) (node (node (lf 10773348923200854310916) (lf 1008893184392560670) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510223377) (lf 140751985139800) (lf 6510223377) (lf 6510223377)) (lf 13798700558169410289718) (lf 1008913529384468508))) (node (node (node (lf 10134610055) (lf 963886874261880899) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 738675560167014408) (lf 3288719405) (lf 3288719405)) (node (lf 14564384981) (lf 135251742343216) (lf 14564384981) (lf 14564384981)) (lf 3260711)) (node (node (lf 96217938911367) (lf 774704900767711256) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228309039) (lf 936833944576983060) (lf 4228309039) (lf 4228309039)) (lf 1153045214564942032) (lf 3309923)) (node (node (lf 86871553228934) (lf 783712101364776988) (lf 86871553228934) (lf 86871553228934)) (node (lf 57730333745161) (lf 882802294390292528) (lf 57730333745161) (lf 57730333745161)) (lf 893035) (lf 1008913528579162128)) (node (node (lf 15637733541) (lf 900814488306450476) (lf 15637733541) (lf 15637733541)) (node (lf 8929188018558074372242) (lf 127552476479496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1908953) (lf 1008893184392585246)))) (node (node (node (node (lf 1335431) (lf 963865988708352046) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 7822320302841473335342) (lf 7181033515) (lf 7181033515)) (node (lf 121510330671253) (lf 108861181181966) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 900799099506311300) (lf 6420169578360718196752) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987297813) (lf 698139315498287116) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 127557845188696) (lf 1728667) (lf 1728667)) (lf 3375425)) (node (node (lf 114908697059465) (lf 94562295316504) (lf 114908697059465) (lf 114908697059465)) (node (lf 1728707) (lf 13154607172) (lf 1728707) (lf 1728707)) (lf 7852597349) (lf 3219847)) (node (node (lf 10478164998020038606860) (lf 7896107269240841109532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14832771269) (lf 1130522266879852612) (lf 14832771269) (lf 14832771269)) (lf 7449944145) (lf 109964249595928))) (node (node (node (lf 4630683653) (lf 123158389325876) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 1008922871206674484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 103366625961301253300994070) (lf 1153018271562596372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3244303)) (node (node (lf 10537246859) (lf 774698305040252944) (lf 10537246859) (lf 10537246859)) (node (lf 1564861) (lf 1130534357749841932) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1153049059767681072) (lf 6510338135) (lf 6510338135)) (lf 3293511)) (node (node (lf 46731190509587) (lf 109955995140120) (lf 46731190509587) (lf 46731190509587)) (node (lf 98531217821732469624815622) (lf 16510050422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15369543845) (lf 79169333690384)) (node (node (lf 303139) (lf 7895990176750040891422) (lf 303139) (lf 303139)) (node (lf 16040845521) (lf 1130538759688732742) (lf 16040845521) (lf 16040845521)) (lf 2007157) (lf 89620667088924))) (node (node (node (lf 2617319431) (lf 117658683621440) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 8265096218100487585864) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106603593) (lf 107763280150566) (lf 48934106603593) (lf 48934106603593)) (lf 3408159)) (node (node (lf 87420906365067) (lf 900799095143579664) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094074909) (lf 972862741193359374) (lf 4094074909) (lf 4094074909)) (lf 1585320401457348688) (lf 3539291)) (node (node (lf 1237015) (lf 7822131141761518780444) (lf 1237015) (lf 1237015)) (node (lf 57730333745223) (lf 792724804284579878) (lf 57730333745223) (lf 57730333745223)) (lf 15638257831) (lf 79169334018064)) (node (node (lf 1026915284114751620) (lf 8265096195010743402526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101206729) (lf 1108016360619688046) (lf 15101206729) (lf 15101206729)) (lf 17249001689) (lf 89620801306654))) (node (node (node (lf 13355901063) (lf 1008922877850550356) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605713) (lf 882790748243132424) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368585) (lf 118760409858116) (lf 14564368585) (lf 14564368585)) (lf 3391789)) (node (node (lf 6420178585566483398790) (lf 85766202163224) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516143) (lf 747682760361295894) (lf 516143) (lf 516143)) (lf 942181) (lf 3211625)) (node (node (lf 13745439023113) (lf 8264925057125391384604) (lf 13745439023113) (lf 13745439023113)) (node (lf 128106595147973) (lf 936845489918836784) (lf 128106595147973) (lf 128106595147973)) (lf 15906726061) (lf 86865915133976)) (node (node (lf 1368201) (lf 7822320301741961707564) (lf 1368201) (lf 1368201)) (node (lf 64327403610133) (lf 1153018270757289992) (lf 64327403610133) (lf 64327403610133)) (lf 208914994659388) (lf 94568939175980))))) (node (node (node (node (node (lf 548869) (lf 954857684640227372) (lf 548869) (lf 548869)) (node (lf 1351817) (lf 900815587817979950) (lf 1351817) (lf 1351817)) (node (lf 102762974726246480931749908) (lf 96766418878476) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 210014103650366)) (node (node (lf 40133852274697) (lf 774698303697911824) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524526737) (lf 1130517864806744072) (lf 97318524526737) (lf 97318524526737)) (node (lf 761883) (lf 114362497499206) (lf 761883) (lf 761883)) (lf 3391797)) (node (node (lf 26939175854089) (lf 783713199668314136) (lf 26939175854089) (lf 26939175854089)) (node (lf 175926223028284) (lf 972862741730230294) (lf 175926223028284) (lf 175926223028284)) (lf 1892581) (lf 3375473)) (node (node (lf 1261056275853262868) (lf 1008892084880834588) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 119310502125705) (lf 1062946279485440048) (lf 119310502125705) (lf 119310502125705)) (lf 7449960495) (lf 3489947672))) (node (node (node (lf 1597587) (lf 10939269172) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 8265105211006091182126) (lf 59926403964965) (lf 59926403964965)) (node (lf 9002984002601856041108) (lf 17181032462) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3514795)) (node (node (lf 9597722763) (lf 7895909104260166680592) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258007) (lf 1130494775330652172) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321693) (lf 135255768875116) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 936828446616682632) (lf 963865983540641816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11953940565910645915652) (lf 13959913552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315693605) (lf 3473789)) (node (node (lf 8117414155484147122316) (lf 6420241643651337650206) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906513037) (lf 1130537660042870852) (lf 15906513037) (lf 15906513037)) (lf 7315529777) (lf 117660831105048))) (node (node (node (lf 13221568645) (lf 109955995164726) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 123151745286198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748119) (lf 17181098006) (lf 119311441748119) (lf 119311441748119)) (lf 3457297)) (node (node (lf 11611021453) (lf 783705503489703952) (lf 11611021453) (lf 11611021453)) (node (lf 2056383) (lf 10403037198) (lf 2056383) (lf 2056383)) (lf 778271) (lf 3244363)) (node (node (lf 46731190509573) (lf 963880277192015896) (lf 46731190509573) (lf 46731190509573)) (node (lf 15503909063) (lf 747687708499165220) (lf 15503909063) (lf 15503909063)) (lf 7047274535) (lf 711647910458277904)) (node (node (lf 1368227) (lf 1008893184392462366) (lf 1368227) (lf 1368227)) (node (lf 130855843971214) (lf 1130533262801600592) (lf 130855843971214) (lf 130855843971214)) (lf 16443662549) (lf 900805692213452828))) (node (node (node (lf 2617434119) (lf 123151745310784) (lf 2617434119) (lf 2617434119)) (node (lf 131404458745999) (lf 1130481580922486792) (lf 131404458745999) (lf 131404458745999)) (node (lf 53332287332425) (lf 17181229094) (lf 53332287332425) (lf 53332287332425)) (lf 3227941)) (node (node (lf 9731956871) (lf 963849490866372624) (lf 9731956871) (lf 9731956871)) (node (lf 12684992669) (lf 1130534357884059662) (lf 12684992669) (lf 12684992669)) (lf 141302345490641) (lf 3473761)) (node (node (lf 30238650327059) (lf 774704901438930972) (lf 30238650327059) (lf 30238650327059)) (node (lf 44535120437257) (lf 972868789379727398) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266164902) (lf 954870333050617872)) (node (node (lf 10847144912192639614982) (lf 8264925065921484406828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839167571) (lf 7674485120582419595272) (lf 5839167571) (lf 5839167571)) (lf 2105589) (lf 900806791725080606)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450787374) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908913) (lf 95661807026222) (lf 1908913) (lf 1908913)) (node (lf 134704470319301) (lf 17181016076) (lf 134704470319301) (lf 134704470319301)) (lf 3195139)) (node (node (lf 9740205143287027277830) (lf 79169132363792) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3691421747) (lf 1071941932593037320) (lf 3691421747) (lf 3691421747)) (node (lf 1827037) (lf 130855172161606) (lf 1827037) (lf 1827037)) (lf 3424567)) (node (node (lf 44531361882121) (lf 900806791724777496) (lf 44531361882121) (lf 44531361882121)) (node (lf 1597507) (lf 16845668388) (lf 1597507) (lf 1597507)) (lf 1892547) (lf 3178869)) (node (node (lf 1286299) (lf 963856087936057372) (lf 1286299) (lf 1286299)) (node (lf 114912455598217) (lf 140749300785200) (lf 114912455598217) (lf 114912455598217)) (lf 7449960495) (lf 10939187224))) (node (node (node (lf 1409359877) (lf 109955995164724) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 116553870213172) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106587159) (lf 107762072190996) (lf 48934106587159) (lf 48934106587159)) (lf 3293449)) (node (node (lf 24740957921293) (lf 711647909451644944) (lf 24740957921293) (lf 24740957921293)) (node (lf 516157) (lf 1130512367516958732) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 135256305746036) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 1543675923) (lf 116553870114840) (lf 1543675923) (lf 1543675923)) (node (lf 15369674949) (lf 15570108443) (lf 15369674949) (lf 15369674949)) (lf 15906709733) (lf 3383707)) (node (node (lf 10551960982613777399822) (lf 7895981169550786134046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 120960239304844) (lf 1130517868967493702) (lf 120960239304844) (lf 120960239304844)) (lf 1657385142991847472) (lf 734173611149213724))) (node (node (node (lf 11074183301) (lf 123156241842230) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 1008923970718318646) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311441649815) (lf 108862657576996) (lf 119311441649815) (lf 119311441649815)) (lf 3424537)) (node (node (lf 6346382602072256233604) (lf 7895990169053459496976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2056347) (lf 792718756098211854) (lf 2056347) (lf 2056347)) (lf 1827031) (lf 3408215)) (node (node (lf 117108525670533) (lf 1008923970718318616) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535120453701) (lf 891802896575283236) (lf 44535120453701) (lf 44535120453701)) (lf 7986798663) (lf 783715955024183312)) (node (node (lf 29140078338053) (lf 900806791725056030) (lf 29140078338053) (lf 29140078338053)) (node (lf 6510223433) (lf 1130533263338471512) (lf 6510223433) (lf 6510223433)) (lf 7986896983) (lf 963856087936163868))) (node (node (node (lf 10134560903) (lf 963880284506996808) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 9127026696) (lf 1450033) (lf 1450033)) (node (lf 12691760790363645214744) (lf 127555160834096) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162407)) (node (node (lf 96217938911371) (lf 7896161305839299887120) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362592303) (lf 792718756500865044) (lf 4362592303) (lf 4362592303)) (lf 141302345441489) (lf 3162467)) (node (node (lf 47832447049751) (lf 7895981168451274506268) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333810761) (lf 1098969578946330662) (lf 57730333810761) (lf 57730333810761)) (lf 7449976939) (lf 963877532305375248)) (node (node (lf 11879637157) (lf 94562295398444) (lf 11879637157) (lf 11879637157)) (node (lf 16309215443) (lf 8559955857719852957704) (lf 16309215443) (lf 16309215443)) (lf 17248887001) (lf 963857187447791646)))) (node (node (node (node (lf 1335429) (lf 900815593925050414) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 954858784151830574) (lf 3154485291) (lf 3154485291)) (node (lf 134704738771141) (lf 91268994875406) (lf 134704738771141) (lf 134704738771141)) (lf 3285391)) (node (node (lf 13490004103) (lf 1008885487810838544) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 1130538755527983112) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827027) (lf 127557308317776) (lf 1827027) (lf 1827027)) (lf 3473723)) (node (node (lf 10035389090457605734408) (lf 783720896249823256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 680003) (lf 11812429872) (lf 680003) (lf 680003)) (lf 1925283) (lf 3277175)) (node (node (lf 1286173) (lf 963856087936139292) (lf 1286173) (lf 1286173)) (node (lf 8560262142083443769540) (lf 936856485035114564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449976937) (lf 13086752792))) (node (node (node (lf 2483134469) (lf 117653516083252) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 963880277192015924) (lf 103915728511117) (lf 103915728511117)) (node (lf 65426781003799) (lf 134150351650836) (lf 65426781003799) (lf 65426781003799)) (lf 3244301)) (node (node (lf 9887652997286160605188) (lf 8264852992934283558928) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 516123) (lf 1044920335097200652) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 1153018272770555942) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 1220629) (lf 109955995058200) (lf 1220629) (lf 1220629)) (node (lf 12027736550504451858498) (lf 15973179502) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 15906676901) (lf 3506559)) (node (node (lf 999903581552459926) (lf 783713200876404766) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14966988999) (lf 1130533262130511942) (lf 14966988999) (lf 14966988999)) (lf 16577896691) (lf 783715955829489692))) (node (node (node (lf 1105927) (lf 116559171977280) (lf 1105927) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 963886874261880896) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076798002144061571222) (lf 135250937036836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490077)) (node (node (lf 25840603750407) (lf 954842291477315600) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362575901) (lf 1130512367651176462) (lf 4362575901) (lf 4362575901)) (lf 12986944728738600517712) (lf 3359067)) (node (node (lf 116558232961156) (lf 711654506655629340) (lf 116558232961156) (lf 116558232961156)) (node (lf 48933703852103) (lf 1071946881670430756) (lf 48933703852103) (lf 48933703852103)) (lf 16040927463) (lf 79169333919760)) (node (node (lf 10773348927598900822020) (lf 7822320294045380313118) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712329) (lf 1071984265065775208) (lf 1712329) (lf 1712329)) (lf 16577781975) (lf 774708756708950046))) (node (node (node (lf 11208351879) (lf 963886881576763476) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622097) (lf 1130493675550572552) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101272279) (lf 17181311024) (lf 15101272279) (lf 15101272279)) (lf 3309863)) (node (node (lf 10671480967) (lf 783712100156669976) (lf 10671480967) (lf 10671480967)) (node (lf 4228309023) (lf 1044920335634071572) (lf 4228309023) (lf 4228309023)) (lf 1153045214564909264) (lf 3342691)) (node (node (lf 963857191810515078) (lf 7379481341585722294300) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99135164195684672269221896) (lf 1130511270421233712) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 893029) (lf 89620666875928)) (node (node (lf 1450151) (lf 954857684640202796) (lf 1450151) (lf 1450151)) (node (lf 1744981) (lf 135249057988616) (lf 1744981) (lf 1744981)) (lf 2056435) (lf 783720904101576748)))) (node (node (node (node (lf 1597575) (lf 1008901980485435427) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 7896107279136445759534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470204565) (lf 114358739402766) (lf 134704470204565) (lf 134704470204565)) (lf 3375365)) (node (node (lf 1138699) (lf 702640710196887568) (lf 1138699) (lf 1138699)) (node (lf 11363464594523139899412) (lf 698140415009931276) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1126021967398977690) (lf 135254426697816) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3408193)) (node (node (lf 114910844559503) (lf 954857684640038936) (lf 114910844559503) (lf 114910844559503)) (node (lf 1613893) (lf 16845930564) (lf 1613893) (lf 1613893)) (lf 7047258181) (lf 3375485)) (node (node (lf 846763051944411276) (lf 8265042150715703230492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15906513093) (lf 1044942876092203076) (lf 15906513093) (lf 15906513093)) (lf 7449944113) (lf 116559171977240))) (node (node (node (lf 4630814725) (lf 10939269174) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 1008923970718318644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038939215151126) (lf 91269531746326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455)) (node (node (lf 11610988683) (lf 7379472327789397770256) (lf 11610988683) (lf 11610988683)) (node (lf 1548459) (lf 1098963530625744908) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 1153051258790969392) (lf 794719) (lf 794719)) (lf 3342663)) (node (node (lf 29139004497941) (lf 116553870213144) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736550504384708614) (lf 16846340214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1892455) (lf 107212047581200)) (node (node (lf 319523) (lf 8264925058224903012382) (lf 319523) (lf 319523)) (node (lf 16040730767) (lf 140750777180230) (lf 16040730767) (lf 16040730767)) (lf 7852679221) (lf 85766403702812))) (node (node (node (lf 4764803079) (lf 117653516083264) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 8265105225299742343240) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106603545) (lf 108862791794726) (lf 48934106603545) (lf 48934106603545)) (lf 3440927)) (node (node (lf 96216999387275) (lf 963849490866290704) (lf 96216999387275) (lf 96216999387275)) (node (lf 499765) (lf 1130522263255973902) (lf 499765) (lf 499765)) (lf 1585320401457315920) (lf 3318163)) (node (node (lf 17044108140563) (lf 7895918118056491204636) (lf 17044108140563) (lf 17044108140563)) (node (lf 48933166964745) (lf 882796796832153638) (lf 48933166964745) (lf 48933166964745)) (lf 16577847527) (lf 900809545336029200)) (node (node (lf 1368103) (lf 8265105202209998159902) (lf 1368103) (lf 1368103)) (node (lf 15101206673) (lf 5239505895649074839560) (lf 15101206673) (lf 15101206673)) (lf 2105591) (lf 89620801388574))) (node (node (node (lf 13356032135) (lf 1008923970718318659) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 1130511267736879112) (lf 4362477613) (lf 4362477613)) (node (lf 15101272265) (lf 127556503011396) (lf 15101272265) (lf 15101272265)) (lf 3457325)) (node (node (lf 1187857) (lf 900805692213133336) (lf 1187857) (lf 1187857)) (node (lf 516127) (lf 792718756635082774) (lf 516127) (lf 516127)) (lf 827459) (lf 3260777)) (node (node (lf 48929945346069) (lf 85766202359836) (lf 48929945346069) (lf 48929945346069)) (node (lf 110514274869385) (lf 1130517867491098672) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909) (lf 94568939094040)) (node (node (lf 1908903) (lf 8265042159511796252716) (lf 1908903) (lf 1908903)) (node (lf 64327135043605) (lf 6493893502061884063756) (lf 64327135043605) (lf 64327135043605)) (lf 208914457788476) (lf 94568939257900))))) (node (node (node (node (node (lf 90119) (lf 963864889196724268) (lf 90119) (lf 90119)) (node (lf 1908901) (lf 954858784151732270) (lf 1908901) (lf 1908901)) (node (lf 119311307530437) (lf 107761535320076) (lf 119311307530437) (lf 119311307530437)) (lf 2105568)) (node (node (lf 9739988966106397196292) (lf 783705503086870544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702673) (lf 1130522262853320712) (lf 11879702673) (lf 11879702673)) (node (lf 778323) (lf 118760544075846) (lf 778323) (lf 778323)) (lf 3424565)) (node (node (lf 44531361898505) (lf 86864908501016) (lf 44531361898505) (lf 44531361898505)) (node (lf 1441187619047702576) (lf 1044920335768289302) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1925349) (lf 3408241)) (node (node (lf 1261056275853246472) (lf 85766202376220) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 128106595147913) (lf 1071953478740197424) (lf 128106595147913) (lf 128106595147913)) (lf 909415) (lf 10939170840))) (node (node (node (lf 7158066364012550996100) (lf 4496818228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 4295409716) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002017000365523092) (lf 7674638246268285353998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567)) (node (node (lf 765696608578928779) (lf 8264843985735028801552) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 65424633159703) (lf 792718755963994124) (lf 65424633159703) (lf 65424633159703)) (node (lf 761941) (lf 17181802604) (lf 761941) (lf 761941)) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 1008901980485435416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 14295834821) (lf 16846028880) (lf 14295834821) (lf 14295834821)) (lf 7852564549) (lf 3506557)) (node (node (lf 1302559) (lf 774706000816341022) (lf 1302559) (lf 1302559)) (node (lf 14832672909) (lf 1107993270875504708) (lf 14832672909) (lf 14832672909)) (lf 7047094321) (lf 123156241842200))) (node (node (node (lf 10000375941) (lf 116559171977270) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 963880277192015926) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 1153051257046138902) (lf 122610110881991) (lf 122610110881991)) (lf 3522833)) (node (node (lf 10537246853) (lf 783705504295010320) (lf 10537246853) (lf 10537246853)) (node (lf 1466523) (lf 16845488142) (lf 1466523) (lf 1466523)) (lf 15101321431) (lf 3342667)) (node (node (lf 46732801187861) (lf 1008916274136809496) (lf 46732801187861) (lf 46732801187861)) (node (lf 14430036103) (lf 1130494776941264932) (lf 14430036103) (lf 14430036103)) (lf 7986864231) (lf 878288798419763216)) (node (node (lf 1400995) (lf 900806791724974110) (lf 1400995) (lf 1400995)) (node (lf 130856783577230) (lf 1071971070926241872) (lf 130856783577230) (lf 130856783577230)) (lf 16443547861) (lf 900827138327379996))) (node (node (node (lf 4764917767) (lf 954873077803057219) (lf 4764917767) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 698139315229851656) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287332377) (lf 107763951239216) (lf 53332287332377) (lf 53332287332377)) (lf 3260709)) (node (node (lf 96217938927759) (lf 1008885487811166224) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684984476) (lf 1130537656418992142) (lf 12684984476) (lf 12684984476)) (lf 123709890961617) (lf 3490145)) (node (node (lf 47830836371475) (lf 774704902110019612) (lf 47830836371475) (lf 47830836371475)) (node (lf 57730333745221) (lf 1130522264866586662) (lf 57730333745221) (lf 57730333745221)) (lf 1621353597059760200) (lf 963849490866135056)) (node (node (lf 88859811120685952352403462) (lf 94562295382060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430150867) (lf 81372987424776) (lf 14430150867) (lf 14430150867)) (lf 16443580633) (lf 900827138461597726)))) (node (node (node (node (lf 1106053) (lf 95668450803758) (lf 1106053) (lf 1106053)) (node (lf 15637815433) (lf 900815587817996334) (lf 15637815433) (lf 15637815433)) (node (lf 117112149942421) (lf 7674584201973245181964) (lf 117112149942421) (lf 117112149942421)) (lf 3219847)) (node (node (lf 9740205143287027277828) (lf 900799095143333904) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3557187603) (lf 1130534357481406472) (lf 3557187603) (lf 3557187603)) (node (lf 1810643) (lf 135253218738246) (lf 1810643) (lf 1810643)) (lf 3506487)) (node (node (lf 44533509398541) (lf 954849988058529816) (lf 44533509398541) (lf 44533509398541)) (node (lf 565315) (lf 11141341222) (lf 565315) (lf 565315)) (lf 1892515) (lf 3277173)) (node (node (lf 1302683) (lf 1008892084880850972) (lf 1302683) (lf 1302683)) (node (lf 128107668906181) (lf 140754334122032) (lf 128107668906181) (lf 128107668906181)) (lf 16040943791) (lf 4496736280))) (node (node (node (lf 2483101701) (lf 109964249595956) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 117653516058676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426915254343) (lf 108861583835156) (lf 65426915254343) (lf 65426915254343)) (lf 3326217)) (node (node (lf 80999653353768227677749252) (lf 7379409277394614468624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 499739) (lf 936833944040112140) (lf 499739) (lf 499739)) (node (lf 1843421) (lf 17181868148) (lf 1843421) (lf 1843421)) (lf 3293509)) (node (node (lf 10134659219) (lf 117653515960344) (lf 10134659219) (lf 10134659219)) (node (lf 14295801989) (lf 15570526312) (lf 14295801989) (lf 14295801989)) (lf 15638241477) (lf 3408255)) (node (node (lf 122606218043535) (lf 8264916051025648255006) (lf 122606218043535) (lf 122606218043535)) (node (lf 129756332327052) (lf 972886381565771846) (lf 129756332327052) (lf 129756332327052)) (lf 7986913395) (lf 711654507528044572))) (node (node (node (lf 13221666949) (lf 123151745310774) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 954873077803057216) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 114360215797796) (lf 118211661586583) (lf 118211661586583)) (lf 3375389)) (node (node (lf 1171471) (lf 8264925050528321617936) (lf 1171471) (lf 1171471)) (node (lf 9224227824150015983770) (lf 882790748645785614) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 14967038111) (lf 3424599)) (node (node (lf 85771907383428) (lf 6346391615862070296604) (lf 85771907383428) (lf 85771907383428)) (node (lf 48933166964805) (lf 1130512369127571492) (lf 48933166964805) (lf 48933166964805)) (lf 7986798631) (lf 783705504496336912)) (node (node (lf 55528894341157) (lf 954849988058808350) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750363153) (lf 1071975468972752984) (lf 53331750363153) (lf 53331750363153)) (lf 7986896951) (lf 1008895937198424092))) (node (node (node (lf 11208302727) (lf 1008916274136809539) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 10402988040) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622509781) (lf 129754184122416) (lf 123709622509781) (lf 123709622509781)) (lf 3211559)) (node (node (lf 10671480971) (lf 8265096187314162008080) (lf 10671480971) (lf 10671480971)) (node (lf 4362592287) (lf 882790749048438804) (lf 4362592287) (lf 4362592287)) (lf 1013431976714764496) (lf 3228003)) (node (node (lf 118208171532435) (lf 8264916049926136627228) (lf 118208171532435) (lf 118208171532435)) (node (lf 48933703852041) (lf 1130538757541249062) (lf 48933703852041) (lf 48933703852041)) (lf 16040960235) (lf 1008895936393117712)) (node (node (lf 1368229) (lf 963864884029079596) (lf 1368229) (lf 1368229)) (node (lf 14430134419) (lf 107761266884616) (lf 14430134419) (lf 14430134419)) (lf 2105577) (lf 963877533244899358)))) (node (node (node (node (lf 1597573) (lf 900815587818102830) (lf 1597573) (lf 1597573)) (node (lf 3020251147) (lf 963865983540789294) (lf 3020251147) (lf 3020251147)) (node (lf 119311307415701) (lf 96766553096206) (lf 119311307415701) (lf 119311307415701)) (lf 3293443)) (node (node (lf 9731907717) (lf 5829873768000938803216) (lf 9731907717) (lf 9731907717)) (node (lf 64324987412501) (lf 140747891343368) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056415) (lf 135253889826896) (lf 2056415) (lf 2056415)) (lf 3506491)) (node (node (lf 79724190736521) (lf 94561490010136) (lf 79724190736521) (lf 79724190736521)) (node (lf 1614019) (lf 16845766704) (lf 1614019) (lf 1614019)) (lf 1990819) (lf 3449251)) (node (node (lf 10478020865789331144716) (lf 1008892084880932892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8560262142083443753096) (lf 1130517868833275972) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976913) (lf 109962102112280))) (node (node (node (lf 4630618117) (lf 123156241842228) (lf 4630618117) (lf 4630618117)) (node (lf 130304812916909) (lf 1008916274136809524) (lf 130304812916909) (lf 130304812916909)) (node (lf 65426780905495) (lf 135249863294996) (lf 65426780905495) (lf 65426780905495)) (lf 3326221)) (node (node (lf 86321394720907) (lf 6420241635954756255760) (lf 86321394720907) (lf 86321394720907)) (node (lf 417835) (lf 1062934733606715404) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 1153029268558086192) (lf 1810589) (lf 1810589)) (lf 3227975)) (node (node (lf 15944596496403) (lf 116553870131224) (lf 15944596496403) (lf 15944596496403)) (node (lf 12027664485213765386246) (lf 16846274670) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16443547845) (lf 3539327)) (node (node (lf 999903581552459918) (lf 7379481342685233922078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16040730823) (lf 1071965573368102982) (lf 16040730823) (lf 16040730823)) (lf 16443662547) (lf 89620667072540))) (node (node (node (lf 1006706695) (lf 116553870237760) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169894) (lf 1008922871206674496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777753) (lf 17181212708) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 81604190059559036492267526) (lf 963849490866274320) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 532541) (lf 936833944174329870) (lf 532541) (lf 532541)) (lf 12986944728738600517712) (lf 3391835)) (node (node (lf 954848892909928580) (lf 711654507326717980) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729796874311) (lf 1130537657895387172) (lf 57729796874311) (lf 57729796874311)) (lf 16577798375) (lf 89619861782544)) (node (node (lf 88255274414894044026257412) (lf 8265042151815214858270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1843409) (lf 1130534364192292972) (lf 1843409) (lf 1843409)) (lf 135805928259798) (lf 878296495940796446))) (node (node (node (lf 13355835527) (lf 1008922875703066708) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 747682759421771784) (lf 4362477615) (lf 4362477615)) (node (lf 14564384969) (lf 108864805060676) (lf 14564384969) (lf 14564384969)) (lf 3326247)) (node (node (lf 11745222791) (lf 85765396856856) (lf 11745222791) (lf 11745222791)) (node (lf 516151) (lf 1071941933398343700) (lf 516151) (lf 516151)) (lf 1153045214430691536) (lf 3424615)) (node (node (lf 117657878806662) (lf 7822203199355556839452) (lf 117657878806662) (lf 117657878806662)) (node (lf 114912455614661) (lf 891809493645049904) (lf 114912455614661) (lf 114912455614661)) (lf 892973) (lf 85766403489816)) (node (node (lf 11879637129) (lf 963864884029161516) (lf 11879637129) (lf 11879637129)) (node (lf 64327403610181) (lf 17180983304) (lf 64327403610181) (lf 64327403610181)) (lf 2056427) (lf 878297596391964716)))) (node (node (node (node (lf 1204363) (lf 1008901984982138926) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 8265042160611307880494) (lf 11745468587) (lf 11745468587)) (node (lf 9003002018649834406084) (lf 127552879132686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3416479)) (node (node (lf 1006739467) (lf 702640711002193936) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764785700) (lf 10403020812) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1810525) (lf 17181638744) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 114908697043081) (lf 1008900880973791256) (lf 114908697043081) (lf 114908697043081)) (node (lf 11953940565910847266882) (lf 13288128539) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 7047258149) (lf 3391869)) (node (node (lf 990878240020267148) (lf 7896161312436369653788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027366541) (lf 1071964473856475204) (lf 14027366541) (lf 14027366541)) (lf 7449747505) (lf 116553870237720))) (node (node (node (lf 78582687194285503361908741) (lf 4496818230) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8707655931444491223180) (lf 109955995140150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038389123694614) (lf 96767089967126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3326223)) (node (node (lf 9731940485) (lf 7822194185559232315408) (lf 9731940485) (lf 9731940485)) (node (lf 1548443) (lf 140747891376140) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 1153052358302613552) (lf 6510338079) (lf 6510338079)) (lf 3424585)) (node (node (lf 46731190542357) (lf 117653516058648) (lf 46731190542357) (lf 46731190542357)) (node (lf 14430052551) (lf 2097179) (lf 14430052551) (lf 14430052551)) (lf 7449944167) (lf 734172510832263184)) (node (node (lf 352291) (lf 86865713987614) (lf 352291) (lf 352291)) (node (lf 16040648847) (lf 972891879123910736) (lf 16040648847) (lf 16040648847)) (lf 7852564533) (lf 89620667170844))) (node (node (node (lf 1543626759) (lf 117660831105088) (lf 1543626759) (lf 1543626759)) (node (lf 131404458762415) (lf 8265105231896812109908) (lf 131404458762415) (lf 131404458762415)) (node (lf 53332287348809) (lf 114360350015526) (lf 53332287348809) (lf 53332287348809)) (lf 3490079)) (node (node (lf 9731956875) (lf 1008885487811084304) (lf 9731956875) (lf 9731956875)) (node (lf 4094009373) (lf 1044920335231418382) (lf 4094009373) (lf 4094009373)) (lf 1585320401323098192) (lf 3375457)) (node (node (lf 30238650343447) (lf 8264852999531353325596) (lf 30238650343447) (lf 30238650343447)) (node (lf 57729259986953) (lf 891803996086911014) (lf 57729259986953) (lf 57729259986953)) (lf 16040911047) (lf 900827137522073616)) (node (node (lf 10846928735012479320070) (lf 783720896652492844) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15101206729) (lf 6493884492663606050824) (lf 15101206729) (lf 15101206729)) (lf 16577798361) (lf 86865915412510))) (node (node (node (lf 7305658333200028598407) (lf 1008923977362178134) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288702993) (lf 891797947497889800) (lf 3288702993) (lf 3288702993)) (node (lf 1008925627905638600) (lf 134153572876356) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3359023)) (node (node (lf 9346855575561) (lf 954848888546885656) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819226783) (lf 882790749182656534) (lf 12819226783) (lf 12819226783)) (lf 843843) (lf 3309929)) (node (node (lf 48929945346057) (lf 900805692213329948) (lf 48929945346057) (lf 48929945346057)) (node (lf 119311039013063) (lf 972874286937866288) (lf 119311039013063) (lf 119311039013063)) (lf 130307833233580) (lf 94562496643096)) (node (node (lf 15637733513) (lf 8265096202707324796972) (lf 15637733513) (lf 15637733513)) (node (lf 102762974726248130400632900) (lf 7674485122781442850828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1711431637323710524) (lf 900814494413422636))))))
set_option maxRecDepth 524288 in
private def p20876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8e18783229b6b06f40f24db38a8635426d8c0ff011136be2a183389b5b00b40c0808a9b5703c40134da988620cea6c6c1bd1b19369e2a284289b4b042c0444da38a3635aa380c7010c5d36866a480869b0301ec6c0440b881612726cfc4b308450cc60278331083612726c8c2f10da712f436946398e3218e21c7c52f082e0e3a348c72d0d220ae2214c1bd1b210cde1888336884b109424784289b3b0c5c19846b781b218ec35b46ab896a067a046c6ab0e3601a40464d818ab20c641c18d808aaf14342878026874f0e9c24e44198632155c1c184189b37152419c471180ba08d2386c4f91a81023e2e9870d0e321c42046c6b51a9d00060468001011d3666187803106450e3e18b838e9b2f15446a04d958ca2196a6a2cd450d55362e0188d8a9b2706f42a782a703c90e3e027838f0661364612481e2846b0c442a6842f067508ce11a8233059d362668886b48893362433b44458892111424e4d8f99161be26c6c24b03c5362e187852707ee0c8a6c4c6990d7a0ce2691c31906fa348a6c3c3e708a936161fc832299c30c5c6704d7f854e35fa607c02f0056303a316c6dd0c5935fe0de8d7e9b0719c431dc7130c75360622683489aff151403281e49afb0f7460d4d7b831612f417e8603199a06aa6bcc4cd067e11426bbc4c909e535d616b82e113cd35ce6578c57053630e26b8c2ef097e19726b7c12f029d35b600f80bb19c919f6385867c9ad7150c2b34d69842a09626b3c53b03b5103e207849c9acb15846b1c56f0b25358607780269abf16041e045078a0a141c2c94cdf99be0962380c6990e0135762998d049ab715140348d598ace182e30586f883a706ec01a822d03a5355e05280fa99eb133424e44f7831e33d424e44f589ee123427a4d5585561cc4346c7170d1906de17f81b6834706340d14d53899613ba6a0c05d1a813546314860b8c161acc19c4d4f8aa20ce6188833884bf097c2c94d4d862201a419d470f8e061c3a6a5c2bf059208ea6a4c66d0c5134962038d249a8f0224331c6631a8b1c6c3154d438cda1be26a0c3110672022469fc6b30e3218a269ec37106ae2a021ffc3ff1a771c8c365c7170d95349618b83911a470114198471f85da0c0a30fc71f0c3e1b8426c4d0b85aa0c12646c2d70bf10c861878320866b0c4419a4c8b8e321aca635c4930759317e0dd81d298bb01b404d4c4d80d601c41e14c3d85ba17e22dbc5f50b6d3086187851d06c60c8260ec6350cc9306e26484ee8b6f16dc24e4c178a3a0d9c2b34151825e054232ec65d09b1305625983270759304e0c582f502be06aa0fcc2ed03f12b1e26d865d860e183e37386e90d4506d60c781b482b3188432e4153831213641fd81988027054c00981588c1b0034307860c8da7136c326c6050c2b332c36f455b8e2e1932225c51f03a50dfe18c837e8833112c1a4440d881a106424e453d89660ec212ec319070215641a4425b809e05520fcc2d7060d07b638c86f883d71854369846c8107088c14540098216016402d805700aa00240fc8c13187a30fc12d8d148013042c086808300b6017402b8055001200046428c1b18d2317412d81c503d614f42b0855b03da32346448c4d0a3e342c2b38d230df6183c33181d3045a0e7464541f9821a016c02b81f918be0ee460a41f98216043402b80551a2a07e4635825b183907e602a8d150ac60c64085805b00ae07e469283770692133422783b9158e2b141cd849c83f3015468a808300ae305c12e825b03f230846858c1e982f042c086805d00ae305a69cc317038601440134d3787ce127269ac50d0a0a0f541984d3389661272698cd2d0acd34be1da844f09392b965728ae3093934b669586fa8d5f1b743574d2b8e36198a1bfc44d06fe0d22335c04d02a9186e30d866a814f064c0534d298e061b4a693c4af07ae0eb268ec1d9004d09ae1dc83b704d5196668e86589a4b3064633825b18b5348e63b8d1518b534860e281ea9a3f04bc0b94d1d8e5a1b7a68dc14d0296009a68cc4b30841345e36884da982f31ac60b83b918d106de268818f01f206da68ac1c50ac607aa689c6ad0c6b1c4c31a4d0b8a7e342a324c7030c91344638d86aa9a1f1944370467b8e4219ea368ccd50dc11b3e37486d08c431884367468f8da21ba43474d0d8d5e1b743344625896e1892685c00b0002147419085671a131aac38d86fa9a0f0a0413b88c89a0b15bc2bf47098e1216aa343c6870e2e1c8a681c21f04d11cae18587268e131cac39687048c47188c3844ceb85be33aa680cccb0e3933fe06381a299fb071c0e482ce99f7339c1824cf98d3a1946390865099ef339c1814cf5826606d2342c7210d0933ce18d849c99e30f9421e4cef85020c1a676c1350b76108a675c4ab0aee17f2674c1890956066245ec27d050222f2673ccd50d3933960aa819e99c712ac2fd4ce18a6e0cc2352c6610cdb1c6433646278c4e1a92376c60b0dda140a66fc6050e661a0e38586828cff1cb433f4cdd825e009a66dc18f036d33661f3842299af16ac2fe870719ab1c8438f4cd383160a041778307035a334634d8ccf8e5a1962666c7350cbf1ba432f4ccb8e5a1caa664c307198f1cac396869a8c4b063406582e503450c2e3128654834306340d0430986160ab41844cc58312129416a819889bf062c25f82ef0355137626f848109b9) (ReplayFast.packedGroup 6 0x393c0138ab703862d4c113849307620f641de874902022b826f6c4931bd9395e1be837b0425393e2498e4e9cab046c07d4e538322124c0c981c51ca3009c727c317076539362a18d409c972ae42ce8aa68fef06440c987f70fea009a724c2291541391e0458dfb00ba2a641dc8aaa83d710bc0f582349c8b128c67d85fc9c87071c0e282669c8312d4052849d0582068a71fc4a51c0538f60b78171004d38ee25e8189094a19e271cc317075538de25282df1a1e136271ac4a505be38ce68784da9c6306b4717c65909b138b626683c89af70f9c266833f08e235e422985cb02b635ea16fc2df015a066a715c4a70b8217fc69d82bc8807131c23a84ee857b0f9422e840281c70af415d81e901c514c61ec83ac8a2314c42bf85110b9138a629c81da9c2b38542fe4e278e62180a710ccc70c05067e061819e8e4738843914e258b16388e17e84c50c09347e03c8d1e9aef12c46bb4e218d96100a70fc2f10c0538762568e1b88f235f2367c2dd0b8217ea21ec6cf087938661ee84f29c2f162c30245338a66367270ac6930e4d384e1818e1199ce17f2347c68f05551a1e16e86870bf5383e1728e0e81c7038c1334e0f896234fa311c5710bf916b631185ac9c1b0f9c2294d7787ba35da705c4571af938262c587089c0f1c9c34c84d48e131c2430246f785fe1bda702c2fd0c0633340d64e03827a0662343c68705413806349873489e3131c23a84f08813102424e4dff8ba2180a325c4790c951bde07386f68c9712b427841838c96060a367c6cf0e6934fe06081a28c971944325433b80b60d742a8808b1a7e0cea6fec52b1ba11cb61c3872c9bf7015c082808699bb01cc66e4df98aa2078a6fbcdd10216351a6fac4f903c537ce03a84128573147c017862b0c5234ac336844b03aa1c5416c8215057137c6017810b1a8e379a004c08b0012000215cc54500b61c546da828d05e6096434182b89b470ff46d14def8a8a159a306c09f03be035c0b2860c9bdb0edc1d84dcd805a0da46e64de18a7637826f5c5290536021c33181d49b8b14ac6e24de98d9a10e26f3c51f1ba137960158d409b6300ac02b8db09bc704bc0aa4de180a23672223c44708821272670c04f19c1377e2948dd09b1b152c6c64ddd8a961b626c4c54b005603fc6c44ddb8e5217fa6ecc52b0641375e2a4802b021a35026eac54b03c5374e2a5805b020e362612980891a92078a318c6090c6202c219cc3391b120c82379c0610de5374601a822718bd1bce04f81010de5373e06283ae99eb0f9c67a4dcd87f20c8a6e5c3670a56317c686832282bb057430446b991d6223c0b088ae8c2318d430841eb83d61ae26e4c4cd078d371e26684509b4f15146d34dc5807a0c8c1fa81548d17184c34582aa8827098c2b08d208817104c205441b80ce106a6c2c4d90cf21b8235bc0631b0a093435b4495892a0f1a6e1c4330ba5370624c83c29a27148c04f8037045602c468983209b7f134c3034db99916350a6d3c51d0acd368e29383229b37169c6274d8382c60cea67fc66d1b6918ee31d80d88de70924379463b8c761842672c5330761338620e8ce08e5b01c43744721969a2d3c24e471b89a206ca38ccccf03551c5e0308da68e2b15140f147138abe0d22385c4d1078d1bc603186f08c9319246a145698ad2177c2f385b90a311c0e24a83c28def132c66d46f58962067a379c0d91b06078a378cd430aa20924324c6bd0cee078a006c64900191bbe2b183488dd315641a44153894a054a198c31706611b9e0c68ce48dbb0d6c6d146db80ae369a36cc05b0851112e0dd844a833306240cc41a9831606a20d6c18b03591a9e25b8cfe83af06ec0eb41d1837607420eac1bb03a9066e0c4819a832f06240cb431f861e0c7a192c30f064906ae0c581aa83cf06f40f341df837a077a19dc3110675078e0de81e283c306f40f0433d86220cf234bc3670d2d195e35386568c8f1a9c32346938dd21a4a34cc6e90dcd186634c86188c7f1a6431f46378d3218da317c6990c5d185e36e86168d771b7435d463d8dba18f2360c70b0d81191638586448aa71c5c2a946bf8e2e1afa33cc7210cf1184e39086128d2b1cb434a46898e5a1a2236bc7030e291876389861c8c671c6c31946098e3218222a9c6f70aa5140e37a85028dab1bcc28146c78de2140a362c6ef0a05122e36d848a8d2b1b5424546938db2122a33cc6d709150e6636383988c3b1b141cc42b98d2a0ae2309c6930571087633c821c807f187401f400d8c260032308c61100191826304800c8c2f185c00646198c320032355c18d0d5536160318d9a9acf12c46a9471186ba1c426a7c1c31acd074e29281d29a8701a46a7437f80f60dfa2dcc5f50b7106760c6819c833f06340cf41a5831a06920edc1c303b50d2618c834887e70c6c1f941b3831e06ca0dcc18f037106c60c781b099c70b8c6714d1580fa3452122c3671b7107962a281bd1a86079211fc23f057a0912359c09f01b11a5e01d8d84891b12341e141ed8a861acc0f68d6a8cab195415c86e90d2d19de34c86768d670c44359833b085605da6dec0c31b7712dc1d844498a861122305c5430c1536e601d8c171a1236126a1cd430acd356628e85431ab135b625b8d6c8d931c843644d85861e14746c24db780b6159c3808dac9b5333e4180441b862236a2207c41b081d)) (q (ReplayFast.packedGroup 6 0x2bc2b780530ad222a253fca7f06ba0d4c5cc4a7f97220da45d74a67805e00ac55048a9800e2cba389c3bf15bd05760268e2880a7001c5978555015e15bc15f82c9047607cc16482c30b260ef41334007815e001c029815d073a00261db871306d60d7c004471394fe0d4453d415d80a6001c58a8191032627a469c815d14c229cc5418227006a379c1ab866514fe18d41df87f714c5057615f82c90326064400389e91a7208ec029834b162a063c1b9837106be305c5df8aaf181e313c5d581bb044e379c1df87130cc219a40938ad7089a18b43a588a9013e015c581815d1bf527a64f4836b06e22e524f4ca8306c629ea209c12b01f5014e58a859d1669001e58a80530826299c4f4802b02162ef40038e4d1add001e5de8053162a001c2098a6713d2042c16482c3077209ac5ac86290cda167457186db16d6158c57186db1a422daa723c05700b22b6c1bf8ac296b300ac6d8808915b601645ac8ac29adf16745db4bbd80a6104c53389e90056064c0c88d39177a002428e83bd076e2b4c6d8862b1a220c825dec053162a104c53389e902162ef24f4c193032234e458a8aa90d6e2ae401889e894cf104c58a80530b3a35bc5508ab9005e27a61db8aab1c9a27a45334d6f962a167420980530056042c6b783b71669104e58a84131b9b169c55744138926064c0c884131a5b34e41d64d1396b22bfa209cb1500a6305c0038bbd082637346898d2c9b9b366c58a4d6f9c9a104e24c849309361c846f8859d00b6015c5db8b5f08262b4a696cdf10b3a015c5e783bf15b5344e6f8859d00ae01645ac8b09077e2b0a60bc11102162aba5e9c10b153d2ef60158e4c94cf04140858a988d6f167458a46af89320f02029cb1500a61674546431d813e040435b405380a629ec58a831d0b4e2a0a18ec3b714fe0ef46ac806314c5014e5308b150322064c18e4007962a06440c98053000e298453d831d9a7229cc6f3859d1a562a3437d8193032234e4539851f1ad62f4a003c007163500261db8b90800f2c540578191031a064c69c8007154200bc18e86ff0c5a00240bf8181153a2a6c34bc04f1add0c760c981911a722a8428f859d1ad6169c55c8aab076e2aba003c0070326064469c85a7073a313a0abcd2d157d00267238008800f042c01582271bce37c433280070c6a02c2004c001001204445574053962a014c315862d1a221bfc5de8c1680a7055c28e80531a221bec2ce8c171ad6169c2a2831d15562edc5af8db11be62b4a18ec31d155e2f1c6d883bf15ad0c761db83b9157236c457140538062147418e869706460fd4357810b0112014c02d818d00262baa029c6af0216022402e8191032607140f78a6715e2014c6894a67831a004a357c18d00262a6a0abca6102ae151453b81ef14e6379c33486af1779055e01b851d032206342b382450df6299c6888d2b064637f41fa8a73009a055a5e9ca7f0b4e2f4a689c319004d2ef62a1853f0a3a169c5de8a8d14fe2f4e1db8a82977b00c41904b598322063c226817495c3147428f8b7300a22d2255fc5410acd15a6296857e8aaf06440c98556858f005400b82c7093615bc2b44abd96b2074a057cb15015e2cca55bc05902f6021a3fbc09f020202c2057c7f7015e29bc24980450765148e5908351165d02be57080af0a462aac1db8e5a8a4702bc57087f7177a2a642d18ab50a460d7455985ed157d148e01481050b462ad402e80890c56344469585231542149455b4523805206440c98d39009a2aa454d85231b9a368c55985e715792ef601489e90b462ad41de8aaf06b201740448d410c5613e42a88d2b154607cc55bcab718be2a824f4c111077a2aba057cae10fee27a472f8bbd015e168c1de8ade815f0174188810b045600a404f85a317a62e74028804f16a22bd40dd81d30cc2199433486090c6a18b40578137010d2f4e08583531a252ef61db85a317652ee61b883bf17652d66334862d001127a624983b116b214946e886690c5a2b843fb8029076e27a46fb8db100ba0ef456949e98bd227a41ae85f30bde2f4a4f4c2bf04560b2412089e90bda2ef24f4cbb90926126c5d783691722013c578842305360fec4f44e519ca22eac1b78bae9ca30d641ae8bbe96b3064424981931ca217bc5ac4d45864235140444e4987722f1a718c4bf1c612e1602d8d8c96a7064c0c78e5495c3166459a47f78926064c0c88e510fed2ade5a98e49156d1fde5c28ae1057e0b2412081910586124c0c983b107660c5c01381c504d237b472987f716a6398c55b4b53844e08ac5a94e539ca609341248b6a9ca71264249849b1596092c5724ded8326063c6f64b8595c20afc164824103220b0c2498193031e2e145538b87169208b41d883b3062e009c0e2826916b61fdc1298acd1bdb0f6407d4ae1857e0b2412081910926064c5708b85154e394c5a4822d07620ecc18b8027038a2d6c6f681d316ee19842a880690cda078c0c787d5077a0f6456680d10e91394e0c8849303263942570c1910926064c5708e519a720eca570c2c3057e0b241208e531cba099c57081910926064c7318e611ca1398e5518a991542092411487f69cc30b0c15f82c90482394c72e826715c2397c11587f704f20f643a44e5f89260ec272ec493077a0ec272dc5a5155d39666a480889c9f0bbc1824ae1857e0b2412081910326) (q (ReplayFast.packedGroup 6 0x2f52470cb33073a15a45578af506d62d7457f88e10db62bbc33a862d156d2bd65578569156a2c1c5b4861115e92abe56f836b159d2a6e003807d00ee01ec02a800f006e2d3454d8aaf15be0dc456b4aaf869602045998b5306e227a41b98b03155e2d8c2998bbf0056027c124841701ae2bcc3148ab696a72ad45838b690c2200ac57ac09f01ae18a44708ab715e92a6e03b807b00fa01545a98ab5160e2b7c5b4861115352d4e02a807d00f601dc2d38a9795ae2c0c5578b63153e00ac04f8249152d2a7e6d88a9e969b0b0c0038077059201f41338b3316b62b345c18aa716f600ac1b88dd3170e2c2e2b7855f0b252c1668b85fc95e31b442fe4aeb96c6092456b4ab387aa0f0a53dca7b16b5046608b8119000d2aa623e84ee954701ac6e04aa18932313254ec499189a001a54dc02b1b62027c54bc0d70c5102360468dd8952306440c981c500fa009a546c52b007a18266a38c5e83bf06342498193019a012c1d5416580b6022206bc1bd0c7219b40f181df01ae13fc0b28608951313140d648bd86b22ee2332cb7b178e36345b1452389560b8c2fe433b99a20c120a4c69d0601048e2318161160902be1ac8dd6801b00340a4404382fe10c419d4037800e2c5454f810102162b140358a6e800f001c16482bf006e081411d4037815e001c01b85350086076a01bc0af02460e7458d8b15000e048c057839d153e22f416482c3006e2c2c1138dfd0cca18d43fb8522917b2c2c58d803d1179148e5628b53077a0ee413481ff0a4529de5448a7706a20d9c5d74a8997222e741ad8b9894ef29dc5d94a838a462c6a53bc34f179529ce1ab8363172129860138319078522660a08e2a8e972da42ce8b6a8d5f2c3c1258b348c232b7c1248b6883e72d141248ac882470b2415f874b047602bc09181d18a1614542bf4123800e124c1d6819103260c5c0228026810f0b241618193031e03ec1df826880a70ccc357400780a6074454180871756017444c8b15182e2abc003861109320f045308d9716c607cc0918c4e94c3014c04381d117562a0c58a80070c2202bc1648191057e064c1a98713172a34e411d49fb9b2e2d7244cc1910326299c69c856883a3014c0c884930326074444c8d2d14e52266043805309320f0415f82c9039608ec58a80af000e014c04386110e2714b468241d1815e2c540038053010e184429682c903220afc0c981d106b20d945c88d3904761c4c6828bb68e2712646af41d1962a014c60b8007010e18440e88aab00ba06440c98713154234e42b48aa90e1b02243158d110e1a0c82389c0af0a5a2c5416482bf039608ec2cf8d05157107460298493075a1c4c44c8317057e0b240e5823b162a014c60b819103260744013812b0e91074615f82c9039608ec58a802b00a6305c043818d009e0cac197896913f62984578813f028e000433181d094c300ac02e812291332c540298007010e184405782c9057e1264249849b14c208ec390852d1bae2262530cb1500a6001c04382070c211c4e58a82270446014c0578007010e184429687131bae1d2c44ccd0516a91d2e0c88493032634b2389c2270322124c0c98d2d1699184655a8a8917862ecc60b81910926064c3088d2d16a1184602e83590056048e3868df6810f014c0038b1502462f0c043859f17a9021e0298493075a001c0918ab50326064418c8087038a009c0298b1505920afc69c823b16a206ec113804f15ea2a2460b8ab50052063419783bf024e2b7c45f88990e96015c04f87f7027618422f3c5e717320d945df45e786d20dbc5ca412383fa021e0298b15010e2a0c091808714c22c540298a83021e2a5c63541238b3e2a32043c05309260eb409180871546016c58a8053182e06440c98d39152e299c55c8413811235246c64123810e2a8c0298aaf162a305c091819103260d941b78aa9156634e454b838f1b02299c55c8a9b153a05ec5314087962a014c60b81230322064c015871314ee34e40438b63168a0dbc5b2838f1b022bac57d805902f637ac2f38b6c810f2c540298c170e26048c53b8a970056016c2098bc706de2f3c54884191b02021c5ed8b090c52153c1538cfe952f0afc1648193032234e411d8053162a0b0c1df812704ce22da548cbcf071e360457b817b1611104e164819300a61264161818f0b02104a53bc05318d5104e1348413078d298e02d8da11b191c4e02984930e260eb245ecdfd1a1a3762389cb1500a6305c09182c903220afc0c98d3904761c4c45e805b14c522f645e8a6396c6167c5b548bd80560224314866d0326064469c8d8d16aa37dc29485e917b11c4e1bd83bf024e22f2091c053000e2c540c88193156a2a245e18b690246167c5ea805b021600ac1b280890c5618a4688866d064213e436c871291c306440c6804d029d014e0038053165d048e5ce8d390425014e47082c900a60afc091823b14ee298a53dcaa316d62d7c18e8aca94ef070c0c8819306323472470c2bf0592048c11d8053058607cc1348dec8ad300ac0188aa8824702bc58a839d0ad22f4c02982c90586048c0fe8268917b22f44704a6389320f22091cded162a048c45bc8b704ee09cc45d48b7916e09f44634569962a014c53085690bc62a5a454cc1d016115a60fe8a7b1522149c54682c9058629dc1348ded14c601841038a7714e637443528d8c80a7) (ReplayFast.packedGroup 6 0xb0c1338d6309321adc1e34053962a00a45998009059206441618193058e0234029831915220e041dc8267076e394c40a802700aa01ec1d282c30592099c7298813102e00dc044862b0c5219b431c8321153617bc5b843218932124c24d8ab916d62b943068b08858f0b1c029c05316410b1e1638b1500522ccc18c8a9107520e0c190808701fa155458d83191522064c0c8802703860ce401880890c5219b46c683bf0665155602d8b0e86430c640148a910642016c02b8aca86430b0c18c802915220b241338b150b6a064c0c88383004e0b1c0048b3307520c845678b5d049215ac40a432183862ccc1d4831900522a4458a8031011218ac3148d110cda0ce46ec832103e637d21c1c2c700122ccc1d4831900522a4458a82c90586015403b82670a9e081c1c1454f8ab2358a1c1c5b50666167c5ca866500623962199cb5506662e7a19ccb4516ba0cce0178338858f00a458a8053000e00dc1638055003a2eac548807b00ee2a5a163c007003a00dc58a80291666002404082c905860ccc1638559152201dc13381271192358c72942c7800e014c58a8009166607a4163433398d6001c0298b1500122ccc1bd82c70aaa0e0a163c59f176d014e0048053058e081c53342c79666186c029408d873a0e942b4405396660b1c1d28053058e0ccc58a8b33001214b424c856f0afe0e941d48223047203142a783c300ea179c0888b63011a15822f3c05d151a27ea03ac193031e098c03a80fa8b6b044445e454f80ba313c5a581110e190b1e59980090666001c0f4805d006e0224314866d162a0b1c0fe833314f6394c6fc42c780ba00dc04486290cda001c03a8b351b1a2c3a0f4c2c9058615bc2aa8593058e0ef40f442c789320b1c2c94419966606340c980cd044608e45a4852b08270c846868c5e870712646b182c781ee0f0a014c02916290976123807e8053003c003802904ba1aca134c5ed168109765998009001e153c003407f8aa21922014c00f000e012c0048b3305920b0c2ac841303ba097401484191b020e0c163826900fe2c941b28b1a80ff07743578b3b15f20a9c507402980b615640248047009600a400a800f002e2ccc29685e700fe16d45748af302220ce619c80888b6b012c2f3805b005216d431586291a2219b46c6832100922ccc295854f16a916d60448dad02222efa2a7c52d0ade03242bf407f8bce016c5998aef16962e545cc807f022236b45318deb0c522e7c5d1866d0ade14642da8ba70a9e1b641df8ace8ac7158c444813f1139158e0a381411101104e00481fd161d0ce63158d111bb1097600781910932126c0c7825d0bc217cc0b9845484d709ac68a417b8be6179a03fc18102f62e62004c081166601fc19c83a9155e104c1b589e90012158a0bdc17b1a25104e19c807f16660ea45ce8365074a2f0a19ccb2f00fe2ccc2098339006215822b1c59d173d0ce62b1841306721ac41db8b6300b61ad41db83bf15ae041472c86da8d63158c209833900fe1ac45bd86b7874a2cca358c6b71ca61ac402b874b11c30414044474b8c5219b438a874a8d6f033c358c59d0d61158e20983390ac62c5447081050d6d23861df83b716f622f60828ad68ac701fc19c83191522011c209856315da2bcc2ce83b715ed158e19c807f08262ccc2b1862b1a22238235ac3b716f5158e2b180890002015c0c086b5077e1ade35b86b08d6b015c7238ad68d631264249849b1c922b92209c5a716290ce603f8b33117a0ce4209861b80620ea458d4413966606340c984130b4e1ad407e83a5019a238411182390d62186c62746b58b4e393435a48e1863a158235acb33074a2eaa209cb33001e02fc2098d11063a169c2b0441388261ad46d78b208827064c0c7805d00b6015c5af8ad304c603ea19ccb3316ee017419c8413011218ac68883a507522dec6108b7286730174599841301fa2ccc0c6819306720e9406683a916f6088c11c8b7318422d24358861b8c36112a19cc04b16e62b842a18338917b01fc359cb3309320e941e04561874a0ea45ca441380620ea45b9407f800e01fc03a856108261d2c5ad4413800e01fc03a85611666238457184130d6600ac72546b38a8a001c02a8037011218a433687150d66092c6a08b768d67151401b8d41176d104e0038055006e2e0c55a8b6917aa00ac209456180fe0ef4003807f00ea238401b85610d662ecc55a8b690056365a359c8e100fe158401b86b30a8635040158dcd154d1ace4708b770b4e2eaa2b0c8bd17860d7c5d5407f91c2001c02a8037166601fc5d98b7715a62aac04f8acd1b6218a433686390e2e2d7c06c8247049a35945db407f800e015401b807f06be150c6f2854306be2a646a88a9e863b1474190407f800e015401b8b3317062ad456f802b156e0224314866d00fe2c1c03c8b690aa21b6203fcb3317062b7c55a8007156e0c745ea803711c202040ad807f0ac21acc1238d628d672ccc55b80550056022431486390d6507a60f4826695c72b8c1af8ab7956e0d645e14ae397662b361b8836b17560e745c84ab786be0d4c1ce8b9c91c3001c040807d11c2084a557cb8306d62dca54dc54b1b1a078c1298acc91c3001c03b807d00f6015401b8b3315360edc1ce88e1170e2dcc5ad8acd17062a9c1b58d8891c323845578ae30b3a2b7a557ca9f0c5219b43a586db1bba)))) (q (q (ReplayFast.packedGroup 6 0x11a62608488830f11a40c34a7f819608ea53dc45d19e129de2628c1294e7032c6dd4a6f8e06114a533c2eb0609298e16b85fa8c030b54169896e84a309443004a61899a01f22c2c0ad1809096610d858504b1293635c898e941f1c3439b49fb999a06aa247c48f076527a61788cfa8f2f1cac0f442a3898a1e5a12bc2a304ad0ade2bb8215045d0676065819c81eb03d46b042a9895617f2128c2b704a20aa2489ccd50bf903de07b8daa81e712ac1718913033103b607980ec92271cac67148bd85da0bbc4de48b79956328c2ca8ca69133127c6794843929a05b448940ed81da009a40bc939149a05844e5474b89661d2a0efc49303be0ec240ac27504f627923f1c2ed0fc5204e67c83088fc70bac508479781a206b23a8c4b719320e940d1474b864e0eaa396c27503f11c861ea83ae8db7087c14186da8e2b0bac67d470d8c4e0c12377c3d518291ba61ea83b08d8f1b5c36346db85ca032c12046d9850631d2367c16d098606aa16fc4ab05bd1ae667584ab0e560b7a35bc577194d1ad62bb8cbc8d67033c1e58dc88d63063472046af85ae3912353c0351579199601e8dca8c930d446ac4011802235b2244c2fb1c2d01d624480748c3b146c55f40298a5200a230dc2dd113118462628e048c1b0b6c701442980c210a210ec1bf0439179e189861c87330c4c1cc43c9898a0f221c9c2f707250e1e264838683d30b8c0f441db895e076a2dac03d1bb115a60348df881c70a1c0714561894e1b3a2abc3691b15155601d8da28a9f0b9469f453599ee30f224dc18d0d4d0e062688380809314d4024448986322a4203ec07d0ddd10660288d4e88270bf46678ccb098a0f240d585cb02b61152126c4c50e3a1ca46678ccb0c4e06b4711824d03f10f2617e8602872f129c09f82e303310e4e2608dfe870f0f5c1e3438585a609ec18043838df62afa1c0c2ff01f206e219cc4bd09b10cce67283ac864312ec25284d88547332c302860109120a8c348400d813e00cc00642c9898605840d542c788c21372134c4d101d2336a12ec4d90473185430141f385e2162c13b870883d312ac0cd41db87ae0ec20bdc04f081e14ca091c4b703450126024823903b5046624e839b078d025602d8714812334446e2408d8e5a13342978d23096634da03ac52f06f601f46ce86e9006f12cc67a402985360752004c327072d001e0048a6f0052001c0358118800f2ccc03a8029006e02442b081910932124c0c98007074a0ea4277808d06322a440138b2516360b0c164826706c22dfc56d8b6504920f3440f408d811a2ebc5d58361172102360468b9906aa2e52046c34f069a2efa043cb1b16520d3c59040378052158459981910932064c0488007074a02645308b15158a0b0c0e28e43102a092458740298ac22ccc0c88193006e001c1d283a900520714013831903fe05ea014c5610326063401b8007019a088c59983a9067200a41a5818f011a355c04382470792024c209408d806e001c2b08b33067200a41a583a90702064c0c680cd04460e9416481910586099c046809503e61d343a88026812b00a41a58b330ac200dc00383a506720ea40c9818d019a088c1c0825d01260e1c20c8b9c811b0c8404982c6806f0254014c07516660b2424c82c309360234003803700e201bc035806d04ce114c014812304d22e0c5bb8afd16fe07a421888ea84d301d40468007006e0b0c03782c900d6099c091802900e2126424d806d08a62ccc0c7861103d21ae457d8249158507a653b839d06660d5c1b68bae824701c424c849b00da114c0c788c9119a22ac0918886805302340038071166607a4038802884bb064c0c680cd04462ccc19c838101261552046c561011a026a0bdcb33032606340668223067201d453b83810a9e2d445ce80938a560e0a046cb33074a2a8203ac07502f615840388385013605ec03a8071070a0c642b081930322009c0038b3307520e942ab8349089a023424c8117078e2cbc0628712811b2c6c592818f06c61f8c421879702be2be203ac00914de024c599856100ea023400383a9162a09a412e8007166612641e180eb0672153a134c18f0932064c1e1811901f509765398bab06a22e52046caa300eb01d41348b3305920b0c1ce83a5011a001c037806b04ce0e4c12e8b14872701ac562425d80de2a0c587824901222322049c269165d01d61348499069605ec1c883930ac2024c5c18bb30ad209745b483c30932046403a83c084bb15a40c9818f00d21bc456f811904ba03ea2b4c06f00d62da43788ade8ac3003c02080068127158404985b4867306340c985688127024c19c80068b6b2ccc0c68193153a15a611c80cc8ac32a741a583390a9e0e022aacb9116ba1bc4567454f831a064c0668223083214741c18d9a8833169c5ca4413972201fc5ae43c98932124c24d8721168a01fe034807e870700f4209438196922dcc01e84188673126408b83c286672bac5bd4321972a042456742c7989e0424564417b801229ba029c03d0a56317a014c49900d60f22004cb330012014c01485f314fe0e74728408d874a00da014c02900122ccc164849905860c64548808d000e01dc133854f078e002458a831900522a440468037000e01dc16182c904ce081c6a583d9116d02360298b330752002404683b902f50236599831900522a4400485590592) (ReplayFast.packedGroup 6 0x2a846ca81aa96130a345844b5d84fa2b7a5adc4bd05ae0bc426d870d8e1a1baa5acc2d704fa15dc7088ade96ab183c26e4b53831e00da5a8ce23169b185426e47238ac217043914b4b85b60662008c18d002100a601c802887e30b6c71f429385260fc20f6c06903d9035e02f80d696930b5c70a4b0589462c125a2cb45149e119c49d4b4588d6119449e4afb85aa2bea126c2ed0499193625e864d09b12cce226807a95ff0b842fd4abd957a066a578caf109b12bee557819a95e7128c26c4ae985de0b22565c2ef1a1523ae0818105020204245f04453899a114a087c111021e2f7203dc07b0691224e449888f08c223aa474cacb11d12b8e25e8ac68a0b14141a442398472136a56dc4dd0c1e0c2211ec1c30479224e2358892959b125c1e048e991d2223a11ec1c704792b2e235846511212b0e02e86489127117c4494ab7956e24f42308a54956f119c22c893e8cbb12f417882d70cb9097625e825c954712dc1d5441185ae393a05fc0bf004d1026208840893bb12fc71781aa929b339c184493985ae33dc53141238186048a32cc4db0cb206b2474c46711d1210e2358085079e0dd221cc4bb087117162e28afe855303141ec853c832f0b8c3288cd503d20aa40548196902f34042fe46899086205a331c08b0cc6317a00fc01f0d11210e4ee8842803f007c00c80fa8dd333241c9419d85ca0672151c4b30dd10a8617d82a283070b44150416d82da060c1408acc88271334209418382da2a8c13683090d36332c0fa82470306063425b820b040208345fb8c5719462d0c63285450a3e025433686f90ace0d2c042835f06e624e46488c9f0726111c4a64aa382da0a04566818301fa18941454a8385ae17f215ec1410579268e10a82d90c2524e649c8085149117fe16e85fe82db060c4d189d314620634522816d14b2291414689411686094456d422f8cf6184c14a822e93d334142b78b329347189407e8ae9036e27e450c828b1585204e409860c8b9f07ec5fb421b827a053c61541978ae208fa0c1c9e90436173c1418acd03060a044cb418393460a0416d81970216060a511c2fd15e5060e4a08afb0305268e1408a308b730bc457143f187e216e2493cb450c091a1e17f80f91c85173e0db821a84a3170425381410d0d00262b5847b0011086e12885cf117a086c4bd8a0b05aa12ac59a8926843709442e788bd04ea086c4c289c505aa2a8a10dc5cf04ea094445e89e905a2086c551895e843722f411182d104ea181c566830716821a6c10d869c8b9f09445418a1884a309442e747e399d2338c09a8ab68b9f282c50c8a1112f60b5439582810fc509463038b491446063c13a8acd04ea0c2434d8ccb0d3a33545a189e90446086c4c2898f0ac20e4c4d080371345086e665865116860b5410d893119d211a4565421b967e082c0fa8201041a2fdc6328c57194606f402d8545005e147c62f86611a5619b437d8db50ace0a3412880850d22173c3d4821a9693181c5a4472b96521cac2b04b49831e28c4522828d132e25045a1813d18722c24009803714b12d161718a0e966b2abc30641d983b2032411f4b338a0a164a584c163165d2c1e2398d8695eb162c65f4acb827e2b2a0cbc9d3146229144a08a77027a196c3288196949b0dac2b34a2385f60bdc50849e9944629344af898f130a0b740b689a30c0e265c5a18b4113d22c1a489c72d19a61a742408912956f16ec5694a4d9446265c4b7857716120b7455b828d14ce1a6c34e8cd50bfa121452681b712f5288e5848a230ca21a74574830915e92cbe17b85d11aaa0e4a0c1c13d03052c264c286b913d52b2e51e8037147528962cb85fc875f15c41d74a2389562c223f1ca1914462b2c3f183010b761a6c34e8ccb0ca20e4c6748a25096604d45694b2985b612a40a38198961f1a745334b098c1a0b7c48f4b078ac200dc4d046cf85ea1b3a581c65103312b2e50c87e312f62864565830095ff171c28c4ab589560b8c55a81e895fb0c6c18b841e95f7274c4a0815f14892be609f8be695ef131417e81aa95130bf454443b389660eca57ac6b913f12bce1828cd114ed2bbe2668cf295db03e41e14aeb844202ec0534a6f899a29ba574c28104fe27e24eec16302be2772572c3271a312b8e507860495c308840534abd957a18122c7c58f0b22146254ec3e708e212cc193841e854b0bdc26283c9054a06aa081c103153a03fc0838c1095bf0b4c1834ac38b162b0c2838cbe95b700dc52b4ad780f605da561c5770b1632f46828cbe902b20545618a1895472a8c56b4ac384ea09c44fc467f958617f212bc2fb0cfe095a56bc2f1060d1a26039817284a30bcc665868904a21a42569c47319b12b3e26781b8949b085452682f30d212b363038c749597339c6714ac989660eaa562c3d102292b0e2408604957b0c2c39a4ab9999611a255bca4d13e12ad632b8dda955f33e41824aa789522a9a555c4a905aa2a9e09f819895473344151406f80d601bc1334aa185c633a24fdc2fd098a27ec71146ed85fa1bb254fc1b500e6336a54ecbe317fa0434613410397c62f7c0818bf895370cfc54cc4cd07812a5e020809a82db130c17e839302da27ea0c1c2e3030633a2548c3d102252a362c98caa9507274c17c8a828ddb087c1338d03019e16043768a889507162c15186ed999a388a10dc21b0dd9)) (q (ReplayFast.packedGroup 6 0xebc1fd80f310f61cac41d43fd89ce2c94593865319310fee1fe83fa81e70fec23d8317063634640798556875f0ebc255842707f60c5c370865119aa07a429180a90ae21c822abc4b315f915562aa8557062e13942758b1d163633ca2aac31718f10ff61ef8554875f0fec17184ab0cc60ff41d7845708ee11f423d887f0f5621ec1f286088ca713a42718cf28c132a9c09f84ed8ca61b2c20043af8cc6115c25583af0dc211dc27643af87960c5c1d743fd87f6198c1e584ab062e0ff43d0860916c6115c1e5831909b213b425c84bf08e21fac1e180e907a61d923d0c3cb0aa9182643d84b30c110ff61fd866308ae12ac39583fd0dc21e8423b883b09db13b426c47a188fa198a3cbc2f10609198e1e58317063219262b583948aab12bc30444ed897612fc25c83cb06321fbc1e180e907a61db226ac4d510ea119c3d244d588b211843d04427897a136a1fdc4ed10e21354255864910d2109c1fd86e1097a136c1e58554884f198c37084b3084d0ff63288cd515420ff4671466389da21c425584dd09b20f2c3cb44ed895e0f5c30440f38b7604d407944d588ae1352213c3170636194466a8aa119c604d42dd842689cf13b45a084e689ab13543cb882f0fce063c2738662905f12fc1eb88708f2f18242578663897a21c226ac4ab0f2e0f2c3318a4d09ce21c426c84d5105e1b84259865110d20ff455044e789da13842738b4319e529361e58493105e21c42768b40905f12ac18b831b09b2135437085bb0ca22a8409a83fd084e21a2331c6630f2f12ac18b8609095e21c45b184d88cc7198c43884ed0aad198e1e5831709ba1b843288cd503d2148c0548571076621a4324c72b105d182e233879a8c130c5c71c83ad0ae21756054855d8f2e148a2abc3171905155618b831b0966107c56483ad0b7615c40548ab487f73354328831719c62a842dd813507f61094434453987fa0c92277c5250cc5022602b810706e20222256c66d1916360c6da405d80ba00bc304444985c215dc25185fc86db0db464d8c9306ae321a1fcc3f9188210cc64743f9886210bc62143f787f230b41fb8c3487f30fec1fc8c7e886f149421b436d86da32541ad8c8486db0db41aa8c88883312b42774323807a0c8a18ec2e319f6148a120c4ef0c0d07ae0318dae80e701cc1ac8353172d01ce542834d14f901a60f78068809b01346f1406996222ebc100820503d611240398a7d00d234f41208a8480d307ac1028baf063a1be42248a8100d22e8a039c1eb040a080453c8baf063a1be4336871714ca112454080691b1a2a3c29c855d152a35fc535807319161bec688851d06a208d40f68a87025e17ac5348419152514e61028b950c9229f2224c1eb040a080453c8baf063a1be4336871714ca0efc0f58205151e080453c859d175d10661a88554863b07ac102831d14fa080453c8baf0b4e168c542833d873a2a2a18ec205040207ac53c8baf0a8a147419e856715020d8c2ce8ba5150907ae5d781eb063a0d7c02d8448863b07ac33686f90cde34445d78201063a155c29c84191729155e12085398a7217545ba8b810aae2e2a2eacb7f1bde0dcc1b5859d174d14e62fa85390b920fd42f28ba90a3a0dac6cc45658b462ed218ecbaf04020c745ca8241083310642d38b7888332df45d6855f0ba90c760f5866f1a222ebc1008419063a0dc41b58b96863b0c745ba85a7172d0c76018831c883317ac0f5866d0df22ebc2a2820116fe29345ba8b93076e2e420f5c05b175e08040f5837106d60d7c20c8b7504822df220cc7171b1a15941208b93076e2e82120c241083115965e48bad077e2b62120c2cb058209020f5cbaf03d6182c2f28ba900621592305cbaf03d6182c558805b04022ebc0f58b170df2363438b8ba115a20efc6dc8b9295632ebc0f5860b00621bec688831c8c172dfc6f745658a3a17d429c85c907ea0c8c6848dee83d7080458b805b175e36340f58b8703d62ebc02d85651b662dc42d1860b0092169c558460b8b4e2f122b2cb950abe2e7a0f5c05b1b1a2ebc38b8b9503d61bfc3168b710aca157c30583bd15a9182e5d7805b0c1607aa2b2c39f157507ae02d8d8d172a2ebc10382010b4607ac2ae856483d7168c02d8d8d0e2e2e542b2855f03d60e746524565873a2f5a0f5c61d172a014402d85651a6a0ef41fa8ae7083a10545608add15aa06040f54baf840e2cc25d5c02b021a022203fc5f70b26091c03f4ba797622e6c5e8855f17292e961db8a8e9747322c6d745d58b3a2f22228c5d508a12e7e2d38bac973b2e741a8835b17352e765d88367172509061ce839f04812e666a18bba971309e44464b798b362de42af8b88972b17dc2fa81c3062e14ec28c4b918b3a2e825c3c5a717912e0e5e6839d17812b765b38b810e2e2b725bfc51d0a362e92352c55108521a9402944378452317a19ec51d06a235aa033c067086e0cf2369c58b0da519661e980d10cb12dee17784bf158d2dde17085771609196625f84a30cb12dce25f8b048fef194466a86990ce3054c67146638452198a31ac4290fee18d43384b71805636925b6c02f01112dae2a88d4c83af00f40eb4b699b5233125b2c2f1098238841844239897a08e2368c4b3083d14d6168827d0aee14d217ac15f05ea277226ac4ab09aa1b446714b638dc20ebe3288cd503d2148c05483ae96bf) (q (ReplayFast.packedGroup 6 0x9162a0824481072c5c5a18241091a11dc2f8849101060d9c105833c86cf0dcc1af836b17622e6c1db8bd10b2a0e745e6433d950e0d6c1b38a8114fa0edc54785950679020e2a285670df61be437f8d2b0cda18b4041820b14e1020e02d802f012a2db4225824701fa020a248c1f5162112360348b0c88ef17941ca445d85422cc21f2c9a30d390e56034851f0a362d5a1aacdef0ace15045b742419686125c24885f104810d3659b859d16610c8e2f88a86863309b40348212862f01ac04d42a18bde2d0a0ddc03d1a2234ac19185c103a906d66c786dc82f7047c54b40ef802e12c426480ef02f60b1416081b5093633740d0417b802e0f5c258818d099212740bd80c701ea04c427b82bb034105ee258818d07620eb40bd86f482430ec40bd83ac81e71cb466882a0817f0a041e98ac6810f005c05c80be80ff2adc52b8a5908ba250200bc07f01e606ec22b834d002e021c18b87c6810f06ec22b81210ca6005c0dd808708ae0c5e251856b06320c5c1ca83cb16b504862dd80170946298c38e872719961a6425e80170376115c1a68319062e136c1e581210c9217b200bc1bb08ae03cc3ca87c308ce216432984bd105216ec16e84a30bf61c743938ccf0d32005c26d434f87a60a0456d41bb87ca0d3c1aa4017802e0c641e581bb07810d561f284a306aa1b7c66580f30f860634269860708ee2d0c577447790be0e4c42041bb899a13440dd43e585e2128c16b83bb067219343708cd50b3217f21ddc4a30cb90d5600b831906a90db6252833906c3183c159435589b2137425c83cb07810c6e168830483771e543f081bb10bd01ce26780728593343c55342b385aa1e5a132c27905f63822131c4bd0911098617d86d28463318c654825318450306060823a810f115c1a6808683770bf41644175894e0f940a0872280ff01fc29840878c1621a2039c0e7010d009640b8e22803b0bbc5ae40178a1a144c2c983bb06aa142418c8017099206ec1e1826504c609842bf83610dda155a00bc0170a1a144c2c983bb06aa0c6c22b85810a620f4c25e802516a20c5c25b83ad01522a8c2b88361003a1f5c383827f0cf61c2415982ad0461009626e86df1996388c2ab401d862e2a8c1b085710fae09fc2d540178a1a144c2c983bb0a120c6418b801701d612341d683ab018a15fa00bc5810636144c286859307760d543a382fd002e14c41b687350cbe1a6422b873d09ba0b242aa84770ed9005e1aa87470632009400e8017062e132425781bb08fa11d41e185710e7a1d7c04d876d02ea09840b0800719e601cc58044d585fa19321ddc3d70a620eec1e5858107aa181c26a8b431682226226ac4e31b22214a1b0c317096e032c1d6435586321344576431b8b02144c286859306360d542898509062e0d821aac1b700fe14c41a687e71c461cbc66a86250892200218dc5130a1a164c1a6835500fe0c6418b831b07aa19640758ab3099a198c68c831706320e5403f85310bde135464f46598a62181c64c80f307a61d0a329c4b515f9044e14081128c132ba46688e4e8bdb1e6c230886c89c70c5c2718c828aaf03cc3d8455587a60f343af44d789ae343c1f8454d8b8230d2298c54d01e61f4c18b84b7018614c22a6c77309d7181c0b643f787ee30c20cfc4b7033d13a616e8cf70ac1139e67c819889cb0b5c53344e3863232442ab83511945126617d864c89270f4c26d436187aa0d8455143fd8dc233542b041219c3e172c090434f896e0d3a0dec4af03790db6711874686c318942bf435581e61f1a1a7c0f30f850d361a6835506b60d3c18b855718f90d5618b834f063231da1a7c34d069e0d9c18c855719110d361a6855719350d361a6831706a231ea1a6c319190d04de2a6806682430c6418d8dc6810f0bfc66d407f895e03cc043812107ae04dc03f830d88fa06f61eb8c1a80ff021c3e384b100fe0c645918653183501fe04385130a1a0c6418d84c9093a2b341e1859304c601fc5884137810e048418d8b4309ea11f43e384b1026d06ee2578e38826f132424e4121831a1f1c1ef849909262aa2043c319062e021a079c319062e03cc0908087826e06f40dd808716420d341fe41bd86322c8c1a88557166106ee0dd831b037a0c3427184e909390c3618c855706d906f618d84e509d612720ddc13706323244273834f07fa327a09bc55506320c5c58e8c8318ee2c6c1aa865318f5048618b85ed063231dc07983610aae31f41ad865909ba1b843288aa106be2fbc1a58c790c1200cc18b831918ee0c3400e80170136048408d8c671832018c04f86cb0376185c09c81370f1506ee0de81bb0d49196632c883a8d9719d433487171bce1a9662d81f1189519662f68317032a198c32c8c2c8cc7009400b814e8cb304f43d546098bda0c5c18c8c7701e60d842ab8c7d06be2fbc63c834b003a005c603811f013517b607983610aae0d2c2f6835306a232545f9801d002e026c090811f023608140fd8c6d1812307c6288c61044e1a922f6c0f30632155c6448c9106ce17c464345578632155c2f78c908aaf155c1a785ef0be6327a2abc3170bde320a1b0c0f306320c5c27385570bda0d8463b835518f50d861b0834d190d155e18c83170aae31dc1ab8c7c8aaf0d341b18c8889cf0c6418b8c83069a324223dc1bf0382184a1fdc2f90cb10ebe13b81f881e7) (ReplayFast.packedGroup 6 0xfd46068ca7074a0ea464c8c830a5602941928bf70d52084408b866d19461c5c61241bb838a070c2f281d10bde084c04c81ba83a331c40488023002a053c61582b307ea163c58a81c318922c4c58b865d0a520a6c01487b70cce1c3c2e181d10b620b9c63782ab19fa08940f482e90ca906ee0ba865d04fa1df42e488088123071400a801b0046070c048822b0c9631d462c8c71189217742f7852918e6084c636809b0696187437d86f9037619b46338d7f1cae30fc0f68c68845708ac0ba8837101219744268659051a099c365881f0ad6299c58983e48457197425184f30efa08ac54187290c4e2d7417782ed07061de2115c1c3018608ac2f4456b85d60bb43528267101d13ce28a850b038a070c2bf856b0426026427985c88bd3300c1148c048b931fec3ff8a6708d60f345aa456b8ad617240e185ef0be6315c63a8c9f045211ac3ff45c98bde329a279c57704fa31ba1c1c2670f01094630f82b104a1091614682508123142c28b85c90bca17642f485eb0cca13cc1a580150046070c193864b048a330c65b8cb3197614ac04883828ccb07140e182130cca047c37acca318ea169c64c46658a16145c2e483f503861aac20e8c57181a328c63a8c9f1906089c33246ed85aa2abc55546cb901209bc40f46a585de0bac3ed4697872a1a72133c1c5038e0bfc133465d85a20b4c3fc4659906e21343d387f105a2288a305c4bd0c09091661d8cb91976330c1228cb688bb119c22e45ff894624e2159c5ff05661e722ffc60b0bfe20c2325c64b050209f43a4464b8eb209fc3fe461b8c361fd413e88108c3709cc13b87fc8c1f0b842bb83cd160915362518afe89eb18142cb84da84cf039c13344f3838a005400d81c30bd219621fbc28d165d0ace159878687e712bc27942b3828e1dd20bac3f302ea1d6470e8791104a142c00a80230a2e17240aa83f710a905d600a8023056613d40aa819f05660fcc0ba44f585660fcc27a817582ea1ce227ac2b309e312c470d42b387e6142c00a80230a2e053c27885c90c1e13d42a687b7106204fc55582b30ca21bdc34e83af101915362a681410bff04f43e4454d986a170432e44f58ea61cfc3b0813d0a9913c61f98e1d0ea61ce427b873e82eb12c400a8023037a11e40aa81a105ca11d422b84f10ff2200c0ba880689e315dc0cf87530ec2186c3b443f7828215321f9c3df0be206f21efc3df099212c4278818d002a008c28b864b02aa0fcc0d082c109390f7e07e85ff09ea1a5c0118015029e142c28b85c90c1e1a941fb83df1b3917fe0118015029e143c285801b0a2e11e423a847d0b92183c1a4809b1b3a1a9430585ff186a170441546a590aa197441843f78c160fda307c60f0f391a5e264864a8cf715dc3d94663832e2c3a1cac65119aa0e5232ec4f70f91196604d82128ca70bc430f464985de187e2db85608567183c30f84a90e560acc412461f8f6e1efc3d682d114461eea307c7870e561dd2305c13f02821eda2ffc5ff0282182c61783531859182e5f58be906a217cc5f645ff8ea61edc0428af8830f02140c345ed844e163a2e2c2db166916de3948627063516ae34d84810e31163e3fc877d027a1eca155c22b18a6089c637422b845a08ac624410f851a0aaa081c10311d6043c5f2810b17fd15be266833f15650cee19d81aa89af12fc252846b09ad1596253867886ab132c1aa43b187b20ec21e7c3cf09b9155e0b0846113b91556074871a878b29bc1e2815b0b0227ea2a0c26f0e3d14c623084d889e713241eb84f28a3312ec22e451388c20c8219cc4a50671143611785fe8a130b5c70944e7897a128430f856088a70cfc22942b385aa139c15944238ca233543f1441f88461a5c20f44f785e2138e16884ab1669126e3288cd5154233b42fd449782da1dba058c2370afd0296018836500b63512023c22b0161005e0528047002d068e66d82bb0345124602b88e0891b1c5c6a48dfa88ef15bc2af82ca881b16dc20685c8820f325c611810717e9117625084d8801b2a8400681e886cf13141b3442f8c9e1c741ca432b8656031c1d640ef87ae359c0c684c9095e11f423a805501de12741e1871b02662b5a1cac1e90a4602a42b881da86cf0bf46678ccb151218141adc0cf0b020e1a1aac4af1c310d3604587010c39005e00b8cdc867b005c2e24323802e163a07bc01701ed03d600b80f481db005c0764319802e38f218bc0171a350b2e00b8518804f005c01342a180b60ae4034426b80e20df41a480371a45096e0838d408483105c12d4235894612f4578417b894e1c8a084c10901b1020e25e871d0e4e332c34c86050b36136a02ac05508b901a602d8b6c80ab020c12082a100aa0edc1a64055810609045a180550be22e741e5839d0aca0d6c2d18b8317390156041826b04820a845a185e50bba17c41ca83550df2322c02a8b9916dd015618c806906aa1bec37c8d2b0cda01545a78b611bce1c5c5568ad5023e010418b4055991601546dc8b6680ab01a4217823516d601545a3817b1bce2a92135c08304da09045a180690bba07ec13582cb14ea2a54540851f0a820c8c2f88d6b150e1be42178c8b06690b2e5a18241010609b4135833d06cd09ae16582c504d50d9e5a185dd0be201a45868b3d16462cac28f87111b1e2afa191c32315010cf61b9835f0be22ec2191c35b0645))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc1dc8c4318460fa408280d7181502960358c810a5600bc02d8035191e064c60583e918460ee464b811101490fa608283e8877b00d4647836f8b3a169c1de8ca880d7016c01a8c8f00d632841b78d8d0e2e32a41df8c2286df00bc3378d2b1bce10dc195cc0b07523292035c02f00b601ac1958c230492124431586291a5619b421b81e3194a13e41d48dd118150cae01a8c8f07720efc64b832b195101ae2f98c9d06de01ac64b43e9806a323c29583e9086e32941d280a5192d0fa602d86610cd219b43168d8d092232a41b283bd876e325a06bc03d049237f404f80d70cc101ae01a8c8f0772308c1cf8c0b00d6047e1db8ca880d7152c3794035806a01ac08f8bf506ba17cc64e411f842200d208dc3bd195101ae01a806b04222fd2035c02f0236325c0358c0b0216365a08dc02f0222365a035c39f190236e435485b4806b328408d8ca10aa20d2c1af835706a22fd464b8c81006a047c022809b1bce01ac3308c230cda10a208fcca11816046c1a8839f1901046e28f8d5a806b154408f811b1816308c11380350c690cae08880691a922e12192c18102fe30dc00b8c42863b0fa469942e99b3a0e6c203849c859f127422384e108fd0b0e1778b5d0b562d6215cc4610c990ade19283f0854f0bc425e892684bf0b5434d869d199e194426f817d0331094e2c0811c849712dc195423d85a2182201dc03b0a7108ee02d8b7083af09cc0eb41eb86ae07aa117c2d9045d084e17187e283cf016c15c41d785c20ada0c9c0351bed05e61ec80371b82064c0c88347010e009c1978c6a823b0f646e440fb87ce11c422940c18d360c6a049c70d09b1005600a8093038609b4060823d047e0b9407d811d0a061d6208ec26d023903ee136817904ea031408b81c301f61d5a0bcc117038605e2060c015012603040eb82770a061d320ebc27704da070c0e380b1022e05e607d880e818315c404980c10ae2024c0e381c304da08ec17287bf104a12ac2918727061618343c8411d8386031411f40c18152032c2ae87be802b030404980150046070c136811d032a1e440cb86e102f2195c3948ce30b7620940a7872b10aa12cc0ba8ad310c6144c42d417989561834412411d8182024c0e381c304da04743df40c1812605e40ca80c104da12ac0eb85710a461c9c18582b30c1a084a0ebc19502ea005401181c3047e02a40a782b303d2195c3948ce30b76181c6b94179838e070c1368117023b0b9453f40c1838e070c13680b1022e09b40e182d501820b540e182670cc61f6a07dc2d50cc5030672781970d3902c617280c0812709b42d8402185da091c13b8093004209a40e38b43168207241678c750386315c14582e502ea0acc08b82e7092d00865a08b430a2a143c0e381c901260b3c54681c518ca1454285801b0042092c1298c75184a03ec08e8c990b2e02c465340938126162c033c1c518ca075c6588067054e079a033cc4504be019c0bc425f8126006c011842705fe05ca033c2e9058a0b0c033880d0c3e00dc40c41d78126160428a850b0bc2075c65188b7084e167436c857e83cf20f40bc880f00cf091c0338cb103af024c2c082e90576178465188b70b3616543a8831d022d019e17f81c518ca006c0118067054e05cc622406785fe0b5c04981c518ca152c17482bb0fb6019c57b8ccf0d360c1c5ae826d05021fec12f875680cf13342e5842b038a31940ad806503ce19bc33986751a561b5c35d85d300ce13ec648833f160e070c62b850b002a211c6ce84a70c3e320c5ac81d682f30714632850f0036008c28b85bf05fe05e42eb8c4519620a9c42587db02c21e322dfc2bb103616fc5b2826d0c360a0412f874c8b7f174440740938126055c655409382ae024a12fc1c70386031411d40938a2a143c12f81c318ae0aec00a81c7003616fc111823b047a0ea406283a519063264049834b06ca026c5fb45bf8386315c63a85150a1615fc65382290b6302443fe458f806a22a462f421b8f7e209400a802304361e422c2c3d305fe16120c1c28d030516164088265897a0992294c2d1017d140e1408279102113ce1788ae2884f162c40843e587a61b4a1d9c1170f7d0b9e17184a316d20a6c49c42b385ce2092151c2e3060e1a7432881e901521a8c34c84a30a1215c425d82b3017e0a8c3ae43838b7e16f428143258ca21b8428942e784a205d408b82e7106d0c8621983c885cf208c17584a505aa299c18e8afb0d3a1a8c2b880a90d3212cc1d98327084620ac41982b388be0c82128c11704a20b9c1598cc50ca21a74272882285cf1cac252879d0b8a0bac423425182ea045c41b872b10ed08ae675827d1299084e140873883a315dc18e411782ea07440e187cf042609b413b81170f6a099c3d682ef018a08fc2b886ae84271f3c25181d10eea1edc12883090f921a7466a8a830ae20aa433d41d18e7e0a0418486a30d3207440ba87ce83a3128c1e9842683770b5c38a85fa82af05d4303411784da0242066c015004203343dd87570b0a1fea048c1c5002a006c01181c30042024408b80cd029e06ec2f285dd0bde0744109809b069608ac61a8c33185230dc600852902ae377a115c58f04f61ce43a9813d0e7d06ee0118015029e070c62b8c75187217b460641178122071400a8023038603f40a781bb18ae319463a8c390b1e0acc01c82270452) (ReplayFast.packedGroup 6 0x2fd40c98ac3194100d60448c23077e00e2016c0111902064c650851d1ad6159c0168c8e805f007c5fa803109220ee4611402d8326328429f811e8057016c030401f803e07ec631401f803e31541018c730056323c01686f1184500b60c98ca1003e3154101805318e500ae00f8c55040631cc0c9836f1941007e0c98ca1003e1bec0088da71901007e688801e8053318c65482311ba9007e00885b51901004600f8bf50022328401481ff18c500a60088ca1003e2fd4107820918e600d462a40118052315400f8bf500220e3464b802b191e00b437c8c8b03d6308c0358c6303ee00f2016c02918aa147c008834b005635ac6474029805200b4656841d02ba1894009402d80220d2c0158c8f0a86007c5fa8391193a00b462181b5083500b600f8bf5005a07c4631402d803e2fd40088029025e00b4656851b00da0d2c01581ed191d00b620e866a8057007c5fa8b3b167a02341be80111941007e0158ca1022200a4027802b19422cf400f8c8f00ea0424631401f803e318c01581fd1941007e014802b19420e3c64e835d005e14bc0278b3b167a010c621802d192e0e7c1c5839d18163674652840f0a4a074c116866100ba19b407e80ff0ad2308c12381af003d00b60178551021a035c611402b805a00ac631402d80220d2c0148545005a18ac3148d2b19160c9c020838906ee0e7c1ce8c9d191e302c652841b03a6310c0268c548083325c0208c55040200f2020cc97005a18a43368095048e18ac6958081006a00bc225806b18e6088c2d08ca507520494145402d80b600441a58081005200b462a802f00d2022c0208389193a05fc621812f009e0c9c1cf839b0dce0542020cc9700d6041a016c01106960804639823b181601246528201005900ae0fa8c730082323c2a1801106960144605802b02163502020c01106ee325c0fa803d8b4e31ca016c5a318e500460148ce1195a146c0088c55038637841fa8417040208140f78c9d18e62fd463183731bde167437c86fd0dfe32a43368d290c5a1c5c11d8c2318160efc00b832507f211b2008c029009e00f463181f518e6004420b8533008d00460fd8bf5005e07d4639802d00522cec59e8c9d0022310c02c817f1be213bc1954011838a013c0978d1f00f205dc01384cf081e013c0088150807b00b40148ce1195a146c59c8545006a31cc1058bf5005e016c01e8c9d1bde079437d86f90dfe34ac336862d089607540f1808b052a0a64179821502fe1a2a01ec03518e6082c5fa805b0a8a00b4014804f16762cf420b8533194a00f4120839f073604c40978c0b059e310c0e986a7191e12b4330402d80522cec59e802d18c600d4639820b17ea0dcc1af8371193a323c64b8417048204c41cd82ce805b2cec59e81fb17ea0dcc1af8371193a323c64b8a6100fa11041dc802c807b168464b40398b3632a2016c3b7023100a60168c7303263284052802d18e6018461b810518aa059401e8bf500b600e40258c0b00ae32b401486610cd218b45d58db1192e308c6dc804080af17ac02b4039820a31540c98ca102ca00f45fa805b186e00e402b802d16720604605809d195a14dc20a8d9d06f20e246478c97015e04340f38baa813b016c61b80290cc219a43168bab192e046c04e4181820a31540c98ca102ca00f45fa851f186e06046568d31005106060c98ca1186e00e402b8537082a36741cf8379192e323c035810d184505960828c55005a31cc0b2820b17e905960c98ca100b60d7c1b88c8f192e046e1ce8ca5023608b41cf8c0a8237064c6508c370072077422586610cda078c1db83b904610416016820118e5015e0168c7300ae064c650802d18e6029464e803d17ea0dcc61b851f020a36dc6314105805a07d463940a58a8a01860fa8c6280af080462a403d807a00b60168c2303263284029c5a7192e167408d402d805a31540c98ca100a6014460540538a3e0292028c3a9008f168c652402d8326328461b8047006600b46058bf503e2318c38b86750d76014c64781eb073e325a023c05117ea07c40288bf50326328463187170cde19d431986bb00a6323c0f58c97073a0e7c6528c0b0202027c02340538326328429d8b3b167a09ac2af805280a314ec0288193194230dc59d8b3d020a015c0c08c9d03de318c38b86750c5a02240b28c9706960d7c17483b5191d015e1068057191e0ddc0304057841a0d2c6fd86291916015c6d7420d9bf618a4645848d18c62cec59e8de1041a323c2d181eb194a0e7464b420d806e01f20c9c20d18e607f463180350223081c62a410d86b2096a084c035041a31ca06bc03518e601ac1068ca0813b36e4647406b80d6302c1d485a1194901ae0678035167201ac5fa8371021a166c150406b806a00f61058c72806b2cec59e8035191e01ac5fa803d190202341de8ca080c3169c64b40538b3a32a201ec03d00a6325a01ec03d184600d4647859f077e32a2029c03d184600d4020c3b9191d00f60358bf501ae302c0208061049200f401a8c8f00e2044464b85a71942064c11380530cc218e4084809d0b4a329465880150a5a178c23b8293004d089e11182290e2632920c9cc970b3e32a2088c0d71816018401a8c8f076e32a46c6866f1a5610dc1d28ca481af14ac052c2270202027c2c7406b806a323c017806b19020ef46508559014a0da41b28c9d192e)) (q (ReplayFast.packedGroup 6 0x3dc3d484a300221ea404485d10f1d022625d8315062210e40448621056a389a07bc0f7097604340b1883f0946045616b8114822f0b4408ac3150626024c15a8d84821b03dc2518311062a12ec21d86210dc61362083c0270d5503be26082f70ba2058c077828d0d1d03de00880cd90722c24427409d81c20112038c0710a0a348a008c0110f26027404d801110ba0334428845b061e0c5407b81070d9a1b24084c4a70801041e04d801110ba130404e80cd10a2116c18a83110876058c41f40f7813a00440a0882681130c541888088813b004442b84790379026e23a81bc808b036c013819e805b131c0164011808a026c2578e0b00220f742578403013a041c3d783dd095e100c084401187ba12bc20182f1013a132c1aa8d530216176c22b8011021a062425580f7015e1304439410d8f9a17443de410b88f21062083c107021504263f684c103120bc408a4107898a12ac06b410586ce10ba04dc045095e03f404d809d0eee11e43cf84a907c612bc20187a3031204143c7409d862a02740cf81350f12041c22b847902f61e7a083c09d096203f404d409d8962382c27884b107ba100c08388730246027415d82690fd1041e02484b107ba100c2538107013a04443ec41078fda192441a4045837a043418a8313008a1dec23a847903161e8c3cf84c3020e159432d410788ea1e8c367878e808b115c08680cd008a1f9404e847510d5011608b84570502132406683d1010a042408386c30152191c08980cf07ae349c03e804517e1043608b81bd019a01ec257818f0992015424e806708ae0a040668479021a0f4408c87770f060b541768697060d043608688668233115c1eb84af010a041c0548d27066634945f8407b895e063c264838101f20e1c03e859100f6113c02a849c822f1324066873b095e015408b8745031e019c24e874102321d3c1c080f9026601f42278ad682330b541788277060e1a6c34e8ccb0ca211a4555876b006e1d8a08bc2f106ce1a6c18d8754822b12ac05740d785ae0c4c18a818b0cf2035a088c30f062a15842e083fe821b1f1407b879882171f3404e8776811302246f44109861e0c440428374820f02141878311022a0dd435f8642813735f439d4045808a01c404d409d898602740ac8ae8820b0c5418984c11c020e4a07bc30f062a12a409f84ed155503d63a585710baa3052076c0ed0bf903be18a83110ba210fa004c099001103b62b8874a81af1a7472740cd88fa06f2058c33f0f9902be18a831309161a4c5a486270e6a0c242cc8604814b0cfc1e2409f86ce1a6a04ec3150622058421d4091899e3832045c4b5031a0cfc045408d896a063423983e71af2022e02a8cf481130c4c18a8678810f0b8c582408188ce15840bd8727090e1a6422e407d87ae0f0a03cc6a30d321a6c66582f1097a128c27a802e80eb1c143838ccb19aa19fa036c4c907ae0f02035c06b00da23f40a3894280db04f40a0899880d725fc495813f146501a62d78dc2802b00540bc4017802a005a033c01501dd018600a808680bb005419e405b802a0c8a02cc01501ed015e00a80f480a30054076404d802a0c62013c015062d008e00a82ca80430054013401b80ca364a00ac04d003600540118021038e070c05882670c35008e01081c7009a070c00a80b100a236fc01085150a1602443fe857f0d69005600a802300990056026801b00a218943fe8759036e204410a8015097a015c2bb858480af13444088cdb019e109c17d8cde802b0054111864a80a301340ba805080a70f8c6a9405190c6008e01086250121006e0ab850b0a2a008402686250afe006c01180910fba1ff42bb879102e620f40af8c46809b0ecc028804d05aa00840e18053060e1a740cb80210121014e010801504460242028c7bf0042145428581c300a200841118015043501463fe857f0aee0aac2ae404d809a008402882eb0ad60334140875680a30bdc41e404d8042013417e82fb0fba1a1c408404d8042045c11181c3002a065c025c69d061100860ab802107b20a24143850b0a2a15fc6538c990a1e165c5464049818612dc26880e90345011e1ec8dbc808712f4018404185f60f9201cc2fb09460f92018c3d316ed00860ab8039006201041f9816d07a600841418043084e32aa021c5150a1e164a010c1c318ae2d0c5a081c518ca09b40e481170042019c67e8233046e30341598ca703a60b9c33082eb0cda0c240f086a10a8a152c2d640418c4a00e6018815707be055c145850b0a2a15fc018826d00820b5c65385770071010635b87fc8073202425183d316f600e201ec3d3193100e60db87d480631d6413682f105ae0c0c34e8cd50072045c0ba80310ede0afc1608251006e0a8c3b440398c4a1d2422481750edd00c616b83030d3a00c432881c7038615c42bb87490486189405481e9022d00d66658262806305d43b7802f89461422016c3e708de1152015c3e708e613341a2845080530b5c511401f80be027c31d4011832632840088c81003e0dac5fa8363192e0d4464783b71952082c2ce8c72803f004464081931942147400f8567005a029401e8c96803f00e464780111902007c5fa80310326328437f862d005200d464b4029803e2fd437c866d0072323c0178c7300560ee41db81f5005100be37f862d0072323c008802f190100e60088c81003e) (q (ReplayFast.packedGroup 6 0x11ac1e58cd5133e03b44cd40bb836e25e203ac06900ea13aa041c4bf006101d62518069097a020c03a8069010612f4251893f07a6136c36f8ccf14ee290a041c4bd0946274416b82f1017d01d617782d7017d01a603a84bd11e2239403488b3017622940db80828177033403a88e505e202ea050c2f104ee3324244407580ea229405080cd8c4a2302050c069116623941788b5d01aa1a6a041c395119a1a741d7407580ea23c403488b3036e0e54466872f091101d6041807480f309dc03c83ae81071894050407591820b8403488b3094606dc46682fb0aee11242c5827300ea020c2d440a180d222cc05080cc810f0b8c04384f301af16646c840a1914a098c3978ccb19aa148c2b880a081ab332c24480cd836e2332063c3cb01ea224a060c05f01a600ce328803281430b8c251864f0dbe1c740f484db19c602a41e581530a7a23b2044c4a316b101a63b3806904460224466858b13f6389439786510e6a197c54480d501a600cc31288a48067001417184ab1542066c09680330c6101a60508089119a230410a88e505a60bf40c58adf0d361a440608ccf15ee2a242628ccb0c0a180c2a385b30b1a033c2c0800515be1a7466a8767070e23c42a683bb005e01a42bc86c681830bf40c58ccf19960a9434840a191ca022413b88cc8113028404488e48143235c47280a111e20bf4168809c81430bf41688079060d027604f8306811701e41844089848e09f446e88d7098a0bbc0c582d1051a16e4727833b0b061a6c0b48ccf0d222a2405080d90c7a087202bc4b3042500461ea80f4800b004425e8005094a0c541898e3b0dc2136c1e581891b0a1cbc02b87930a2611ac42e8851107e0bdc05b405d819e372202bc08b002101463028581078d004600887a9000a219427b8838808b134407483d9078d00ae19f83d51531002e267818d07aa15bc24e824b07de015a002c011000a00ac43c84a71072002c0a087a88057004400287a9000a004404e87f300a21f440448457005621f4231886f096a2b9419383d507d60eb4125804500ae0d04381402b802200143e88051096a0634569802b00ba17dc01b409d800a004443280c70022001402887d1096a0bbc04e877103420b04172880b070a033434d409d85de031c002801100a21f4425a809d034a20e416080c1019b004400287d1031a333c574803710f9031e00280110f5102ee2408b58813b004400280c30fa1014600880050fa2014441c87a902960634188884f01de21f401b8045068e2c8a028c011000a21941788011000a1f4441c814d029604d425a818d0112115c05d87f300a22084063887d07ce133c04e8771109e1cb434e8685030616ec3688a9d065a015419840c7802200143d4808908c61bbc4374051800a00443e887a9029a052c02882ff15d60134066887c809b133c02681b88177001400888390f52022422b831b047a1a6c43e83e7082502c62db8a82815f0f543a5401787ce15bc5728017182900160028777097a022423387cb08c21f341f3846b0f8a115c05787af099e1ef417b80b11af238342e5815b0c061cc4346810f0f7102be002808908c21f3423387cb08d635ec3e240458176031c010400b861e0c542e085611a761012002c089008a035c230879301ae118422c845f01c2189418780af163200141938798800b0c3c58c8311163e0bc400580050ec6219c402827b06f60df45b285ff165a0d3453640af85e212f425180ae81c3030c3cf879901b70f8460a40d790ba022e25e84a3011600443038b3e81230b5c17884bd094602fa045c2f1015d01160448457008a11ac04584671092024442b40b78c0a160454d409188ce11ac43384bd09460c54188831309ca1a6c34a833f163d022e25e84a3062a0c4c045818b05fa19e439780b6811712f425183150626022c15682b505ee1a5438e85fb0b76024454e87e481230244422408b897a022c34d8ccb016f0424301408b81160244416831b10a1024626783e7096a06340488ad3034210842e382c10819024626783e70296053405b86b1009a00841a18090816f133c1f384b5031a336c162849c81171f6418d87de808b022c39d862502461dfc15d87930f120bc405b877b099e01cc54f8cdb0f06011413784e90f3d02de25e84a301ad023e34d8410811712f431280310efd0226044810d0116023c25180e10f25027626780db036602dc0d1408f811e03dc41384a301c1023e04e808f10ad027625a84a30232044425e830f062a0c441898d8509b20abc37086e519aa1b042fd85bb011e1f7c2678a9d10a2210c3ad80c3013a068a047c4a3062a0c4c25e8d85055e13643708cd50bf61bac31382b504ba140427f84fd022e139404785c2822312f4251885d022e20d2045c10d0112004443e801101161fcc262886508220b5c34d85b9199e160454480cf002213ac08e87708213172c046408b802221941788111026a133c00882d7060a1a7434f86c90ab6042443c87a9030a056c239808b1c190426187831502110446008811b10f2129c08888388237004443284b500220bc456985bb10720b5c427830503760a3434e84850c261a1466a819d053e17e4112880a816f02dc0264119862a0c4c0c584bf1b09043600887d10946043208ac0eb023904363e080110fa2038625e811481b7038406d802081ef129c08840898022) (ReplayFast.packedGroup 6 0x2842848cab097215c428383d901d20f0c1548dcf1a46049206cc0bb036e01f44f580bb0092282c17681d1130902ee14480ba81830bbc0fc869b0d3a333c0d680c1035502ee143807d030a271203ec28900fa0a1c1368049017625bc2558813123d02ee066822b12f501f61368289050e05d416888bd060e1a6c667869d19aa158403e80fd16b215dc29a80cd090202ec40e89bd035606b42dc8219042e017c2c380d90c7e046a03ec0c3031a26bc4ff891f00fa08f45004175917a06940ba89e4834b0744066897a834712dc2a741a181761a720b6c4c102d9016e07584cd00b5026604c83e1024d05d63008175135d016e08e849d07da016a0cbc0e909a20f640cb419b81d20f6426883b1032f0f1c58583c283270cbc1d64189819e094a0c2ca0b13d60b4c0ba414985ae02ec0a4418385e21ba20c0c1bf03821a420bfc58b004905ee171849a82f3283c70f4175898a02820a3c8fb127a051c494412d825a248c1408886825b09dc5c4400d825a003205bc3db016d05ce2518a8282bb118425e82f70ba20574241825c82c712f432786510cae332c37087291c46289426d415d8726058c0ae416d82c6174453d41698b820af20b2c4bb0a6105762e8843c82b312f4230801909b1055e17e855682ab0f3426e414d85aa129425f82ef029a024a0a9c3d31c69053616a814d1c9d0546482846b136d025e04b8126802f11c400b414d894a097a087c281021d052e22c8518827f17d418e413780260072038c37d00e100ee293803a82670b8c211413185de0cea086c4a3021904861688092823f1cbc32d8e2300bb2a242c0805c82230b4c2a04075894601d2087c27904fe2782086c2d7012504262c584988203196c667865119aa1b7c33840ff81022412079c2e30e5e1fdc39a406b88ba343c1cb401b9686006a031c3d304c900f64ea84671219004e00983e7085611cc6df803d06960cfc6bc8c9f192201ac19b8d43066a018c6328549184a37cc655406b8d761bfc2f085d919461b74657403d80aa006e5a0803680271894269801300d6006c269860707aa00f200dc6250026134c00d806b81e2181c61c401b80aa189400984d3099a03cc30383d3193230e45a0806b0212311407f8c91003632c42ef8443194612741a8839b1905006e09b86bd0cee17cc651801b06be173c63240ff9682015422383b907463094606810101fe31d41058bf682132d0402a844d088a32441d0839b19060d441a98ca317ee317410781d881e7189400984d30946181c1e98c9f18722d14035846508d623fc14082e309e503c62b188a3112204f446a40ef81de0672005c4b7001503be0c684b701960482064c2f10e19008e2be857b0045027e178831a81030504040407d806e1bbc02a407785a2299a03ac2d709e5006630a8262801f00640078154804f07340e7802680db0b6c0cd40598ae2123a025c58b042a095c38e4027821e044200fc6e10925007600e806900ea01f400f8925036e24441b3869b05020c2200fc0f30e5a244434e839500ce240200ec06900fa01d4025801f019209ec1788adf0d3a194416f869b013e01d403e801d0096007c064806904f60bc456f869d19aa1a6c665857716b2323424084a70b76016423c80270b02181202cc36713b1009e1eb806d070e01dc07880271b3e1094197805881930b5c4f78a231359027e1b3895c809701a403a807d0096027c03a801d0996063c25783d700f603e41c08ab315ae04cc24e85f500b615f419483aa813f01f403a8069013e012e16b862500960bc41ca869d19dd012e025895c813f01d400e80f9070d012e511898c803f06dc00ec01f00fa01d402580c913c626ec04f801c819303bc034872d0d360324396869d04ea08542bb80bb0212270a025c01f00d201d402589e30d72019c4bc404b803e01f40348075023e019c17682d712da04c45ac401f80ea01f4034801f050218944bc83950095007e03e806900ea047c00f807500fa0f5c034813f0ae229cc086413f875e1a7466a82d7150604c624080a0803f01a403e8075003e047e34b872c803f01d403e806907ae09d417682d700ce1cb434e86a1014233543228481150615c40ed80a901ee266c3a5899f0c3e260a002c005003d046e0028382801b00140064119800a186208bc0050d89044600286d4821f001430b410d81e62572084c2d701a2244a077c2ef05da26ea03ec07d127d03862038d3281930d9c4d640bd810a2a4203ec0e1132a01d403e810513a101f603a806901c2265408484cb031e12bc1eb807b01f20e041c3807d06821ae44fb80ef0152032405e855d004215c409983ab074e0ca4081c5f500b503be1c3858107ae349c077837d04da040a084c069132a285c2c5827907ae0e5432080ef015215742b880f714a21d2c52a872b145d03de0428ac481df0f5c17184ab03b615c42918cd70e4e0f441858a51072e305452a40e180ea03841eb84c913a20d9c38e810b14aa15845174059892a0fac02c40e180ce01d206ac4ab0c1901d603a84eb00d102ee66a8a8301763232066c2d705da0c0434e8b590aee085429a80bb890a08ba03ac075012201a203ac06900ea189402189f680eb01a42518075127e0b5c1e9828109e501d603a8069036e128c05d80cd097a0f4c04340cd8082285a05dc99501760b5c25182750e5a0eec279869d08ce)))) (q (q (ReplayFast.packedGroup 6 0xc44d24041808200cc0018043034a241458489b2808710ac1e9826300c61cd42b8869909ba11840578170808300cc0018043026e01040d280ff137101061e9804104c60bec2c584a10e661cd44ec89ab0d061a640da84dd019e15bc01e40438066000c2518041034a07144dc403f85e214a2019c003115a12f400188ab09121cd434c872f0ca200cc034888307e2117444b8089116100ce25e80031156122439a86990e5e33540a588b109460b7413083cb079a03b445740038066000c01f8137003a045c05284a5008502961e984bf09b61b8432880a5008702240214117897e069417e84a30a52034e0d2892301022852052c1a507e2054c48a403f80060f4c01981a5097e128c16e8b7309b615d436f81d1014500ce1fd8003800600cc4438069034a00fc46580371af60634464889b079a135a01fc081034900ce2518157110d000e25f82f9000612242c5873513f6197c34c81ad019e00cc034856f11a60494444403382c22222001c001094612fc17c84890e6a197c0d680cf026e01a413081090796000c6e4803713d2077a001c457019e01a405288e88003128c0ab81c505ba0be425f818b0912162c0bf826102121cbc3988735199627ec01283cd086610c42168cd508f605ac0b381d90aea15cc2d086930bf6034c1cc85e70b7a00cc317863702321ab408b8003063e154c127861300020a5c14a803e81832ddc45c402f897e03f4176878504ee128c5ac802f018215c402388f6826b1cac48740cb894612ec168846102ca0674065810d0dc21bac09a82b10d0a3354313829d0bfa0c240e5857104da08fa0f2c885010222fa0f1c03113e9078648d8e3711f507760cd80b083af264c4ca8b5312ad066648b88890106241a0bdc90101ea2512036c65100d905ce31288ba816b02d4520416983ae25ca080c06505a212ec02285810b71036602480231252008c47b84bb008a160417880870116182c2d2872f19aa05ca011c049031e0f6407484d1008a0f0c2af81c5020223ec49e8023123603642bb85d4820301142c08169054e0e040ad810082d30b7425d8145854e05120b1c59f0115051605088f480130f84004413b854e23d2080c3f711f103ce16d870c81af0b5c25184bf0116066406b8b04816b129c0b440b3834a282a043c4a5010d000e05a8003016501661e584db0dc2194466a805902f5017e25d805e800b12fc079810105c6128406e848902c62a2457b813b028a00140f441db87a638ca030c4bf00c213620ecc2fd1c6210cc3084093897a024a0dcc1b90ac10666251819881270bc4049402187b200820ebc1a5165228520e7c5611315064e397865b0dc2073c26c418185fa06040c941d585a202820e9c44913ed07466678ccb039f0c8457b40c184ee03020e6c44913cd07262cf82a680bf117c02f41c7897a054a0e2c3fd0295070e1c98cc700ed0706235845f127d037e36f86e11996335422480de837f06dc03241ab85a609f46b841998356022a03ec4bd05e201f20c9caf7000a2a220b8c91108be2432051c18b09b21b7c66786e105fa193412e8a8915ee11ec2b685470b9a10d408b8d850146179a06ec4a305c6066205cc16f11f9029e11080dd0172029a0b7c0eb0add039601b801c80c32c0c370404d81ce0bfc567817102de01340308ae081bf0e4c48c4097850e025a010c4b301ca037c0308193004106ee22489aa8373335408f419982c606620dac2711ad1003617184bf1c62277426c8d0f001906ce4cf8467120104061718100807b00f4232846b121d06be250810882ff15dc170817e8357167c2d2802480bf128c22483cd1c0d003602f800d033106a625284a112ed069649080651362069450484a302ad0696490806513620bf425181a5031211ac2338a051af6281a0d2c065136212fc00988c50062277a0cdc571008d062626a81891c6106162b882a8827f0f344db4089831a00da021c04312c1019604480651405022603282630e5e335417d84bd027e24a4251844913ce18944be806b011228b209fc06511a224a409f813708c2098c1e98b4c827f234409f89e681530b2422e405983d2148c054805882eb1ae448e413f8aee018a07dc45911fd006623084bd00322bca055c3931265022625983d9027e066c2c080a905c62af201bc03700aa005e1ea801701f5019605582f100ca25c4312808913bd019603282d501761604022413f81d21c2a055c0ab00ca0bb409f804901d213441ec83c711ee260c2c084a3057104fe17684cf009203a41ec856f078e23dc4bf8581094611ac32640ab80ca0b54055412588d6055208dc3e101e902fe06280e907b20a2409440ab89a203a417683d9078e160413b80aa817712f42dc40ab860e1a6c665860a80fb129416a80be80cb024403c88c4809711ac1e74027851201f4518802713f20b741368049036e265c50c8a45009633aa013c289004d008e154813f0045009e143807d1462274c13689f9143215dc430811b024a033c07280df004e265c023810714ae14442e08607195d009e17c82150aee062c16e84ab19d6157405580bb0e3a1c9432d86810d2219f40d48d6904aa0964148828f03ae01942c48026824b0f641058124823702a4061855d132d0366259853d1aba0eb205dc2dd19aa143203ec07d0176036430382851416162c312898509560bb406282d704da) (q (ReplayFast.packedGroup 6 0xc431289a68067128c007800502ae04dc04189e68057128c0078005097a22b446a82fd02ae119c3268137003a38c42c086b30181004e002800f0c4a22b446a88b90942119c0d5400f8002003c00980258186029c09180e3020d004e007818d006e00d2007c02505a2000400984bd0b72160408a8013000200ac17f80e70362067c097800f02ed00ae00284bd004a027c351869908ba1a7466a803313b2032c0dd4013806600941688005096e063400084bd013e16e434e86a30b02335434c845d006a004c0dd84cf070203e401583c71c5a01546974035800a12f401282f100720072019c0d7004b001404084bd031a009407e803308c204dc00e803703c500ce16e84a3097a063400084d9046a1b842b88cd500661b6c01a803703a500d6002800105ba08d42b880330db62c240578a3f00be27b2019c4bd0946136437086c9004a03f40028081006227d409b8b09016900960028081031a00cc230846b006a030c01280db006e2942012c005010200cc23080350002134c012807e806b063407288e280670b7411a8571008e0b7411a857702e5001600280fd000218940198625097a001407e83d3094600c426d89190dc2037c17b8cd5003a08e42b085cb011a2472019c1b70331002e0db8000800b0004002800b006612dc061818d036e0f64075833312220474081805a8067035c0058005127e00544948001127a139c012c16f1689002e00280d90016241c48581c31211002e06b80051252128c16e81190065001644682f10946001409b8b591109001644688890386222a001c5bb083d00060058025000a0004032818f006a00dc00182b708c200ec1a789728007285c4bc82f1000500ee03282b7113604044b94035801600d400580050352009425e800100ca00ec022858105ba16e4069403b918e226c17885c48017009400084d1000a01940c784d3009200fc0058037003a2c2423086070096043c1458b8f197203842058409196e30ec660803b05361aa4659866d03de081c1028cb5197602545fd404b800201240c78037003a001403280cb1419002e01f8001004a0124269806b003a04dc087828b0096002c3038b8e809712f4002807508ba012c50d4075800a000403286e30dd6156c313809f142a284c0a0818680d7000401284bd000a019423084a301a60bc4090403f8002009402484bd000a01940c788c705e2027c351869908ba232c01b8069007311840864025800a000403280251246128c0174035800a06a425e800100ca0f4c26d86e10ca205a4017c4bd007d009601284bd000a0004017889b118e022c0e48086805f011449185810275009600280010092221c1e98923025a01d2002c0390009006637086eb0ca2189c1f8809f0102264a006c08111450016002800100ca0094006800109a2001417d84bd00ca069c00c80e9008a0f640cb83c30b02157c30585930e6a1cdc2fb86990c4e117404f899303ae02bc2308155132100660ea889e801b001425e800100ca063c0248019003a00dc00684a1019d006600c8004801b075447140058072001417d84bd000201940c782dd001a008c02285810c161cbc66a8561028a24fc01b893c801b0004032800509460bec25e818f1102223439580f30672224426d8037018d001601c800100ca0b7425e804901422232001c4a50b8900060018001000a069448284bd001a254425283f10ca21b8422e84d91372046c0a8400d8002001425e8003120a069406189b5013e1a8c34c845d1372241400a86ef137604fc16340058002000c002800d094600bc0ac8034805f0004001802f001a001400a84a3004a05644ae402f800200bc03c89be806b00544e1402f8006003400282fb05ba011c058857108c208d2006c005097a0004001800d005e27040358952805f02044ad802581aa00d4327400d801a27044df846705ae00860cd8234801b128c17d808103ba273a002c00100f2242a000c0030002008425182fd034a0f640128005002a0032012c3d909460bf40108557034a020416e8a21023e194466a860d0bfa066c4bb402181ae248a002c01505fa06942ab89790186285c37782d1143a11ac04940018006008400084a30b16001406e400d8946055c17184bf07e204f432b8b5f00c21ca40af846b01da291a002c10902fa27ea000c3d9000a00541fa82e309460be40c580250066000466a847b001a03b422f892a804b06542518261079a05ea002c0fd004a24b43c28004804b1cac06b893c8043000c01784a302ae12fc012802101fe260c1308017079a25fa07fc18d0186011c01b86ef0ae2045c5174021804a128c01080cf13010086251815700420b5c0678a2c804b128c0ab82f905ba03fc05880150b1605fc012818512d902c616e84a3031a030c02380370dde15c411a80b108d6294207fc08105ba0f6425181570042267c2c5811f13f633540af81ce814b0054480402f894612fc01780a5000203fc4808261002e0f3447e40ff831a00dc07f893e823333543118046805f00bc49440a587b20b74000802111fe06e4480402187b2128c02385710bfa3354126811f0149000607e8000802b00dc0c882cd0042005208bca35079a07ca07fc1d5125d033e2338108814b134c52a807f035d018e06180da808704d4483404192160adc4df4033897e064a001c0330006010409b84bd0072) (ReplayFast.packedGroup 6 0x271c033898880bb271c262893505e20b5c30483050b72291c34d8ccf00b9006600c8013011a13dc02540a385ae0b840174095812a00f416a8020812b0b4416d802481232c2403e407981d60f74094404580060112024c72b0076091404140458036004c025818f012a00dc122807680570bb410a81a10221006e00081b7017e00343038049032e32f42bb801b005500b61788178801b003401782770121006e026802f09ee025a006c27304fa0042005c10b149d0026004800b036e0032007c57705c20bac13e8e12801701fc179804f04ee006c00582150aee0524007401b80361894011401b80fe013c13b82e305e6181c01c86ed030601e400d806c8013132c1ee80e90aaa12bc004804507860c342af8b32805700ac01687310c42028c23a847911e625b44b5816d12c9028e0de802a805b00b44a7802b036e2584234809b12d900b6479896712c6131416882ef005608f418d813112da1a6c0ad8ccb0792172c016865312d5015e0db805e804f06dc02b40018002009a04fc0010d11025e000891e812b000446f40938002233a048c00113c9023600088e68117000452f408780022842041c001131d02060008a2880ff0004524407d8002291203cc00114b501de00088ee80eb00044ed40738002252a037c001149501b60008a5c80d7000452c40658002275a031c00112bd018600089ca80bf00044e240598002274a02bc0011169014e0008940809f0004529404d800227aa025c00111b1010e00089308083000451d403f800228f201ec001146100ee0008902807300044a340358002230a019c00113e100c600089ae805f00044fc402b800225ba012c001132d008e000899c804300044c2401f8002268200cc001114d004e00088948023000450c400f800228da006c001143d002e00089fc801312bc0294005800a000440a40058002239c461826f119d000e2758001800a12f417180010152002c0048003008a160405d8a2d002a28bc0ae8a26800312f400580050012000c00080d9125224bc04383cd02de24aa005c005000612f4171800d001626fc043816301750036001892901ae241a005c005094a00240018001029a0bf40ab8a2f002a05bc5a28188800b0014001897d000a000c251800900020bc406b808b16b2254c136896307b203ac02284d105fe031410f85910786025c04c812700de01341a440098946000c00084bd001a0b8c00481c7001604dc00984d9046a1b8466a8ce30a42028c0db807d008100360018005113a02444be400b80fa279a004c003111223440a681bf1159000e004800d0006002c230846b001e046c00a84f714a1003e004800b07e219443708003094a0034000800f097a136c1e5816f023e01cc01e400f89a613dc03f400b80120034001800b0236005425e800f079a021c0e0400f928a00640b880d71275002e004872b001a0004005894907b203ac6e48581054e24f2005c00d0012000c00280190086037406b81468013000c006800b08d6119c2308005001e002400a899a801f0014000800f0041002e001800d000a002c00488fd08be0292005c005000223fc0058020801b000c00680110026007409b84a5097a008c2598133003d008e39584a5097a05d40ed83f08027117c23084bd08ae004c011807d1275008e25984a50045004e21584d300fa01fa008c00d00061cac25e8013026e007439584a500220fc432886570dc21ca426d8523079615c40ef80370aee0792008c891110a0044307888e8027129422b842b08c2224c0128890801b12f4001800d005604dc00e8005005e119c009801708d600c44b44013800a004a017c005006223ca015c4610946001401788fa801b000c002888108c211ac006801d002e2282012c4b300470c9c02c80f4804306cc23080fa8033118406c400f82de2662005c4650171000e005800f000612f425284d90dc2194459483f119aa0094011836d127a015c49f40038946002c0078021097a0bdc015803500020bfc0ae803301ce2b3c00282dd09b21b8400c8cd509660f9c23980030bf500d6002810d12ad00ce002810d132900ae002810d11f5008625e8005130e0bc4086400f8016128c07e80210056001417a8157001e2632015c0fd004212fc00284a309b20b7406488fa804312fc0c58001048e129416d806109b2050c09c86df0dc20084036402586c2242a010cccf0301003e17e81888017002c25e84a509b21b8432883f10dd6189c36f8ccb000a00841b681e1015604da005c4bd001e001425182dd09b21b8466a85fb0b76002c00e83e7096611cc56986d1009e053c0c880368017128c25e84d90dbe332c002839311f2055c00589548043223403b888a801f128c25e84d90dbe1b8466586510042003c1f88b29072624da010c005094612f426c86e119aa1b7c66581cf072604dc27388a3002700c44b5400f826e001425284d90dc219441f88b4b165203c471b891c800b0014009802500010016009800f000a0004010846108ce11ac51c816f1465008600786251aea128c0498013001e0014010802b001e128c25e84d90dc2335431281cc8043004c0078005145a119c0d18d75004100ae23580631455004e005802b012200e4009402b801e00ac01c84bd006a128c002818d006500e6251800f000a0634456803382ae0392015c02b0066003c01584bd006b))) (q (ReplayFast.packedGroup 5 0x4c007801f19d5002e001800501d6014c1ec8001096e030c04c833300aa016c00540098146004c004802104fa025c51180308013028c00980610066131400480a1010d0026001800507b2006c009800104fa0b0c5ac8b8f171a002404f849f01860052010c003000a000463a401b8036004e0018012803f1ca4313871d199e299c53b805880370bf41788058802b0ccc02d400180020fcc2f881bd0001003e007801b0076018c01280290105003e00180048013002400d8015013d0026004803b00e61cac02140098012007c0408021001e0e5c002864f0036333c53b805e803f0124004c01f00de010406a864f199e2c2453b808b008a0022009c01b000900264e78009004600aa004c02711620a044878075005a004c00482f10612142434d86a10902332c322860506b6044a016c075004e22c414082f105ae0c24284869b0902332c05b89d903062722015c57712b618944d54027939e009c4d5827d05e2270416c80750aee00ac4dc83030a121a6c24084c907ba03ac6658050805715dc13e802a804f01d4707895b139e008e17889c109c6243a004c3d1001100761b1800880330d5c004401786e20022009c0850011003e01e800f05da0bbc02b80b2801f00f41408195012a0c1c34d869d0d42333c328864515560104007805f15d200fc00b803700122c5405e80f701a202b405982830099003e01e8195012a0a0407e803d05e20c1c02281b70d36007455c80b2801700f4048806a800b00143128018800b0234025801305a2001400580690c12009a005c08d0096002c32980768017022400c4005806a0014046804b019a024a004c009009e002c011800f020a0e5452889cd0e5e130403d84891425003e004804f08ea00240de804e801700240278067139a0f5c264805501de27cc1b382e10aee1c742fe84a700150026007802300121a741ca802c801300e416a800905e200b418382811a0e01ec457403980721a6c565403986ce00b2007c009005a003c01c8067115d00e60168367011d003e02e828106121a6c665802d00120e4c00e803906ce00b4263818d00aa0f5c01b80ef13aa26a4253800e8073019c016400980ca00e4004802d00da26a414480c5072a1a741d78079136d01b60168105007101961158039807200b401184b10be235f201cc02d1aee008a016c039008a0b5c03684c1005a174402e403980720b5c0328a2300b9008e4c8807f0136008a03fc99b0982027416b8023014201fc4ba807b12b1027602e82d70012256451188fc80ff0bbc16b88a10502027202eca3f014e017405283dd00fd029e00480a5947e236c03f828106121a6c34e8367072a) (q (ReplayFast.packedGroup 2 0xc004800100163264651801d002e320c0388bf68017001c2f885f30006326465180191921000623c8000801311d4000400787ae0002002c1bd0001000e23e80018c0e000c002800107b2001c062812b04221bd2003c009005e014c03e80a3000600140008577000e003c023800b13d200440068af4801f) (ReplayFast.packedGroup 0 0x1400385f10be6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20876 : (runProg 6 (evenMask 217) (s20876,get4 s20876 0) p20876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s20876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4332,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z5494,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2158,(R (R Z6902 u16 16) u80 80),Z2158,Z2158⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z141,(R Z4733 u76 76),Z141,Z141⟩,⟨(R u56 Z1221 56),Z5996,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u45 Z2297 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3538⟩,⟨⟨Z356,(R Z4915 u76 76),Z356,Z356⟩,⟨(R (R Z1627 u16 16) u28 28),Z6260,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u49 Z2502 49),Z3800⟩,⟨⟨Z580,(R Z5120 u90 90),Z580,Z580⟩,⟨Z1850,Z6468,Z1850,Z1850⟩,Z2787,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z5566,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2184,(R (R Z7078 u16 16) u80 80),Z2184,Z2184⟩,Z3333⟩,⟨⟨(R u1 Z206 1),Z4758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1330 u28 28),Z6046,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2330 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3617⟩,⟨⟨Z398,(R (R Z4966 u76 76) u90 90),Z398,Z398⟩,⟨(R Z1735 u38 38),(R (R Z6314 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2527 49),Z3875⟩,⟨⟨(R Z720 u80 80),Z5173,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 Z1964 102),Z6556,(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u56 Z2852 56),(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4472 u91 91) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,(R (R Z5656 u91 91) u96 96),Z1145,Z1145⟩,⟨Z2217,(R (R Z7298 u16 16) u80 80),Z2217,Z2217⟩,Z3393⟩,⟨⟨Z287,Z4807,Z287,Z287⟩,⟨(R u93 Z1488 93),Z6104,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7686 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3656⟩,⟨⟨Z475,(R (R Z5007 u76 76) u96 96),Z475,Z475⟩,⟨(R u103 Z1798 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2577 49),Z3979⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5240 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6604,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,(R u62 Z2965 62),(R Z4147 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4533 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1184,Z5954,Z1184,Z1184⟩,⟨Z2249,(R (R Z7417 u16 16) u80 80),Z2249,Z2249⟩,Z3488⟩,⟨⟨Z331,(R Z4849 u96 96),Z331,Z331⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6150,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2466,Z3759⟩,⟨⟨Z519,Z5088,Z519,Z519⟩,⟨Z1829,Z6416,Z1829,Z1829⟩,(R u113 Z2614 113),Z4022⟩,⟨⟨(R Z958 u20 20),(R Z5420 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u102 Z2069 102),Z6723,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u124 (R u92 Z3087 92) 124),(R Z4212 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4350,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1031 84),(R Z5515 u90 90),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2165,(R (R Z6940 u16 16) u80 80),Z2165,Z2165⟩,Z3317⟩,⟨⟨(R Z164 u20 20),(R (R Z4738 u76 76) u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1239 84),Z6006,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2305 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3572⟩,⟨⟨Z363,(R (R Z4925 u76 76) u91 91),Z363,Z363⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6278,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u113 Z2509 113),Z3829⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5128 u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1855,Z6480,Z1855,Z1855⟩,(R u56 Z2794 56),(R (R Z4071 u76 76) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4428 u90 90) u96 96),Z35,Z35⟩,⟨Z1108,(R (R Z5593 u90 90) u91 91),Z1108,Z1108⟩,⟨Z2188,(R (R Z7188 u16 16) u80 80),Z2188,Z2188⟩,Z3351⟩,⟨⟨Z247,Z4769,Z247,Z247⟩,⟨(R Z1382 u28 28),Z6062,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2336 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3632⟩,⟨⟨(R Z403 u80 80),(R (R (R Z4980 u76 76) u90 90) u96 96),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u102 Z1750 102),(R (R Z6322 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u49 Z2531 49),Z3879⟩,⟨⟨(R Z745 u16 16),Z5212,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u102 Z1969 102),(R Z6568 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R u56 Z2862 56) u64 64),(R Z4103 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4487 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,(R Z5667 u91 91),Z1154,Z1154⟩,⟨Z2222,(R (R Z7399 u16 16) u80 80),Z2222,Z2222⟩,Z3417⟩,⟨⟨(R u102 Z292 102),Z4816,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1496 93),Z6114,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3708⟩,⟨⟨Z483,(R Z5036 u76 76),Z483,Z483⟩,⟨Z1815,Z6354,Z1815,Z1815⟩,(R u49 Z2587 49),Z3990⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5251 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6616,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R Z2997 u90 90) u126 126),Z4162⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4564,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1196,Z5964,Z1196,Z1196⟩,⟨Z2257,(R (R Z7425 u16 16) u80 80),Z2257,Z2257⟩,Z3495⟩,⟨⟨(R u103 Z335 103),Z4861,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,Z2473,Z3763⟩,⟨⟨Z529,Z5092,Z529,Z529⟩,⟨Z1833,Z6426,Z1833,Z1833⟩,(R u124 (R u84 Z2669 84) 124),Z4026⟩,⟨⟨(R u84 Z968 84),(R Z5436 u90 90),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z2115 109),Z6754,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R u92 Z3093 92) 124),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4378 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R Z5527 u91 91),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2174,Z6974,Z2174,Z2174⟩,Z3321⟩,⟨⟨(R u84 Z173 84),(R Z4744 u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u29 Z1261 29),Z6018,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3589⟩,⟨⟨Z372,(R Z4931 u76 76),Z372,Z372⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6300 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2515 113),Z3850⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5138 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1859,Z6534,Z1859,Z1859⟩,(R u103 Z2832 103),(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4442 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,(R (R Z5603 u90 90) u96 96),Z1119,Z1119⟩,⟨Z2198,(R (R Z7195 u16 16) u80 80),Z2198,Z2198⟩,Z3372⟩,⟨⟨(R Z270 u38 38),Z4777,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1473 29),Z6072,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3641⟩,⟨⟨(R u65 Z441 65),(R (R Z4986 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1762,(R (R Z6328 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2553 113),Z3883⟩,⟨⟨(R Z771 u80 80),(R Z5222 u90 90),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6576,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R u49 Z2902 49),Z4124⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4515 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,(R Z5711 u96 96),Z1161,Z1161⟩,⟨Z2236,(R (R Z7405 u16 16) u80 80),Z2236,Z2236⟩,Z3452⟩,⟨⟨Z308,(R (R Z4827 u90 90) u96 96),Z308,Z308⟩,⟨(R u29 Z1501 29),Z6132,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3722⟩,⟨⟨(R Z507 u76 76),Z5059,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1821,Z6378,Z1821,Z1821⟩,(R u49 Z2591 49),Z3996⟩,⟨⟨(R Z904 u20 20),(R Z5262 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u56 Z2049 56),Z6640,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u63 Z3018 63),Z4171⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1204,(R (R Z5972 u16 16) u80 80),Z1204,Z1204⟩,⟨Z2270,(R (R Z7431 u16 16) u80 80),Z2270,Z2270⟩,Z3501⟩,⟨⟨(R u103 Z342 103),Z4889,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6198,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R Z2484 u80 80),Z3771⟩,⟨⟨Z556,(R Z5102 u90 90),Z556,Z556⟩,⟨Z1837,(R Z6446 u64 64),Z1837,Z1837⟩,Z2734,Z4031⟩,⟨⟨(R u84 Z1018 84),(R Z5449 u91 91),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z2128 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 (R u92 Z3097 92) 124),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4394,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),(R Z5537 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2179,(R (R Z7072 u16 16) u80 80),Z2179,Z2179⟩,Z3327⟩,⟨⟨(R u84 Z186 84),Z4753,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1325,Z6030,Z1325,Z1325⟩,⟨(R u109 Z2321 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3613⟩,⟨⟨Z385,(R (R Z4954 u76 76) u91 91),Z385,Z385⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6309 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2521 113),Z3866⟩,⟨⟨(R Z694 u16 16),Z5150,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6542,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u56 Z2844 56),(R Z4083 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4451 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R Z5632 u90 90),Z1140,Z1140⟩,⟨Z2210,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2210,Z2210⟩,Z3382⟩,⟨⟨(R u102 Z277 102),(R Z4800 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6086,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,(R Z7672 u64 64),Z2382,Z2382⟩,Z3647⟩,⟨⟨Z465,(R (R Z4997 u76 76) u91 91),Z465,Z465⟩,⟨(R Z1788 u39 39),(R (R Z6341 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2557 113),(R Z3974 u76 76)⟩,⟨⟨Z776,Z5228,Z776,Z776⟩,⟨(R u103 Z2010 103),Z6590,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2942,(R Z4139 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4528 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,(R Z5738 u96 96),Z1172,Z1172⟩,⟨Z2243,(R (R Z7411 u16 16) u80 80),Z2243,Z2243⟩,Z3460⟩,⟨⟨(R Z323 u39 39),(R Z4833 u90 90),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1505 29),Z6140,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2458 u16 16) u64 64),Z3739⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5063,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1825,(R Z6398 u64 64),Z1825,Z1825⟩,(R u113 Z2604 113),(R Z4006 u96 96)⟩,⟨⟨(R u84 Z921 84),Z5292,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6690,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u124 (R u92 Z3082 92) 124),(R Z4203 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4655,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1211 56),Z5984,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u124 Z2280 124),(R (R Z7445 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3524⟩,⟨⟨(R u103 Z346 103),(R (R Z4909 u76 76) u91 91),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1567 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2490 49),Z3793⟩,⟨⟨(R Z564 u91 91),Z5109,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1846,Z6460,Z1846,Z1846⟩,(R u62 Z2752 62),(R Z4054 u76 76)⟩,⟨⟨(R u84 Z1022 84),(R Z5459 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2151,Z6821,Z2151,Z2151⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4318 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4342,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1027 84),(R (R Z5510 u90 90) u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2159,(R (R Z6932 u16 16) u80 80),Z2159,Z2159⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z148,(R Z4734 u76 76),Z148,Z148⟩,⟨(R u84 Z1228 84),Z5998,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2298 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3540⟩,⟨⟨Z357,(R Z4916 u76 76),Z357,Z357⟩,⟨(R (R Z1628 u28 28) u64 64),Z6262,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u49 Z2505 49),Z3823⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5121 u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1852,Z6470,Z1852,Z1852⟩,(R u63 (R u56 Z2789 56) 63),(R Z4067 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4422 u90 90) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5567,Z1095,Z1095⟩,⟨Z2185,(R (R Z7080 u16 16) u80 80),Z2185,Z2185⟩,Z3335⟩,⟨⟨(R u1 Z207 1),Z4761,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1375,Z6050,Z1375,Z1375⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3618⟩,⟨⟨(R Z400 u80 80),(R (R Z4968 u76 76) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1736,(R (R Z6316 u16 16) u80 80),Z1736,Z1736⟩,(R u49 Z2528 49),Z3876⟩,⟨⟨(R Z721 u80 80),Z5178,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u102 Z1965 102),Z6558,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u56 Z2853 56),(R Z4099 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4474 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,(R (R Z5657 u91 91) u96 96),Z1146,Z1146⟩,⟨Z2218,(R (R Z7305 u16 16) u80 80),Z2218,Z2218⟩,Z3394⟩,⟨⟨(R u102 Z288 102),Z4808,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1491 93),Z6106,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z7687 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3660⟩,⟨⟨Z476,(R Z5014 u76 76),Z476,Z476⟩,⟨Z1800,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1800,Z1800⟩,(R u49 Z2578 49),Z3980⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5241 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6606,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,(R Z2970 u60 60),(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4534 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5958,Z1193,Z1193⟩,⟨Z2251,(R (R Z7421 u16 16) u80 80),Z2251,Z2251⟩,Z3489⟩,⟨⟨Z332,(R Z4852 u96 96),Z332,Z332⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6154,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2467,Z3760⟩,⟨⟨Z522,(R Z5089 u90 90),Z522,Z522⟩,⟨Z1830,Z6418,Z1830,Z1830⟩,(R u113 Z2617 113),Z4023⟩,⟨⟨(R Z959 u20 20),Z5425,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u102 Z2071 102),Z6736,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z3089 124),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4351,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z5516 u90 90),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z2166,(R (R Z6944 u16 16) u80 80),Z2166,Z2166⟩,Z3318⟩,⟨⟨(R Z165 u20 20),(R (R Z4739 u76 76) u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1251 u96 96) u120 120),Z6012,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7456 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3574⟩,⟨⟨Z365,(R (R Z4926 u76 76) u96 96),Z365,Z365⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z6294 u16 16) u80 80),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u113 Z2510 113),Z3830⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5131 u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1856,Z6484,Z1856,Z1856⟩,(R u63 (R u56 Z2796 56) 63),(R (R Z4072 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4430 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R (R Z5598 u90 90) u96 96),Z1111,Z1111⟩,⟨Z2189,(R (R Z7190 u16 16) u80 80),Z2189,Z2189⟩,Z3352⟩,⟨⟨Z255,Z4770,Z255,Z255⟩,⟨(R Z1383 u28 28),Z6066,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3633⟩,⟨⟨(R Z405 u80 80),(R (R Z4981 u76 76) u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u102 Z1751 102),(R (R Z6324 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u49 Z2532 49),Z3880⟩,⟨⟨(R Z747 u16 16),Z5215,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6570,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R (R u56 Z2864 56) u64 64),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4490 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R Z5688 u91 91),Z1155,Z1155⟩,⟨Z2223,(R (R Z7401 u16 16) u80 80),Z2223,Z2223⟩,Z3433⟩,⟨⟨(R u102 Z293 102),Z4819,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1497 93),Z6118,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2412 109),Z3710⟩,⟨⟨Z492,(R Z5037 u76 76),Z492,Z492⟩,⟨Z1818,Z6362,Z1818,Z1818⟩,(R u49 Z2588 49),Z3991⟩,⟨⟨Z883,(R Z5253 u91 91),Z883,Z883⟩,⟨Z2030,Z6630,Z2030,Z2030⟩,Z2999,Z4163⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4567,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,Z5968,Z1198,Z1198⟩,⟨Z2260,(R (R Z7426 u16 16) u80 80),Z2260,Z2260⟩,Z3496⟩,⟨⟨(R u103 Z336 103),Z4862,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1554 29),Z6182,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2475,Z3764⟩,⟨⟨Z530,Z5095,Z530,Z530⟩,⟨Z1834,Z6434,Z1834,Z1834⟩,(R u124 (R u84 Z2674 84) 124),Z4027⟩,⟨⟨(R Z988 u91 91),(R Z5438 u90 90),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z2116 109),Z6755,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R u92 Z3094 92) 124),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4381,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1038 84),(R Z5532 u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2175,(R (R Z7053 u16 16) u80 80),Z2175,Z2175⟩,Z3323⟩,⟨⟨Z174,(R Z4745 u76 76),Z174,Z174⟩,⟨(R u93 Z1299 93),Z6020,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2317 109),(R (R Z7461 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3591⟩,⟨⟨(R Z378 u16 16),(R Z4932 u76 76),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6301 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2516 113),Z3854⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5141 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1862,Z6536,Z1862,Z1862⟩,(R (R Z2835 u120 120) u127 127),(R (R Z4079 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4446 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R Z5610 u90 90),Z1124,Z1124⟩,⟨Z2199,(R (R Z7196 u16 16) u80 80),Z2199,Z2199⟩,Z3373⟩,⟨⟨(R Z271 u38 38),Z4778,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u29 Z1474 29),Z6074,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7511 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3642⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4991 u76 76) u91 91) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R (R Z6330 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2554 113),Z3884⟩,⟨⟨(R Z772 u80 80),(R Z5223 u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6578,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u49 Z2908 49),Z4130⟩⟩,⟨⟨⟨Z87,(R Z4516 u96 96),Z87,Z87⟩,⟨Z1167,(R Z5712 u96 96),Z1167,Z1167⟩,⟨Z2237,(R (R Z7406 u16 16) u80 80),Z2237,Z2237⟩,Z3454⟩,⟨⟨Z314,(R Z4828 u90 90),Z314,Z314⟩,⟨(R u29 Z1502 29),Z6134,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2435,Z3729⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5060 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1822,Z6382,Z1822,Z1822⟩,Z2600,(R Z3998 u90 90)⟩,⟨⟨(R Z906 u20 20),(R Z5263 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u56 Z2050 56),(R Z6650 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R Z3023 u60 60),Z4172⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1205 56),Z5974,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u124 Z2271 124),(R (R Z7432 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3503⟩,⟨⟨Z343,(R Z4906 u76 76),Z343,Z343⟩,⟨(R u29 Z1564 29),Z6202,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2485 u80 80),Z3773⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5104 u96 96),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1838,Z6454,Z1838,Z1838⟩,(R u62 (R u56 Z2736 56) 62),Z4032⟩,⟨⟨(R u84 Z1019 84),(R Z5454 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2133,(R (R Z6787 u16 16) u80 80),Z2133,Z2133⟩,(R u124 (R u92 Z3098 92) 124),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4398,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),Z5544,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2180,(R (R Z7073 u16 16) u80 80),Z2180,Z2180⟩,Z3328⟩,⟨⟨(R Z189 u76 76),Z4754,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1327,Z6034,Z1327,Z1327⟩,⟨(R u109 Z2324 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614⟩,⟨⟨Z386,(R (R Z4955 u76 76) u96 96),Z386,Z386⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6310 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2524 49),Z3868⟩,⟨⟨(R Z695 u16 16),Z5151,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u102 Z1961 102),Z6544,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u56 Z2846 56),(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4452 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R Z5633 u90 90),Z1142,Z1142⟩,⟨Z2211,(R Z7237 u64 64),Z2211,Z2211⟩,Z3385⟩,⟨⟨(R u102 Z282 102),(R Z4802 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1484 93),Z6088,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z7677 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3649⟩,⟨⟨Z466,(R (R Z5002 u76 76) u96 96),Z466,Z466⟩,⟨Z1789,(R (R Z6342 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2558 113),(R Z3975 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5229,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2011 103),Z6596,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2946,(R Z4142 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4530 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,Z5769,Z1180,Z1180⟩,⟨Z2244,(R (R Z7413 u16 16) u80 80),Z2244,Z2244⟩,Z3462⟩,⟨⟨Z328,(R Z4839 u91 91),Z328,Z328⟩,⟨(R u29 Z1506 29),Z6142,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2459 u16 16) u64 64),Z3741⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨Z1826,Z6402,Z1826,Z1826⟩,(R u113 Z2605 113),(R Z4007 u96 96)⟩,⟨⟨(R Z934 u90 90),Z5293,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u103 Z2061 103),Z6694,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u124 Z3084 124),(R Z4206 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4656,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1215,Z5990,Z1215,Z1215⟩,⟨(R u124 Z2282 124),(R (R Z7446 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3528⟩,⟨⟨Z347,(R (R Z4910 u76 76) u96 96),Z347,Z347⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6242,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2492 49),Z3794⟩,⟨⟨Z567,Z5110,Z567,Z567⟩,⟨Z1847,Z6462,Z1847,Z1847⟩,(R u102 Z2770 102),(R Z4055 u76 76)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z5466,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z2152,(R Z6828 u64 64),Z2152,Z2152⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4343,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z5511 u90 90),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2161,(R (R Z6934 u16 16) u80 80),Z2161,Z2161⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z159,(R Z4736 u76 76),Z159,Z159⟩,⟨Z1230,Z6000,Z1230,Z1230⟩,⟨(R u45 Z2301 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3564⟩,⟨⟨Z359,(R Z4923 u76 76),Z359,Z359⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6266,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2506 113),Z3826⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5122 u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1853,Z6474,Z1853,Z1853⟩,(R u56 Z2791 56),(R (R Z4069 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4426 u90 90) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,Z5572,Z1102,Z1102⟩,⟨Z2186,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2186,Z2186⟩,Z3337⟩,⟨⟨(R u65 Z221 65),Z4762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1376,Z6052,Z1376,Z1376⟩,⟨(R u45 Z2333 45),(R (R Z7481 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3619⟩,⟨⟨(R Z401 u80 80),(R Z4973 u76 76),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1737 u38 38),(R (R Z6318 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2529 49),Z3877⟩,⟨⟨Z722,Z5208,Z722,Z722⟩,⟨(R u102 Z1966 102),Z6560,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u56 Z2856 56),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4475 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,(R (R Z5658 u91 91) u96 96),Z1147,Z1147⟩,⟨Z2219,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2219,Z2219⟩,Z3395⟩,⟨⟨(R u102 Z289 102),(R Z4813 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1492 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3665⟩,⟨⟨Z477,(R Z5015 u76 76),Z477,Z477⟩,⟨(R u103 Z1808 103),Z6350,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2579 49),Z3983⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5242 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6612,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,(R u124 Z2975 124),Z4151⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4535 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1194,Z5960,Z1194,Z1194⟩,⟨Z2253,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2253,Z2253⟩,Z3491⟩,⟨⟨(R u103 Z333 103),(R Z4853 u96 96),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1534 93),Z6156,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2469,Z3761⟩,⟨⟨Z524,(R Z5090 u91 91),Z524,Z524⟩,⟨Z1831,Z6422,Z1831,Z1831⟩,Z2626,Z4024⟩,⟨⟨(R Z960 u20 20),Z5426,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z2084 45),Z6740,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R u92 Z3091 92) 124),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4370 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R Z5521 u91 91) u96 96),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z2170,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2170,Z2170⟩,Z3319⟩,⟨⟨(R Z166 u20 20),(R (R Z4740 u76 76) u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1255 29),Z6014,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2313 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3575⟩,⟨⟨Z366,(R Z4927 u76 76),Z366,Z366⟩,⟨Z1659,(R (R Z6296 u16 16) u80 80),Z1659,Z1659⟩,(R u113 Z2513 113),Z3842⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5132 u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1857,(R Z6490 u64 64),Z1857,Z1857⟩,(R u63 Z2802 63),(R (R Z4074 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4431 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R (R Z5601 u90 90) u96 96),Z1114,Z1114⟩,⟨Z2193,(R (R Z7192 u16 16) u80 80),Z2193,Z2193⟩,Z3357⟩,⟨⟨Z261,(R Z4771 u90 90),Z261,Z261⟩,⟨(R u29 Z1468 29),Z6068,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635⟩,⟨⟨(R u1 Z408 1),(R (R Z4984 u76 76) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u102 Z1755 102),(R (R Z6325 u16 16) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2549 113),Z3881⟩,⟨⟨(R Z748 u16 16),Z5216,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6572,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R (R u56 Z2865 56) u64 64),Z4122⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4494 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,(R Z5693 u91 91),Z1158,Z1158⟩,⟨Z2224,(R (R Z7402 u16 16) u80 80),Z2224,Z2224⟩,Z3434⟩,⟨⟨Z294,Z4820,Z294,Z294⟩,⟨(R u93 Z1498 93),Z6122,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3718⟩,⟨⟨Z503,(R Z5042 u76 76),Z503,Z503⟩,⟨Z1819,Z6366,Z1819,Z1819⟩,(R u49 Z2589 49),Z3994⟩,⟨⟨Z900,(R Z5258 u96 96),Z900,Z900⟩,⟨(R u56 Z2047 56),Z6636,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u63 Z3011 63),Z4167⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4568,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R (R Z5969 u16 16) u80 80),Z1201,Z1201⟩,⟨(R Z2266 u60 60),(R (R Z7428 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3498⟩,⟨⟨Z340,Z4883,Z340,Z340⟩,⟨(R u29 Z1555 29),Z6186,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2478,Z3765⟩,⟨⟨Z531,Z5096,Z531,Z531⟩,⟨Z1835,Z6438,Z1835,Z1835⟩,(R u49 Z2682 49),Z4028⟩,⟨⟨(R u84 Z1016 84),(R (R Z5443 u91 91) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u109 Z2121 109),Z6758,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3095 124),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R Z5535 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2176,(R (R Z7069 u16 16) u80 80),Z2176,Z2176⟩,Z3324⟩,⟨⟨(R u84 Z177 84),(R Z4746 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1316,Z6024,Z1316,Z1316⟩,⟨(R u109 Z2318 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3594⟩,⟨⟨(R Z379 u16 16),(R Z4952 u76 76),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6302 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2517 113),Z3855⟩,⟨⟨Z671,(R Z5142 u96 96),Z671,Z671⟩,⟨Z1865,Z6538,Z1865,Z1865⟩,(R u56 Z2841 56),(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4447 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,(R Z5611 u90 90),Z1135,Z1135⟩,⟨Z2205,(R (R Z7199 u16 16) u80 80),Z2205,Z2205⟩,Z3375⟩,⟨⟨(R Z273 u38 38),Z4779,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u29 Z1475 29),Z6078,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),(R Z7577 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3644⟩,⟨⟨Z459,(R (R Z4992 u76 76) u91 91),Z459,Z459⟩,⟨(R Z1786 u39 39),(R (R Z6334 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2555 113),Z3885⟩,⟨⟨(R Z773 u80 80),(R Z5224 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z2008 103),Z6584,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u113 Z2921 113),Z4134⟩⟩,⟨⟨⟨Z88,(R Z4526 u96 96),Z88,Z88⟩,⟨Z1169,(R Z5732 u96 96),Z1169,Z1169⟩,⟨Z2238,(R (R Z7409 u16 16) u80 80),Z2238,Z2238⟩,Z3456⟩,⟨⟨Z317,(R Z4831 u90 90),Z317,Z317⟩,⟨(R u29 Z1503 29),Z6136,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2456 u64 64),Z3733⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5061 u91 91),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1823,Z6386,Z1823,Z1823⟩,(R u113 Z2602 113),(R Z3999 u90 90)⟩,⟨⟨(R Z907 u20 20),Z5270,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6658,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u124 Z3033 124),Z4194⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4652,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1209,Z5976,Z1209,Z1209⟩,⟨(R u124 Z2274 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3505⟩,⟨⟨(R u103 Z344 103),(R Z4907 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1565 29),Z6210,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2486 u80 80),Z3774⟩,⟨⟨(R Z560 u76 76),Z5105,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1840,Z6456,Z1840,Z1840⟩,(R u62 (R u56 Z2745 56) 62),(R Z4050 u76 76)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z5457 u96 96),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z2136,(R (R Z6791 u16 16) u80 80),Z2136,Z2136⟩,(R u109 (R u93 Z3150 93) 109),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4401,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,Z5545,Z1065,Z1065⟩,⟨Z2182,(R (R Z7074 u16 16) u80 80),Z2182,Z2182⟩,Z3329⟩,⟨⟨Z194,(R Z4755 u90 90),Z194,Z194⟩,⟨(R Z1328 u28 28),Z6038,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3615⟩,⟨⟨Z389,(R Z4959 u76 76),Z389,Z389⟩,⟨Z1712,(R (R Z6312 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2525 49),Z3873⟩,⟨⟨(R Z718 u80 80),Z5152,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1962 102),Z6546,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u56 Z2847 56),(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4470 u91 91) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,(R Z5638 u90 90),Z1143,Z1143⟩,⟨Z2212,(R (R Z7294 u16 16) u80 80),Z2212,Z2212⟩,Z3388⟩,⟨⟨(R u102 Z283 102),Z4803,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1486 93),Z6090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7681 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3651⟩,⟨⟨Z471,(R (R Z5005 u76 76) u96 96),Z471,Z471⟩,⟨(R Z1791 u39 39),(R (R Z6344 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2575,(R Z3976 u76 76)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5230,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2013 103),(R Z6598 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u62 Z2953 62),(R Z4143 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4531 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z5774,Z1181,Z1181⟩,⟨Z2246,(R (R Z7414 u16 16) u80 80),Z2246,Z2246⟩,Z3463⟩,⟨⟨Z329,(R Z4843 u91 91),Z329,Z329⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6144,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R (R Z2460 u16 16) u64 64),Z3756⟩,⟨⟨Z513,Z5067,Z513,Z513⟩,⟨Z1827,Z6410,Z1827,Z1827⟩,(R u113 Z2612 113),Z4010⟩,⟨⟨Z936,Z5298,Z936,Z936⟩,⟨(R u103 Z2065 103),Z6713,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 (R u92 Z3085 92) 124),(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1216 56),Z5992,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u124 Z2285 124),(R (R Z7447 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3531⟩,⟨⟨Z353,(R Z4911 u76 76),Z353,Z353⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6246,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2493 49),Z3797⟩,⟨⟨Z569,(R (R Z5116 u90 90) u96 96),Z569,Z569⟩,⟨Z1848,Z6464,Z1848,Z1848⟩,(R u102 Z2779 102),(R Z4062 u76 76)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z5468,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z2156,Z6889,Z2156,Z2156⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z4326 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4346,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z5514 u90 90),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z2164,(R (R Z6936 u16 16) u80 80),Z2164,Z2164⟩,(R (R (R (R Z3314 u96 96) u120 120) u126 126) u127 127)⟩,⟨⟨(R Z162 u20 20),(R Z4737 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1233 84),Z6004,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u45 Z2302 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3566⟩,⟨⟨Z360,(R (R Z4924 u76 76) u90 90),Z360,Z360⟩,⟨(R (R Z1630 u16 16) u64 64),Z6270,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2507 113),Z3827⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5127 u91 91) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1854,Z6478,Z1854,Z1854⟩,(R u63 (R u56 Z2792 56) 63),(R (R Z4070 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4427 u90 90) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R (R (R Z5587 u90 90) u91 91) u96 96),Z1107,Z1107⟩,⟨Z2187,Z7110,Z2187,Z2187⟩,Z3339⟩,⟨⟨(R Z244 u101 101),Z4763,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1380,Z6054,Z1380,Z1380⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3620⟩,⟨⟨Z402,(R Z4974 u76 76),Z402,Z402⟩,⟨(R u102 Z1749 102),(R (R Z6320 u16 16) u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u49 Z2530 49),Z3878⟩,⟨⟨Z724,(R Z5209 u90 90),Z724,Z724⟩,⟨(R u102 Z1968 102),Z6562,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u56 Z2859 56),(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4486 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R Z5666 u91 91),Z1148,Z1148⟩,⟨Z2220,(R Z7391 u64 64),Z2220,Z2220⟩,Z3399⟩,⟨⟨(R u102 Z291 102),(R Z4815 u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1494 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2409 109),Z3670⟩,⟨⟨Z478,(R Z5016 u76 76),Z478,Z478⟩,⟨(R u103 Z1809 103),Z6352,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2586 49),Z3984⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5248 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6614,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u124 Z2986 124),Z4152⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4563,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1195,Z5962,Z1195,Z1195⟩,⟨Z2255,(R (R Z7424 u16 16) u80 80),Z2255,Z2255⟩,Z3493⟩,⟨⟨Z334,(R Z4854 u96 96),Z334,Z334⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6160,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,Z2472,Z3762⟩,⟨⟨Z525,(R Z5091 u96 96),Z525,Z525⟩,⟨Z1832,Z6424,Z1832,Z1832⟩,(R (R Z2652 u20 20) u60 60),Z4025⟩,⟨⟨Z962,(R (R Z5432 u90 90) u96 96),Z962,Z962⟩,⟨(R u109 Z2110 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3092 124),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4374 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1034 84),(R Z5522 u91 91),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2171,Z6951,Z2171,Z2171⟩,Z3320⟩,⟨⟨(R Z167 u20 20),(R Z4741 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1260 29),Z6016,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2314 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3578⟩,⟨⟨Z369,(R Z4930 u76 76),Z369,Z369⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6298 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2514 113),Z3847⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5133 u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1858,(R Z6492 u64 64),Z1858,Z1858⟩,(R u103 Z2829 103),(R (R Z4075 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4432 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1117,(R (R Z5602 u90 90) u96 96),Z1117,Z1117⟩,⟨Z2197,(R (R Z7193 u16 16) u80 80),Z2197,Z2197⟩,Z3359⟩,⟨⟨Z268,Z4774,Z268,Z268⟩,⟨(R u29 Z1471 29),Z6070,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3639⟩,⟨⟨(R u65 Z434 65),(R (R Z4985 u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u102 Z1756 102),(R (R Z6326 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2551 113),Z3882⟩,⟨⟨Z768,Z5217,Z768,Z768⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6574,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u49 Z2895 49),Z4123⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4495 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,(R Z5710 u96 96),Z1160,Z1160⟩,⟨Z2230,(R (R Z7403 u16 16) u80 80),Z2230,Z2230⟩,Z3451⟩,⟨⟨Z300,Z4821,Z300,Z300⟩,⟨(R u93 Z1499 93),Z6130,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2421 109),Z3719⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5058,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1820,Z6368,Z1820,Z1820⟩,(R u49 Z2590 49),Z3995⟩,⟨⟨Z901,(R Z5261 u96 96),Z901,Z901⟩,⟨Z2048,Z6638,Z2048,Z2048⟩,(R u63 Z3012 63),Z4170⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4571,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,(R (R Z5970 u16 16) u80 80),Z1203,Z1203⟩,⟨Z2269,(R (R Z7429 u16 16) u80 80),Z2269,Z2269⟩,Z3500⟩,⟨⟨(R u103 Z341 103),Z4884,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1556 29),Z6194,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2483 u80 80),Z3769⟩,⟨⟨Z551,Z5097,Z551,Z551⟩,⟨Z1836,Z6444,Z1836,Z1836⟩,(R u113 Z2708 113),Z4030⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z5448 u91 91),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u109 Z2122 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R u92 Z3096 92) 124),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4383,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1050 29),(R Z5536 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2177,(R (R Z7070 u16 16) u80 80),Z2177,Z2177⟩,Z3325⟩,⟨⟨(R u84 Z179 84),Z4751,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1317,(R Z6026 u64 64),Z1317,Z1317⟩,⟨(R u109 Z2320 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3595⟩,⟨⟨Z380,(R (R Z4953 u76 76) u90 90),Z380,Z380⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6304 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨(R Z692 u16 16),(R Z5143 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1870,Z6540,Z1870,Z1870⟩,(R u56 Z2843 56),(R Z4082 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4450 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1136,(R Z5612 u90 90),Z1136,Z1136⟩,⟨Z2209,(R (R Z7200 u16 16) u80 80),Z2209,Z2209⟩,Z3380⟩,⟨⟨Z275,Z4799,Z275,Z275⟩,⟨(R u29 Z1477 29),Z6082,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7651 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3645⟩,⟨⟨Z460,(R (R Z4995 u76 76) u91 91),Z460,Z460⟩,⟨(R Z1787 u39 39),(R (R Z6336 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2556 113),Z3886⟩,⟨⟨(R Z774 u80 80),Z5225,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z2009 103),Z6586,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u113 Z2927 113),(R Z4138 u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4527 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1170,(R Z5733 u96 96),Z1170,Z1170⟩,⟨Z2242,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2242,Z2242⟩,Z3458⟩,⟨⟨Z321,(R Z4832 u90 90),Z321,Z321⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6138,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R Z2457 u16 16),Z3735⟩,⟨⟨(R Z510 u90 90),(R Z5062 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1824,Z6392,Z1824,Z1824⟩,(R u113 Z2603 113),(R Z4002 u91 91)⟩,⟨⟨Z908,Z5272,Z908,Z908⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6676,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R (R Z3051 u91 91) u127 127),Z4196⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1210 56),Z5978,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u124 Z2276 124),(R (R Z7444 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3506⟩,⟨⟨(R u103 Z345 103),(R (R Z4908 u76 76) u90 90),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6218,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R Z2487 u80 80),Z3787⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z5108,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1845,Z6458,Z1845,Z1845⟩,(R u62 (R u56 Z2749 56) 62),(R Z4051 u76 76)⟩,⟨⟨(R u84 Z1021 84),(R Z5458 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2150,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2150,Z2150⟩,(R u109 (R u93 Z3151 93) 109),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4402,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5546,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2183,(R (R Z7076 u16 16) u80 80),Z2183,Z2183⟩,Z3331⟩,⟨⟨(R u1 Z195 1),(R Z4757 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1329 u28 28),(R (R Z6042 u16 16) u80 80),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2329,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2329,Z2329⟩,Z3616⟩,⟨⟨Z392,(R Z4961 u76 76),Z392,Z392⟩,⟨(R Z1733 u38 38),(R (R Z6313 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u49 Z2526 49),Z3874⟩,⟨⟨(R Z719 u80 80),Z5172,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1963 102),Z6554,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u56 Z2850 56),(R Z4095 u76 76)⟩⟩,⟨⟨⟨Z61,(R (R Z4471 u91 91) u96 96),Z61,Z61⟩,⟨Z1144,(R (R Z5653 u91 91) u96 96),Z1144,Z1144⟩,⟨Z2215,(R (R Z7295 u16 16) u80 80),Z2215,Z2215⟩,Z3390⟩,⟨⟨(R u102 Z286 102),Z4806,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1487 93),(R Z6098 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R Z7684 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3654⟩,⟨⟨Z472,(R (R Z5006 u76 76) u96 96),Z472,Z472⟩,⟨(R u103 Z1796 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2576 49),Z3978⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5236 u90 90) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2022 103),Z6602,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 Z2964 62),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4532 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1183,Z5838,Z1183,Z1183⟩,⟨Z2247,(R (R Z7415 u16 16) u80 80),Z2247,Z2247⟩,Z3465⟩,⟨⟨(R u103 Z330 103),(R Z4844 u91 91),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1508 29),Z6146,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2461 u16 16) u64 64),Z3758⟩,⟨⟨Z518,Z5068,Z518,Z518⟩,⟨Z1828,Z6414,Z1828,Z1828⟩,(R u113 Z2613 113),Z4012⟩,⟨⟨(R Z957 u20 20),(R Z5418 u90 90),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z2067 102),Z6719,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u124 Z3086 124),(R Z4211 u96 96)⟩⟩,⟨⟨⟨Z139,Z4676,Z139,Z139⟩,⟨(R u56 Z1217 56),Z5994,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2290 u76 76),(R (R Z7450 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3536⟩,⟨⟨Z354,(R Z4914 u76 76),Z354,Z354⟩,⟨(R u93 Z1593 93),Z6254,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2497 49),Z3799⟩,⟨⟨Z574,(R Z5117 u90 90),Z574,Z574⟩,⟨Z1849,Z6466,Z1849,Z1849⟩,(R (R Z2782 u120 120) u126 126),(R Z4063 u76 76)⟩,⟨⟨(R u84 Z1025 84),Z5489,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2157,Z6893,Z2157,Z2157⟩,(R u62 (R Z3183 u61 61) 62),Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20876 ok20876)
