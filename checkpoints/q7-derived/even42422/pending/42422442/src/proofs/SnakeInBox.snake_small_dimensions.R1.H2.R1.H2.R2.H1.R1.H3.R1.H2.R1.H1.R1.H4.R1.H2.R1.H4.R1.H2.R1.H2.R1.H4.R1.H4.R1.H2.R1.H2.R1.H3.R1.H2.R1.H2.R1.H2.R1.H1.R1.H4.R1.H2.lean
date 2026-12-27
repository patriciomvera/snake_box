import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s18566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017065582231592) (lf 57349) (lf 57349)) (node (lf 4362575917) (lf 1130538759554515012) (lf 4362575917) (lf 4362575917)) (lf 1876131) (lf 3359055)) (node (node (lf 1140957189) (lf 963880277192015926) (lf 1140957189) (lf 1140957189)) (node (lf 8486466154191170060422) (lf 127550328324104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315742763) (lf 900799095143686160)) (node (node (lf 1279072875734794252) (lf 11812429832) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12322920481182422974478) (lf 936845489046421518) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 13798700558169410289718) (lf 112161125400640)) (node (node (lf 130304007577741) (lf 11812429846) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827037) (lf 1153049058962374692) (lf 1827037) (lf 1827037)) (lf 3227913) (lf 79169132593168))) (node (node (node (lf 1089541) (lf 7822338316140471222316) (lf 1089541) (lf 1089541)) (node (lf 4228309023) (lf 1044949473161969744) (lf 4228309023) (lf 4228309023)) (lf 7852630117) (lf 3375457)) (node (node (lf 1171471) (lf 14227767360) (lf 1171471) (lf 1171471)) (node (lf 57729259970569) (lf 1098969576328445960) (lf 57729259970569) (lf 57729259970569)) (lf 139104127590573) (lf 86865915412510)) (node (node (lf 1351843) (lf 17181138952) (lf 1351843) (lf 1351843)) (node (lf 123159329734800) (lf 1107975676205760534) (lf 123159329734800) (lf 123159329734800)) (lf 2105577) (lf 963880284506996808)) (node (node (lf 131403519221903) (lf 1062939682415673380) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510321741) (lf 1062963873080770640) (lf 6510321741) (lf 6510321741)) (lf 3490077) (lf 116557896908816))) (node (node (node (lf 1543577607) (lf 11677466670) (lf 1543577607) (lf 1543577607)) (node (lf 614467) (lf 140753058619496) (lf 614467) (lf 614467)) (lf 1892455) (lf 3244397)) (node (node (lf 9346855575561) (lf 9372081006510169096264) (lf 9346855575561) (lf 9346855575561)) (node (lf 15772262603) (lf 1062963868517138440) (lf 15772262603) (lf 15772262603)) (lf 139654017663206) (lf 109964249595944)) (node (node (lf 56628540203047) (lf 1071941932861472780) (lf 56628540203047) (lf 56628540203047)) (node (lf 102762974726246480931749908) (lf 140750642249750) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9445872513899808129212) (lf 14228414548)) (node (node (lf 16308920467) (lf 1062940781927301158) (lf 16308920467) (lf 16308920467)) (node (lf 6510338135) (lf 1153056757691367492) (lf 6510338135) (lf 6510338135)) (lf 3309863) (lf 10603626526))) (node (node (node (lf 9740205138888510980100) (lf 524340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125908377247941) (lf 747674506507681800) (lf 125908377247941) (lf 125908377247941)) (lf 16040911047) (lf 3359103)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (node (lf 130306960629957) (lf 7674584201973245181964) (lf 130306960629957) (lf 130306960629957)) (lf 68727329169461) (lf 10939187252)) (node (node (lf 1333122667058069512) (lf 1130534357884059662) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 135804653068487) (lf 936845490522816548) (lf 135804653068487) (lf 135804653068487)) (lf 3187075) (lf 16912449603)) (node (node (lf 1564861) (lf 138004548419692) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 1153056760107286632) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440961) (lf 123155906297886)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 499765) (lf 936857584546742342) (lf 499765) (lf 499765)) (lf 1892515) (lf 3244369)) (node (node (lf 5167489029) (lf 1008923970718318646) (lf 5167489029) (lf 5167489029)) (node (lf 40136939708425) (lf 96768029392904) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 963859940119330832)) (node (node (lf 1288081174635470870) (lf 138001997414408) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 6510223437) (lf 9076734911060837531662) (lf 6510223437) (lf 6510223437)) (lf 17114783959) (lf 116553870237760)) (node (node (lf 8707655931444491223180) (lf 129752774836246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1810587) (lf 8707745999584586399782) (lf 1810587) (lf 1810587)) (lf 3195149) (lf 9664118800))) (node (node (node (lf 4630585349) (lf 117659287601196) (lf 4630585349) (lf 4630585349)) (node (lf 8523341855) (lf 1130534362313244752) (lf 8523341855) (lf 8523341855)) (lf 7852564517) (lf 3539297)) (node (node (lf 2080497675) (lf 15033172032) (lf 2080497675) (lf 2080497675)) (node (lf 7047028745) (lf 114361021104136) (lf 7047028745) (lf 7047028745)) (lf 1135037413930598572) (lf 954852741804097566)) (node (node (lf 29140078370853) (lf 137998104690700) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430150867) (lf 891803990382395414) (lf 14430150867) (lf 14430150867)) (lf 1040507) (lf 1144024264971190339)) (node (node (lf 8781442908838841073806) (lf 1107975678689460260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8389369941) (lf 140753998577782) (lf 8389369941) (lf 8389369941)) (lf 3440927) (lf 138548129792016))) (node (node (node (lf 2617368583) (lf 9371846805035894243374) (lf 2617368583) (lf 2617368583)) (node (lf 1663171) (lf 1130537662727225452) (lf 1663171) (lf 1663171)) (lf 7047274535) (lf 3342709)) (node (node (lf 1225023080250851340) (lf 117661435084876) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 59928820162629) (lf 1071984262045827080) (lf 59928820162629) (lf 59928820162629)) (lf 139654017630382) (lf 548904)) (node (node (lf 88859811120685952352403462) (lf 140747891376140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120960574963908) (lf 140753058463766) (lf 120960574963908) (lf 120960574963908)) (lf 141304358953199) (lf 1144030862041055299)) (node (node (lf 11363464594523139899412) (lf 1130538757541249062) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8523604055) (lf 1153049061244076102) (lf 8523604055) (lf 8523604055)) (lf 3309867) (lf 1144001175226859550))) (node (node (node (lf 9740205152083120300036) (lf 954875276826345524) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8412634141899923931268) (lf 140746883694600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959) (lf 3473791)) (node (node (lf 10182981059645083369476) (lf 85221546491912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8117504253868195217548) (lf 9076734909961325903884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662549) (lf 117653516083252)) (node (node (lf 11745468587) (lf 90170355646484) (lf 11745468587) (lf 11745468587)) (node (lf 135254360342726) (lf 8707745998485074772004) (lf 135254360342726) (lf 135254360342726)) (lf 3260675) (lf 7822131135164449013776)) (node (node (lf 2056381) (lf 138005219508342) (lf 2056381) (lf 2056381)) (lf 17248821469) (lf 3547567) (lf 900815587817930792)))) (node (node (node (node (lf 1597573) (lf 11543150636) (lf 1597573) (lf 1597573)) (node (lf 16980091053) (lf 1062958374113345606) (lf 16980091053) (lf 16980091053)) (lf 1990851) (lf 3211609)) (node (node (lf 112711552868493) (lf 918844280247222336) (lf 112711552868493) (lf 112711552868493)) (node (lf 7047028807) (lf 1098968476816801800) (lf 7047028807) (lf 7047028807)) (lf 68726792233005) (lf 9664225296)) (node (node (lf 1843359) (lf 138004279394312) (lf 1843359) (lf 1843359)) (node (lf 6510223377) (lf 936838887815544852) (lf 6510223377) (lf 6510223377)) (lf 17249001717) (lf 1335360)) (node (node (lf 1433647) (lf 1130494776941264932) (lf 1433647) (lf 1433647)) (node (lf 1826971) (lf 8707908129171172032550) (lf 1826971) (lf 1826971)) (lf 3490065) (lf 9664200720))) (node (node (node (lf 2483200005) (lf 954858784151732270) (lf 2483200005) (lf 2483200005)) (node (lf 175926223028284) (lf 1062977065811017832) (lf 175926223028284) (lf 175926223028284)) (lf 15638241477) (lf 3260771)) (node (node (lf 96217938911367) (lf 112163608428616) (lf 96217938911367) (lf 96217938911367)) (node (lf 128107132035269) (lf 936856480001851400) (lf 128107132035269) (lf 128107132035269)) (lf 1957999) (lf 10603749406)) (node (node (lf 88255274414894044026257412) (lf 138000521592844) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430134419) (lf 1071947978161569814) (lf 14430134419) (lf 14430134419)) (lf 2056427) (lf 13691543628)) (node (node (lf 97318524526737) (lf 140754334023716) (lf 97318524526737) (lf 97318524526737)) (node (lf 1024093) (lf 8560226106682844512324) (lf 1024093) (lf 1024093)) (lf 3178789) (lf 918821190502776862))) (node (node (node (lf 11208351879) (lf 9371900848231422787630) (lf 11208351879) (lf 11208351879)) (node (lf 97926090784102505085681668) (lf 1130537662861443182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7986798663) (lf 3449251)) (node (node (lf 11879456911) (lf 9372081008709192351820) (lf 11879456911) (lf 11879456911)) (node (lf 100344827939109294114947140) (lf 1099008059235991560) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896691) (lf 900814488306475052)) (node (node (lf 126455045701766) (lf 1130511268139532302) (lf 126455045701766) (lf 126455045701766)) (node (lf 134155184283844) (lf 140753863868438) (lf 134155184283844) (lf 134155184283844)) (lf 9445881521099197104318) (lf 1135024766928781398)) (node (node (lf 65424633159703) (lf 138001864065092) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 8707908152260916215888) (lf 8523603999) (lf 8523603999)) (lf 3391797) (lf 10603724830))) (node (node (node (lf 9597722763) (lf 14362001460) (lf 9597722763) (lf 9597722763)) (node (lf 5839069255) (lf 936826793187459080) (lf 5839069255) (lf 5839069255)) (lf 1621353597059760168) (lf 116559171977283)) (node (node (lf 10256777031044682629126) (lf 10402037768) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8707854109071898083468) (lf 747675606019391502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547861) (lf 139646432993332)) (node (node (lf 1417261) (lf 138001997414420) (lf 1417261) (lf 1417261)) (node (lf 6510256201) (lf 8707800041680603316260) (lf 6510256201) (lf 6510256201)) (lf 3416479) (lf 918813493921382416)) (node (node (lf 2056383) (lf 1130512371275055172) (lf 2056383) (lf 2056383)) (lf 827459) (lf 3260741) (lf 109955995140136)))) (node (node (node (node (lf 1597575) (lf 918828887084367916) (lf 1597575) (lf 1597575)) (node (lf 4362592303) (lf 1130537660177088582) (lf 4362592303) (lf 4362592303)) (lf 7315726437) (lf 3391835)) (node (node (lf 7527046280383705464964) (lf 1144024264971190336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57729796874309) (lf 891803990382395400) (lf 57729796874309) (lf 57729796874309)) (lf 139104127639757) (lf 89620801191966)) (node (node (lf 303139) (lf 138004682096648) (lf 303139) (lf 303139)) (node (lf 114912724066449) (lf 747687700647411734) (lf 114912724066449) (lf 114912724066449)) (lf 2105591) (lf 138546787147840)) (node (node (lf 61026049777679) (lf 891802896575283236) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056395) (lf 9076861025044543668262) (lf 2056395) (lf 2056395)) (lf 3375389) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 900815587818078254) (lf 13221601413) (lf 13221601413)) (node (lf 21475369022) (lf 1130537662458789992) (lf 21475369022) (lf 21475369022)) (lf 15906676901) (lf 3211625)) (node (node (lf 783713206245908618) (lf 117661166649416) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 127556839325892) (lf 936857579513495560) (lf 127556839325892) (lf 127556839325892)) (lf 69826438291503) (lf 1144021518340046878)) (node (node (lf 125355399856260) (lf 1130517865075179532) (lf 125355399856260) (lf 125355399856260)) (node (lf 7852433477) (lf 108863462883350) (lf 7852433477) (lf 7852433477)) (lf 141304224719085) (lf 1144026468625399884)) (node (node (lf 11879694480) (lf 1130512369261789222) (lf 11879694480) (lf 11879694480)) (node (lf 14832804045) (lf 1153049061109858372) (lf 14832804045) (lf 14832804045)) (lf 3326245) (lf 94568603549726))) (node (node (node (lf 40133315338247) (lf 139649654702126) (lf 40133315338247) (lf 40133315338247)) (node (lf 125907840344261) (lf 140754334679156) (lf 125907840344261) (lf 125907840344261)) (lf 16577798375) (lf 3391869)) (node (node (lf 114910844559501) (lf 139652204838996) (lf 114910844559501) (lf 114910844559501)) (node (lf 112713566560397) (lf 140753998102536) (lf 112713566560397) (lf 112713566560397)) (lf 9224480056519836713138) (lf 11544059948)) (node (node (lf 57727112241161) (lf 1044920335231418382) (lf 57727112241161) (lf 57727112241161)) (node (lf 7986667543) (lf 8560036937906308562980) (lf 7986667543) (lf 7986667543)) (lf 17249067233) (lf 15033172035)) (node (node (lf 516157) (lf 138002669371472) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 1153052360450097232) (lf 17114587351) (lf 17114587351)) (lf 3391803) (lf 112160789856286))) (node (node (node (lf 1155085) (lf 17046683700) (lf 1155085) (lf 1155085)) (node (lf 127007083520135) (lf 90162369576968) (lf 127007083520135) (lf 127007083520135)) (lf 15638257865) (lf 89619861766160)) (node (node (lf 1269899) (lf 90170355646472) (lf 1269899) (lf 1269899)) (node (lf 7449747471) (lf 6125057700878335901710) (lf 7449747471) (lf 7449747471)) (lf 69826975260759) (lf 1335350)) (node (node (lf 11068532865973856059404) (lf 138004547862548) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 761931) (lf 1153035864822644772) (lf 761931) (lf 761931)) (lf 3547567) (lf 7379472327789397770256)) (node (node (lf 2056347) (lf 1062957274601717828) (lf 2056347) (lf 2056347)) (lf 106994141370981130044981282) (lf 3293511) (lf 918844280247222312))))) (node (node (node (node (node (lf 548869) (lf 1144024264971190312) (lf 548869) (lf 548869)) (node (lf 532541) (lf 140750642962500) (lf 532541) (lf 532541)) (lf 1925351) (lf 3408207)) (node (node (lf 3020038157) (lf 13422362678) (lf 3020038157) (lf 3020038157)) (node (lf 1035945575395639430) (lf 129749620015112) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235) (lf 918813493921603600)) (node (node (lf 1302559) (lf 16845766664) (lf 1302559) (lf 1302559)) (node (lf 12322920488879407054862) (lf 140749300678670) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17114783987) (lf 112155286855744)) (node (node (lf 130303739076749) (lf 138001863180310) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810643) (lf 9076861023945032040484) (lf 1810643) (lf 1810643)) (lf 3293449) (lf 9664102416))) (node (node (node (lf 872488965) (lf 112161729380396) (lf 872488965) (lf 872488965)) (node (lf 8523341879) (lf 1130531063778312272) (lf 8523341879) (lf 8523341879)) (lf 7315693637) (lf 3408225)) (node (node (lf 25840603766799) (lf 1135023662652096576) (lf 25840603766799) (lf 25840603766799)) (node (lf 7047094345) (lf 1107976775717404680) (lf 7047094345) (lf 7047094345)) (lf 130307497500845) (lf 900809546275553310)) (node (node (lf 1368227) (lf 17180876808) (lf 1368227) (lf 1368227)) (node (lf 123159329702032) (lf 140748494503958) (lf 123159329702032) (lf 123159329702032)) (lf 140753999134952) (lf 13423108168)) (node (node (lf 131403384971407) (lf 1071946881670430756) (lf 131403384971407) (lf 131403384971407)) (node (lf 8389402717) (lf 140751448440912) (lf 8389402717) (lf 8389402717)) (lf 3522845) (lf 9371900831738748370960))) (node (node (node (lf 2617319431) (lf 1135002771931004974) (lf 2617319431) (lf 2617319431)) (node (lf 680003) (lf 140754334580840) (lf 680003) (lf 680003)) (lf 7449944167) (lf 3285391)) (node (node (lf 44531361898509) (lf 116561923440716) (lf 44531361898509) (lf 44531361898509)) (node (lf 13758980235) (lf 1107999865461932040) (lf 13758980235) (lf 13758980235)) (lf 1144045712696983726) (lf 116559171977256)) (node (node (lf 88858040197222780681601030) (lf 1130534357749841932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 134704470319301) (lf 140750776483862) (lf 134704470319301) (lf 134704470319301)) (lf 9335178535360133824700) (lf 14227767363)) (node (node (lf 133052920774802) (lf 1130533259983028262) (lf 133052920774802) (lf 133052920774802)) (node (lf 794719) (lf 8560226107782356140102) (lf 794719) (lf 794719)) (lf 3326247) (lf 86865714003998))) (node (node (node (lf 79791760605864921497911300) (lf 139646432968756) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 117111747289221) (lf 96766418583560) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015) (lf 3383707)) (node (node (lf 3556941843) (lf 139653010145376) (lf 3556941843) (lf 3556941843)) (node (lf 121509793800333) (lf 936845488912203788) (lf 121509793800333) (lf 121509793800333)) (lf 13724936101522781798484) (lf 10939269172)) (node (node (lf 3154485291) (lf 1130537656418992142) (lf 3154485291) (lf 3154485291)) (node (lf 1108007568553951430) (lf 1044931881579905060) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195139) (lf 16913031292)) (node (node (lf 1548467) (lf 138004682637422) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 9076870070726705397868) (lf 15101321425) (lf 15101321425)) (lf 3473729) (lf 9371954882630858309662)))) (node (node (node (node (lf 1106053) (lf 1135023662652096552) (lf 1106053) (lf 1106053)) (node (lf 8389107765) (lf 1130517868967493702) (lf 8389107765) (lf 8389107765)) (lf 1990891) (lf 3539285)) (node (node (lf 5167751181) (lf 15033172022) (lf 5167751181) (lf 5167751181)) (node (lf 5436416071) (lf 936838887815544840) (lf 5436416071) (lf 5436416071)) (lf 16040943787) (lf 963849490866397200)) (node (node (lf 1288081174635470862) (lf 114359611817992) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5436448785) (lf 8707908115977032499214) (lf 5436448785) (lf 5436448785)) (lf 16577781975) (lf 117653516083264)) (node (node (lf 8707709976289488486540) (lf 17181138966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1827027) (lf 1153029267886997542) (lf 1827027) (lf 1827027)) (lf 3162383) (lf 900799095143661584))) (node (node (node (lf 1409392645) (lf 123156845821996) (lf 1409392645) (lf 1409392645)) (node (lf 12819226783) (lf 1130537660848177232) (lf 12819226783) (lf 12819226783)) (lf 6778560549) (lf 3162467)) (node (node (lf 3154370575) (lf 16912449600) (lf 3154370575) (lf 3154370575)) (node (lf 114912455614661) (lf 127555160834056) (lf 114912455614661) (lf 114912455614661)) (lf 1135037413930401964) (lf 954870333990141982)) (node (node (lf 55528894308389) (lf 738675560435449868) (lf 55528894308389) (lf 55528894308389)) (node (lf 16309199059) (lf 936839987327189014) (lf 16309199059) (lf 16309199059)) (lf 2072827) (lf 1144024269602144328)) (node (node (lf 8781505959783715651726) (lf 1130538757407031332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 761941) (lf 7674737355146901635140) (lf 761941) (lf 761941)) (lf 3473695) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 112161863598126) (lf 2617434119) (lf 2617434119)) (node (lf 1728707) (lf 1108015261108060268) (lf 1728707) (lf 1728707)) (lf 7986864231) (lf 3252619)) (node (node (lf 1225023080250851336) (lf 123158993305676) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 44535388872717) (lf 1099005860212703240) (lf 44535388872717) (lf 44535388872717)) (lf 1144045712696983726) (lf 1597480)) (node (node (lf 95668720124038) (lf 738675560569667598) (lf 95668720124038) (lf 95668720124038)) (node (lf 134155184283858) (lf 1108015258624950294) (lf 134155184283858) (lf 134155184283858)) (lf 9445881521099734106334) (lf 14362001475)) (node (node (lf 11363716799950764785700) (lf 140748629696550) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6376054815) (lf 9076861042636729712710) (lf 6376054815) (lf 6376054815)) (lf 3375405) (lf 918821190502973470))) (node (node (node (lf 1138699) (lf 13690830900) (lf 1138699) (lf 1138699)) (node (lf 8412670170696942895236) (lf 738668406630367240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841) (lf 3506559)) (node (node (lf 30238650327059) (lf 137998104625160) (lf 30238650327059) (lf 30238650327059)) (node (lf 8707800064226900869260) (lf 8707908114877520871436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664576213) (lf 123156241842228)) (node (node (lf 15772000427) (lf 137999849668628) (lf 15772000427) (lf 15772000427)) (node (lf 135254830145734) (lf 7674737337554715590692) (lf 135254830145734) (lf 135254830145734)) (lf 3293443) (lf 86871082516496)) (node (node (lf 1564851) (lf 17181311131) (lf 1564851) (lf 1564851)) (lf 17248821457) (lf 3178821) (lf 4295393320)))) (node (node (node (node (lf 1138823) (lf 1144008871808237612) (lf 1138823) (lf 1138823)) (node (lf 16912982188) (lf 1130533262130511942) (lf 16912982188) (lf 16912982188)) (lf 1990819) (lf 3277145)) (node (node (lf 112711552835717) (lf 954873077803057216) (lf 112711552835717) (lf 112711552835717)) (node (lf 4899528713) (lf 1107975676205760520) (lf 4899528713) (lf 4899528713)) (lf 13429720636300764741676) (lf 13087408144)) (node (node (lf 1843345) (lf 129752774836232) (lf 1843345) (lf 1843345)) (node (lf 53331750395921) (lf 1062977062656868372) (lf 53331750395921) (lf 53331750395921)) (lf 16577896681) (lf 548928)) (node (node (lf 25841409253391) (lf 96768030367780) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728715) (lf 9003056034351061729318) (lf 1728715) (lf 1728715)) (lf 3277077) (lf 1134986279256588304))) (node (node (node (lf 4630683653) (lf 1008901980485484590) (lf 4630683653) (lf 4630683653)) (node (lf 175926223028284) (lf 1130533264412213352) (lf 175926223028284) (lf 175926223028284)) (lf 15638241445) (lf 3309923)) (node (node (lf 6420178585566483398790) (lf 9371864833728054919240) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1044949476249747652) (lf 1044942872669356040) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8523735147) (lf 13087522846)) (node (node (lf 94569074278532) (lf 1130511268005314572) (lf 94569074278532) (lf 94569074278532)) (node (lf 8929188018558074372242) (lf 1098969576328445974) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2072701) (lf 13690830915)) (node (node (lf 97318457409680) (lf 96768164585510) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305045) (lf 8707800059272789360708) (lf 15101305045) (lf 15101305045)) (lf 3195173) (lf 10603528222))) (node (node (node (lf 13355835527) (lf 117659421818926) (lf 13355835527) (lf 13355835527)) (node (lf 97926681079912863791333380) (lf 1108016360619688046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798631) (lf 3187075)) (node (node (lf 14026940559) (lf 8265105231896812109908) (lf 14026940559) (lf 14026940559)) (node (lf 100344237589254090412032012) (lf 1108015258624950280) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880275) (lf 918828892922937388)) (node (node (lf 1035923583015338118) (lf 1130512367651176462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761367) (lf 140753998102550) (lf 1761367) (lf 1761367)) (lf 9408965512754617893054) (lf 1144031961552699459)) (node (node (lf 11437260579116744491030) (lf 108863463579718) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321431) (lf 9076843033735778336848) (lf 15101321431) (lf 15101321431)) (lf 3424565) (lf 1144001175226941470))) (node (node (node (lf 11476770955) (lf 15033172020) (lf 11476770955) (lf 11476770955)) (node (lf 98531217821732469624815622) (lf 1044913185854963720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282128667113555558440) (lf 734173610343907344)) (node (node (lf 10256777044238822162438) (lf 16844488712) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7449747531) (lf 891790796242731022) (lf 7449747531) (lf 7449747531)) (lf 139104664461525) (lf 10939269174)) (node (node (lf 24741897609229) (lf 138002668584980) (lf 24741897609229) (lf 24741897609229)) (node (lf 189122443133012) (lf 8781587017975575740452) (lf 189122443133012) (lf 189122443133012)) (lf 3449251) (lf 9664004112)) (node (node (lf 1466523) (lf 936856485035114564) (lf 1466523) (lf 1466523)) (lf 843843) (lf 3342661) (lf 116553870213160)))) (node (node (node (node (lf 1204363) (lf 954857684640202796) (lf 1204363) (lf 1204363)) (node (lf 4362592287) (lf 140750777180230) (lf 4362592287) (lf 4362592287)) (lf 7852597349) (lf 3490139)) (node (node (lf 918828891648401546) (lf 954875276826345536) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 44535120437257) (lf 936839987327189000) (lf 44535120437257) (lf 44535120437257)) (lf 139104127639725) (lf 89620801290270)) (node (node (lf 319523) (lf 138005084798984) (lf 319523) (lf 319523)) (node (lf 123709085524113) (lf 891802890870751254) (lf 123709085524113) (lf 123709085524113)) (lf 2023657) (lf 139646432993344)) (node (node (lf 11142328850567594852366) (lf 1130512369127571492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663131) (lf 1153056755678101542) (lf 1663131) (lf 1663131)) (lf 3391773) (lf 9371846788543219826704))) (node (node (node (lf 13221798021) (lf 954858784151830574) (lf 13221798021) (lf 13221798021)) (node (lf 21475369020) (lf 1108013062084804712) (lf 21475369020) (lf 21475369020)) (lf 16443547845) (lf 3309929)) (node (node (lf 783713206245908614) (lf 123158724870216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 127557309112518) (lf 1044943972181000200) (lf 127557309112518) (lf 127557309112518)) (lf 8523735087) (lf 94568939094056)) (node (node (lf 1368103) (lf 1044920335097200652) (lf 1368103) (lf 1368103)) (node (lf 5704818709) (lf 114361021104150) (lf 5704818709) (lf 5704818709)) (lf 9445872513900345131228) (lf 963886874261880899)) (node (node (lf 11879678096) (lf 1130517866820010022) (lf 11879678096) (lf 11879678096)) (node (lf 16980353237) (lf 9003074065242245660740) (lf 16980353237) (lf 16980353237)) (lf 3162407) (lf 95668115193886))) (node (node (node (lf 40134925950981) (lf 109955995140148) (lf 40134925950981) (lf 40134925950981)) (node (lf 112713432342661) (lf 140753998143606) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 3416479)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (node (lf 130306155323589) (lf 792711609138135052) (lf 130306155323589) (lf 130306155323589)) (lf 2007157) (lf 1144008874291871788)) (node (node (lf 57727112224777) (lf 1130531059349127182) (lf 57727112224777) (lf 57727112224777)) (node (lf 65426780905495) (lf 8707610890496253411364) (lf 65426780905495) (lf 65426780905495)) (lf 17249050849) (lf 15033983072)) (node (node (lf 1007677) (lf 127555161251944) (lf 1007677) (lf 1007677)) (node (lf 14967038111) (lf 8781713156148537688168) (lf 14967038111) (lf 14967038111)) (lf 3350935) (lf 8265096195010743402526))) (node (node (node (lf 1140957195) (lf 112155286831158) (lf 1140957195) (lf 1140957195)) (node (lf 1035945575462789314) (lf 91262015422472) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638241481) (lf 89619861782544)) (node (node (lf 156136825323532) (lf 137999715434504) (lf 156136825323532) (lf 156136825323532)) (node (lf 7449665551) (lf 7674584203072756809742) (lf 7449665551) (lf 7449665551)) (lf 69826975260727) (lf 138549404860470)) (node (node (lf 97318390243469) (lf 17181925396) (lf 97318390243469) (lf 97318390243469)) (node (lf 778315) (lf 8707908128071660404772) (lf 778315) (lf 778315)) (lf 3383707) (lf 94567664025616)) (node (node (lf 9224227824150015983770) (lf 1130533261996294212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892581) (lf 3342663) (lf 954873077803057192))))) (node (node (node (node (node (lf 286727) (lf 954875276826345512) (lf 286727) (lf 286727)) (node (lf 8389140541) (lf 140750642700356) (lf 8389140541) (lf 8389140541)) (lf 1990887) (lf 3457359)) (node (node (lf 5167521805) (lf 13690830902) (lf 5167521805) (lf 5167521805)) (node (lf 1646665) (lf 135247849242632) (lf 1646665) (lf 1646665)) (lf 15906726091) (lf 954852740864573456)) (node (node (lf 1288063580368977934) (lf 138001863180296) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12322920488879407022094) (lf 1153029266276384782) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577880279) (lf 116553870213155)) (node (node (lf 6936768500368374268044) (lf 127553751547926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1810635) (lf 1044931881714122790) (lf 1810635) (lf 1810635)) (lf 3326217) (lf 1143993478645448720))) (node (node (node (lf 1409359877) (lf 9371864818334892130348) (lf 1409359877) (lf 1409359877)) (node (lf 4228243487) (lf 1062963871671484496) (lf 4228243487) (lf 4228243487)) (lf 7315693605) (lf 3490145)) (node (node (lf 2080514063) (lf 1144030862041055296) (lf 2080514063) (lf 2080514063)) (node (lf 5436416009) (lf 140748628738056) (lf 5436416009) (lf 5436416009)) (lf 139104127393965) (lf 900806791725080606)) (node (node (lf 1400995) (lf 17181925384) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 96768163627030) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 13423370312)) (node (node (lf 131403384938639) (lf 1130534359360454692) (lf 131403384938639) (lf 131403384938639)) (node (lf 794717) (lf 1062977067220303976) (lf 794717) (lf 794717)) (lf 3359007) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 1144009971319963694) (lf 4764803079) (lf 4764803079)) (node (lf 1614019) (lf 1071986464089030764) (lf 1614019) (lf 1614019)) (lf 7986815079) (lf 3482023)) (node (node (lf 44531361898505) (lf 9371900864724097204300) (lf 44531361898505) (lf 44531361898505)) (node (lf 1053954476615417994) (lf 140751447654408) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 131407344877742) (lf 116561319460904)) (node (node (lf 88859811084653856798556166) (lf 1130537656284774412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134705007206597) (lf 140751447654422) (lf 134705007206597) (lf 134705007206597)) (lf 14093884496544902398014) (lf 14228676692)) (node (node (lf 64324987412501) (lf 1130534359494672422) (lf 64324987412501) (lf 64324987412501)) (node (lf 8523620447) (lf 9076734941847163109446) (lf 8523620447) (lf 8523620447)) (lf 3457321) (lf 1008893184392478750))) (node (node (node (lf 9740205152082650513412) (lf 13422362676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412670172896167502018) (lf 936825693675814920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781959) (lf 3408255)) (node (node (lf 3556941829) (lf 139654889193596) (lf 3556941829) (lf 3556941829)) (node (lf 130305886822541) (lf 140749300662284) (lf 130305886822541) (lf 130305886822541)) (lf 13724904574675183108148) (lf 112161125400628)) (node (node (lf 7181033515) (lf 1130538755930636302) (lf 7181033515) (lf 7181033515)) (node (lf 122060220809414) (lf 140749300858916) (lf 122060220809414) (lf 122060220809414)) (lf 3219847) (lf 17046683715)) (node (node (lf 1548459) (lf 138005085290612) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 9076897092324469669996) (lf 17248821471) (lf 17248821471)) (lf 3506497) (lf 138549069316126)))) (node (node (node (node (lf 1138821) (lf 15033172008) (lf 1138821) (lf 1138821)) (node (lf 499757) (lf 1044943975603830854) (lf 499757) (lf 499757)) (lf 1925315) (lf 3424599)) (node (node (lf 81000834017446539126980612) (lf 16912449590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57729796874311) (lf 1044925280483049480) (lf 57729796874311) (lf 57729796874311)) (lf 9224444023324234301610) (lf 1008895936393117712)) (node (node (lf 999903581552459918) (lf 138002668584968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 6510223433) (lf 9076861011850404134926) (lf 6510223433) (lf 6510223433)) (lf 140204310421719) (lf 123156241842240)) (node (node (lf 8707709974640019669132) (lf 17181925398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827019) (lf 1153030367398641702) (lf 1827019) (lf 1827019)) (lf 3408145) (lf 918813493921579024))) (node (node (node (lf 2483134469) (lf 138550008840236) (lf 2483134469) (lf 2483134469)) (node (lf 17114325167) (lf 1130538760359821392) (lf 17114325167) (lf 17114325167)) (lf 15906709733) (lf 3195235)) (node (node (lf 81604190059559036492267526) (lf 17046683712) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 128106595147973) (lf 17181310984) (lf 128106595147973) (lf 128106595147973)) (lf 9298226494919463764140) (lf 963877533244899358)) (node (node (lf 88255274378863047984037892) (lf 1130494775330652172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295916691) (lf 1044926379994693654) (lf 14295916691) (lf 14295916691)) (lf 2089211) (lf 954875284275494988)) (node (node (lf 8781505959783715618958) (lf 140748495478820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8389369933) (lf 8560181070686570725444) (lf 8389369933) (lf 8389369933)) (lf 3490079) (lf 9372080975723843518480))) (node (node (node (lf 4764917767) (lf 8265096203806836424750) (lf 4764917767) (lf 4764917767)) (node (lf 1613893) (lf 140753327317100) (lf 1613893) (lf 1613893)) (lf 7449927751) (lf 3277175)) (node (node (lf 1225023080250834952) (lf 138552156323916) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 59928820162573) (lf 1108013059601661960) (lf 59928820162573) (lf 59928820162573)) (lf 7986913395) (lf 94568939159596)) (node (node (lf 126455515504802) (lf 1130494775464869902) (lf 126455515504802) (lf 126455515504802)) (node (lf 134154714497220) (lf 140753326931990) (lf 134154714497220) (lf 134154714497220)) (lf 9445881521099734106302) (lf 14362894422)) (node (node (lf 11363716799950764785684) (lf 140754334040102) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1040479) (lf 1153051260267364422) (lf 1040479) (lf 1040479)) (lf 3408175) (lf 954849988058808350))) (node (node (node (lf 1006739467) (lf 14227767348) (lf 1006739467) (lf 1006739467)) (node (lf 8412670172895966150788) (lf 747675606019325960) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731139051561) (lf 89620801413150)) (node (node (lf 47832446984211) (lf 85221680726024) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707854109071898132620) (lf 1153049057351761932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549861) (lf 1335348)) (node (node (lf 15772016811) (lf 11812429844) (lf 15772016811) (lf 15772016811)) (node (lf 6510272597) (lf 9076689887159191650340) (lf 6510272597) (lf 6510272597)) (lf 3326211) (lf 9371657637358869921808)) (node (node (lf 1564843) (lf 17181925552) (lf 1564843) (lf 1564843)) (lf 1153045214564942032) (lf 3195205) (lf 112155286732840)))) (node (node (node (node (lf 1204359) (lf 11543167020) (lf 1204359) (lf 1204359)) (node (lf 1564735) (lf 1071965573368102982) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 3342681)) (node (node (lf 774698310208405636) (lf 13422362688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 57729259986953) (lf 140748494503944) (lf 57729259986953) (lf 57729259986953)) (lf 13429788191944845393964) (lf 1134996725959720976)) (node (node (lf 15033680016) (lf 138004547862536) (lf 15033680016) (lf 15033680016)) (node (lf 12396644407632368042000) (lf 140753058463764) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023669) (lf 1597504)) (node (node (lf 61026049810447) (lf 138000521789476) (lf 61026049810447) (lf 61026049810447)) (node (lf 2056403) (lf 9076843010646034153510) (lf 2056403) (lf 2056403)) (lf 3162391) (lf 1143993478645547024))) (node (node (node (lf 4630814725) (lf 11677368366) (lf 4630814725) (lf 4630814725)) (node (lf 175926223028284) (lf 1071984265065775208) (lf 175926223028284) (lf 175926223028284)) (lf 16443613413) (lf 3342691)) (node (node (lf 711647915559436422) (lf 116561655005256) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 114362699792580) (lf 1062957271447273480) (lf 114362699792580) (lf 114362699792580)) (lf 69826438324271) (lf 1134996726899245086)) (node (node (lf 125355869642914) (lf 1130512367516958732) (lf 125355869642914) (lf 125355869642914)) (node (lf 1744981) (lf 1107976775717404694) (lf 1744981) (lf 1744981)) (lf 14020088513050675216444) (lf 13691805772)) (node (node (lf 11879694508) (lf 138000521805862) (lf 11879694508) (lf 11879694508)) (node (lf 15101305037) (lf 1153035866970128452) (lf 15101305037) (lf 15101305037)) (lf 3260709) (lf 1134993975837786142))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (node (lf 97926681115941660810297348) (lf 140754334629998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6912794663) (lf 3219847)) (node (node (lf 114910844559503) (lf 123159530176596) (lf 114910844559503) (lf 114910844559503)) (node (lf 114912724082885) (lf 140753326931976) (lf 114912724082885) (lf 114912724082885)) (lf 16577880243) (lf 918841537910636588)) (node (node (lf 22542605918217) (lf 936833944174329870) (lf 22542605918217) (lf 22542605918217)) (node (lf 7986667591) (lf 792724804888477732) (lf 7986667591) (lf 7986667591)) (lf 17249067261) (lf 15033172003)) (node (node (lf 11437512784544503578662) (lf 138001998282822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603743) (lf 1153049061915164752) (lf 17114603743) (lf 17114603743)) (lf 3424567) (lf 109961766567966))) (node (node (node (lf 11476787339) (lf 1144037459110920244) (lf 11476787339) (lf 11476787339)) (node (lf 127008023060679) (lf 129749619998728) (lf 127008023060679) (lf 127008023060679)) (lf 13282128667113555558440) (lf 774698305241579536)) (node (node (lf 1302683) (lf 10402054152) (lf 1302683) (lf 1302683)) (node (lf 7449747527) (lf 936826793187524622) (lf 7449747527) (lf 7449747527)) (lf 1135041812513980628) (lf 112155286855734)) (node (node (lf 59926403964941) (lf 138004279394324) (lf 59926403964941) (lf 59926403964941)) (node (lf 189121772027976) (lf 9002947946860493013028) (lf 189121772027976) (lf 189121772027976)) (lf 3482023) (lf 774698304234946576)) (node (node (lf 1400987) (lf 1130517868833275972) (lf 1400987) (lf 1400987)) (lf 843811) (lf 3162439) (lf 138546787123240)))) (node (node (node (node (lf 1335435) (lf 11543248940) (lf 1335435) (lf 1335435)) (node (lf 8523358271) (lf 140750776918086) (lf 8523358271) (lf 8523358271)) (lf 7047258181) (lf 3539291)) (node (node (lf 918828891447050372) (lf 13690830912) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7047028805) (lf 1044926379994693640) (lf 7047028805) (lf 7047028805)) (lf 130307900154029) (lf 89620801306654)) (node (node (lf 352291) (lf 135250333057032) (lf 352291) (lf 352291)) (node (lf 1008921229187940496) (lf 936838887815544854) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2105589) (lf 918844288233209928)) (node (node (lf 97318524477583) (lf 1044925283906158628) (lf 97318524477583) (lf 97318524477583)) (node (lf 9224371956932425629850) (lf 140750777352262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440925) (lf 112159850332176))) (node (node (node (lf 1105927) (lf 963865983540789294) (lf 1105927) (lf 1105927)) (node (lf 565315) (lf 1130538761970434152) (lf 565315) (lf 565315)) (lf 16443547813) (lf 3342697)) (node (node (lf 783713206178758790) (lf 138551887888456) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 127557309112516) (lf 140750776483848) (lf 127557309112516) (lf 127557309112516)) (lf 140203773485231) (lf 10939269160)) (node (node (lf 30239724216359) (lf 1062934733606715404) (lf 30239724216359) (lf 30239724216359)) (node (lf 7852433429) (lf 17181310998) (lf 7852433429) (lf 7852433429)) (lf 9445872513900345131196) (lf 1008922875703066708)) (node (node (lf 3691421747) (lf 1044926383417786406) (lf 3691421747) (lf 3691421747)) (node (lf 16980353229) (lf 9076861041537218084932) (lf 16980353229) (lf 16980353229)) (lf 3211559) (lf 86865713987614))) (node (node (node (lf 40134926016521) (lf 112155286831156) (lf 40134926016521) (lf 40134926016521)) (node (lf 125908377215173) (lf 140754334695542) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3441021)) (node (node (lf 936845489248256140) (lf 138552827412566) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 114912724033677) (lf 140746883776524) (lf 114912724033677) (lf 114912724033677)) (lf 68727329415221) (lf 11678277678)) (node (node (lf 1333088032240467976) (lf 1062934733740933134) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 103367511432038389123694614) (lf 9002758795676143108132) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304291885280) (lf 1135030262339436640)) (node (node (lf 1007679) (lf 138004279984232) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 9076861061328427384936) (lf 17114587295) (lf 17114587295)) (lf 3375425) (lf 116558836432926))) (node (node (node (lf 3020005387) (lf 116553870213174) (lf 3020005387) (lf 3020005387)) (node (lf 963880284776317062) (lf 108856348950536) (lf 963880284776317062) (lf 963880284776317062)) (lf 128108541542600) (lf 89619861864464)) (node (node (lf 156136825651220) (lf 91269867290632) (lf 156136825651220) (lf 156136825651220)) (node (lf 12322920488879407054918) (lf 8560027918612425900046) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 69826975031351) (lf 139648916504630)) (node (node (lf 130304007577765) (lf 90170355646486) (lf 130304007577765) (lf 130304007577765)) (node (lf 680011) (lf 9003056033251550101540) (lf 680011) (lf 680011)) (lf 3178761) (lf 9371720687753653223440)) (node (node (lf 1548349) (lf 1130534361507938372) (lf 1548349) (lf 1548349)) (lf 1925349) (lf 3391821) (lf 963880277192015912))))) (node (node (node (node (node (lf 548871) (lf 13690830888) (lf 548871) (lf 548871)) (node (lf 4094074925) (lf 140754334285892) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 3539279)) (node (node (lf 42334217707533) (lf 14227767350) (lf 42334217707533) (lf 42334217707533)) (node (lf 4899528773) (lf 17180049416) (lf 4899528773) (lf 4899528773)) (lf 15906726059) (lf 954842291477438480)) (node (node (lf 1288081172555022350) (lf 108862053597192) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1712209) (lf 8560226076996030562318) (lf 1712209) (lf 1712209)) (lf 17114783975) (lf 116559171977280)) (node (node (lf 8707709976289488486564) (lf 138004279394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2056413) (lf 140749300875302) (lf 2056413) (lf 2056413)) (lf 3178765) (lf 79169132609552))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 8523341871) (lf 1130533262801600592) (lf 8523341871) (lf 8523341871)) (lf 7852564549) (lf 3514795)) (node (node (lf 3154255887) (lf 14362001472) (lf 3154255887) (lf 3154255887)) (node (lf 57729796874249) (lf 107763951239176) (lf 57729796874249) (lf 57729796874249)) (lf 1135037413930598604) (lf 918823944785068062)) (node (node (lf 1466531) (lf 698136016963354636) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 882796790993436694) (lf 5839167571) (lf 5839167571)) (lf 1024123) (lf 1135017065582231619)) (node (node (lf 7010555477762724118670) (lf 1130537657895387172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6241820749) (lf 1108015262517346412) (lf 6241820749) (lf 6241820749)) (lf 3408159) (lf 123154966773776))) (node (node (node (lf 1543626759) (lf 109962840309806) (lf 1543626759) (lf 1543626759)) (node (lf 1630403) (lf 1130534364192292972) (lf 1630403) (lf 1630403)) (lf 7047274567) (lf 3228021)) (node (node (lf 44531361882121) (lf 8265105227498765598796) (lf 44531361882121) (lf 44531361882121)) (node (lf 1679437) (lf 1062977062656868360) (lf 1679437) (lf 1679437)) (lf 139654017663150) (lf 1335336)) (node (node (lf 88859811120682653817520134) (lf 1130538755796418572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1098999269653364932) (lf 1062977062656868374) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14093884496544365527102) (lf 1135023665269669972)) (node (node (lf 64324987297813) (lf 1130537658029604902) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338079) (lf 1153035867104346182) (lf 6510338079) (lf 6510338079)) (lf 3244331) (lf 10603642910))) (node (node (node (lf 9740205152083120300038) (lf 1144024264971190324) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7822338331541218279556) (lf 1044912086343319560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781927) (lf 3441023)) (node (node (lf 5704687637) (lf 129752774959212) (lf 5704687637) (lf 5704687637)) (node (lf 8707854109071898132676) (lf 8560226075896518934540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980549875) (lf 116559171977268)) (node (node (lf 90068884478223274941366282) (lf 140747891392526) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135254830145746) (lf 7674728330355460833316) (lf 135254830145746) (lf 135254830145746)) (lf 3227907) (lf 711647910256951312)) (node (node (lf 1548443) (lf 135251742646390) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 1153056760375722092) (lf 15101305041) (lf 15101305041)) (lf 3522881) (lf 139648580960286)))) (node (node (node (node (lf 1335429) (lf 94562295382060) (lf 1335429) (lf 1335429)) (node (lf 1024061) (lf 1130531063107223622) (lf 1024061) (lf 1024061)) (lf 1925283) (lf 3178841)) (node (node (lf 112711552835723) (lf 17046683702) (lf 112711552835723) (lf 112711552835723)) (node (lf 44535120453641) (lf 1062939679260966920) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 10939924496)) (node (node (lf 1302673) (lf 127553751547912) (lf 1302673) (lf 1302673)) (node (lf 5436416017) (lf 17180049428) (lf 5436416017) (lf 5436416017)) (lf 140204310323415) (lf 524323)) (node (node (lf 8707709976289488437388) (lf 747687708499165220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2056415) (lf 8560226090190170095654) (lf 2056415) (lf 2056415)) (lf 3457297) (lf 954842291477413904))) (node (node (node (lf 4630618117) (lf 139649520484396) (lf 4630618117) (lf 4630618117)) (node (lf 17114325151) (lf 140751448006736) (lf 17114325151) (lf 17114325151)) (lf 16443580645) (lf 3228003)) (node (node (lf 96217938911371) (lf 1144052852273938496) (lf 96217938911371) (lf 96217938911371)) (node (lf 128107132035271) (lf 891820483057057800) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413527748780) (lf 10940039198)) (node (node (lf 88255274414891845003001860) (lf 96767426265100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16309215443) (lf 1062940778772611094) (lf 16309215443) (lf 16309215443)) (lf 2056435) (lf 963882483530252364)) (node (node (lf 8781505959233624260750) (lf 140748495216676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761933) (lf 1153030369411907652) (lf 761933) (lf 761933)) (lf 3522847) (lf 86865713889310))) (node (node (node (lf 4765048839) (lf 116559910174766) (lf 4765048839) (lf 4765048839)) (node (lf 97926681115943860034904130) (lf 140753327054956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7449927719) (lf 3342711)) (node (node (lf 97316511015053) (lf 139651667968076) (lf 97316511015053) (lf 97316511015053)) (node (lf 59928551661581) (lf 140753058463752) (lf 59928551661581) (lf 59928551661581)) (lf 7986896947) (lf 94568939257900)) (node (node (lf 1035923583015338118) (lf 138000521609230) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1098999269653364932) (lf 140753461166102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445881521099733975230) (lf 1135024762163740739)) (node (node (lf 65424633258007) (lf 107763951951940) (lf 65424633258007) (lf 65424633258007)) (node (lf 778271) (lf 1153056757825585222) (lf 778271) (lf 778271)) (lf 3277107) (lf 1008893184392560670))) (node (node (node (lf 2885787659) (lf 1008923970718318644) (lf 2885787659) (lf 2885787659)) (node (lf 1630279) (lf 96766552817672) (lf 1630279) (lf 1630279)) (lf 1621353597059760200) (lf 10939293736)) (node (node (lf 47832447049751) (lf 137998238859272) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707854107422429315212) (lf 9076861010750892507148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549845) (lf 138549404860468)) (node (node (lf 8633859947400709554314) (lf 16845766676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510272585) (lf 8560226089090658467876) (lf 6510272585) (lf 6510272585)) (lf 3350935) (lf 900799095143464976)) (node (node (lf 1564827) (lf 891820488761327684) (lf 1564827) (lf 1564827)) (lf 876645) (lf 3227973) (lf 4295409704)))) (node (node (node (node (lf 1335431) (lf 900814488306450476) (lf 1335431) (lf 1335431)) (node (lf 4362592311) (lf 1130534361642156102) (lf 4362592311) (lf 4362592311)) (lf 1876069) (lf 3359067)) (node (node (lf 918813498284261508) (lf 1135017065582231616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 5436416069) (lf 96768163627016) (lf 5436416069) (lf 5436416069)) (lf 13429788191944442740780) (lf 1134986279256612880)) (node (node (lf 1335331) (lf 130852286480392) (lf 1335331) (lf 1335331)) (node (lf 123709085556937) (lf 1108015258624950292) (lf 123709085556937) (lf 123709085556937)) (lf 17249001705) (lf 138549404860480)) (node (node (lf 34637770711055) (lf 882795697320525860) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728667) (lf 1153049059096592422) (lf 1728667) (lf 1728667)) (lf 3277079) (lf 7527172381168909221904))) (node (node (node (lf 11074117765) (lf 1008901980485500974) (lf 11074117765) (lf 11074117765)) (node (lf 175926223028284) (lf 1130534363923857512) (lf 175926223028284) (lf 175926223028284)) (lf 15906676933) (lf 3178857)) (node (node (lf 783705509597364358) (lf 9371900862525073948744) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1044949476249747652) (lf 140750642249736) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8523735143) (lf 1135014319085289502)) (node (node (lf 1026915284114751620) (lf 936833944040112140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933397) (lf 140748628738070) (lf 5704933397) (lf 5704933397)) (lf 14020088513050138345532) (lf 1135019264605519939)) (node (node (lf 97318457409680) (lf 1130511269750145062) (lf 97318457409680) (lf 97318457409680)) (node (lf 16980386013) (lf 8707908145663846449220) (lf 16980386013) (lf 16980386013)) (lf 3309861) (lf 1144001175226744862))) (node (node (node (lf 22541129293831) (lf 138550143057966) (lf 22541129293831) (lf 22541129293831)) (node (lf 117111747322053) (lf 140753863925876) (lf 117111747322053) (lf 117111747322053)) (lf 16040927463) (lf 3375485)) (node (node (lf 11879456909) (lf 9371954912317672259668) (lf 11879456909) (lf 11879456909)) (node (lf 130305886871749) (lf 140753863868424) (lf 130305886871749) (lf 130305886871749)) (lf 16309182643) (lf 954857684640227372)) (node (node (lf 57727112241189) (lf 1130517865209397262) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839052823) (lf 7674593222366639472676) (lf 5839052823) (lf 5839052823)) (lf 141304359002337) (lf 15033720928)) (node (node (lf 11437512784544503578646) (lf 114361021718608) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321375) (lf 9076861048134287851600) (lf 15101321375) (lf 15101321375)) (lf 3359035) (lf 7822338308443889827870))) (node (node (node (lf 13624270987) (lf 16912449588) (lf 13624270987) (lf 13624270987)) (node (lf 118210990497927) (lf 17180033032) (lf 118210990497927) (lf 118210990497927)) (lf 1621353597059530792) (lf 783705504496336912)) (node (node (lf 1269907) (lf 16844505096) (lf 1269907) (lf 1269907)) (node (lf 5436399631) (lf 140747017994254) (lf 5436399631) (lf 5436399631)) (lf 2023543) (lf 116559171977270)) (node (node (lf 59926403915789) (lf 129752774836244) (lf 59926403915789) (lf 59926403915789)) (node (lf 189122443116616) (lf 9076734923155465437220) (lf 189122443116616) (lf 189122443116616)) (lf 3514795) (lf 774698305040252944)) (node (node (lf 2056363) (lf 1130531062973005892) (lf 2056363) (lf 2056363)) (lf 942147) (lf 3211591) (lf 139646432968744)))) (node (node (node (node (lf 7158066364012550996100) (lf 109962706092076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228309039) (lf 140754334302278) (lf 4228309039) (lf 4228309039)) (lf 7047258149) (lf 3318163)) (node (node (lf 918828891648401540) (lf 1144026463994478656) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4899512329) (lf 1062940778772611080) (lf 4899512329) (lf 4899512329)) (lf 139104127590605) (lf 89620801388574)) (node (node (lf 417827) (lf 138005219033096) (lf 417827) (lf 417827)) (node (lf 114912656949392) (lf 1044925280483049494) (lf 114912656949392) (lf 114912656949392)) (lf 2007273) (lf 963880282359513160)) (node (node (lf 131403519221927) (lf 1130531060825522212) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510321749) (lf 1044949474571255888) (lf 6510321749) (lf 6510321749)) (lf 3473693) (lf 9371864802941729341456))) (node (node (node (lf 1006706695) (lf 1008901980485582894) (lf 1006706695) (lf 1006706695)) (node (lf 581699) (lf 140753058881640) (lf 581699) (lf 581699)) (lf 15369543845) (lf 3195245)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (node (lf 630859) (lf 1044949469739221000) (lf 630859) (lf 630859)) (lf 140203773452463) (lf 109955995164712)) (node (node (lf 30239321546759) (lf 1130533258238197772) (lf 30239321546759) (lf 30239321546759)) (node (lf 64327135043605) (lf 1062957271447273494) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345000124) (lf 14227767331)) (node (node (lf 92487031301390908245950482) (lf 1130531060959739942) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1826911) (lf 1153055658179723332) (lf 1826911) (lf 1826911)) (lf 3260711) (lf 1008893184392462366))) (node (node (node (lf 9740061023700435124228) (lf 116553870213172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 117111478853765) (lf 738667307118723080) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 3506557)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (node (lf 130306155323533) (lf 792723703766220812) (lf 130306155323533) (lf 130306155323533)) (lf 68727329300533) (lf 1135002771930857507)) (node (node (lf 1333122667058085924) (lf 1071941932995690510) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 135804116164807) (lf 1153012775078117412) (lf 135804116164807) (lf 135804116164807)) (lf 3162371) (lf 16912769148)) (node (node (lf 11585104751533025017898) (lf 129754184507500) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843297) (lf 1153055660595642472) (lf 1843297) (lf 1843297)) (lf 3408193) (lf 117658348077086))) (node (node (node (lf 5167489035) (lf 524342) (lf 5167489035) (lf 5167489035)) (node (lf 1035937878814244998) (lf 114354578178056) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449976939) (lf 79169334018064)) (node (node (lf 156136825651212) (lf 137999849668616) (lf 156136825651212) (lf 156136825651212)) (node (lf 12322848423588385046542) (lf 8560036925811680657422) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 13798732086116386390102) (lf 109962102112320)) (node (node (lf 130304812916909) (lf 137999849668630) (lf 130304812916909) (lf 130304812916909)) (node (lf 12765696389844770111562) (lf 9076843009546522525732) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3211529) (lf 95667175669776)) (node (node (lf 4362575925) (lf 1130537660042870852) (lf 4362575925) (lf 4362575925)) (lf 1876163) (lf 3457357) (lf 13422362664))))))
set_option maxRecDepth 524288 in
private def p18566 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31b60c08c6c84ab08f412a4cc18236051a2fcc0c100c5026605f8b6116de02642fc4cbf81a202e265ec02500c932ee1ab82729973014c1414cab88ce0542635c055187130ae635858486c30d846554b7987720d2a2b7c3c50add18fe32a863e8b17194c2c545d78cc6175c0ef45c3867a0dd21fac02501be01842be86530b2a16142ed85fb0afe19542b1823f04e603c41fa80a90011102e20584c48a7314e45bc4351824630aa038c50100e2170a1a6c34d07060d42135c24504d532de1fe84c4995b091401c8cac8bdb17b419d86550c220dda65ac47f0925166e23f859a81e7037c0794cb380822c7262cc19d18b132c62038409003d32be2f686550afe0192656c2e504d10b8e17182d9073932ae1af839c992b32540324ca98a061052651c04508a12dbe6518b6e8c5b0ab423e40718bb6193a034c6550c5a0fe2033c071019e02da000c067000201a2653c483098932960918150994714845bc4ca19816169a64fc02906d5327608d845303a2051a5b9c19d16e60bec57d4c99823611540a34451847e11441aa82728bf32a2c64c815900ba2d5c02a8b6b088e08fc58e803d06ae09cc2fc861f193718ec2374c99855200f464c805516ae112458880251925326664a8b6b088e08fc01e80650b0a176c2fd827306ae2c7264bc57d00c932560128b1099270194648c5850bb618f42394c8f871a0b9a04cc00b002610645b8841d03022d9c1728098991b106423a4c8b85f62dca1b5c23d084e0ce412a436986d20e2c1b54c3d80aa30f2644c32906cd321e19d82548b6309142d84c8583a231ea641c45106b609ca638cc71008a320631d806518ff187c2c14c7d808e01b40044c7b823631da63ccc6300c931de224804b028d09ee123827a98eb16fc2cbc6430b2d09fe029827e98e716b40844c2b80aa30aa257c3db06cd04ce0908037026512ae25783fd095531c6223847498df01c404a4c6d886e0b942574c6b8bb618f2096c119005a05dc096466780e202620ebc1d70cce175632885d498d303e404b4c6786561362632c0170829318e263857c8b67018c2d986550afd3186263863698bf17d4329857c98af005462b428d854e0a3448444d3882a14bc269839c98bb08641194c51847a094a623c6530be930d608c812c984308f420e829904a52cee20e829d08e92ce61ed810c813f0f7411785508137026c006809e966b0ee412b82e896670894055810a88ef086423b4b3189e613ac20a4b2f840a0e8c1e08b2b87c22c9e11b8b258c4a189c2f24af58a560eec277854295e70cf407e4541877a1502268c52b0a7e150426884350829159600485650ac52bc629685030a9e0e2c26c456f87c2151c2a4c6610c410166218826480af107c096400580820014022804316522ce401f8af3033a02fc0dc4005818e0104021803f007a001459d8b2b15ea054a002c05700b20104021803f007a31745928af118922cb40028b3108c2068405d8c45098a0aac2418b27165e0b3c6108b350a922cda002c04318ba010401e8c49165a015c02c80bf0ade2c9c1558c51188a2cbc2328005166a1334599851d166d15be0208043164a015c02c80bf186a15bc1678b19188e2cba0a7c123029d31762348123007a05421a2c3eb02290d0e1a183450739316e1ef811498b3048c22e814e98af006c05a4bf587720bb223bc205046d00162218007000a11fc20c83f917ea11da2a9c52d0aa5315612281210076007a629c3290739314616d831e92bf25844af839c989f10fc01d8268989b1844625c6550b65312615785b988b631122b7c443083a00140008c3508ea021c31e812d0ade16e2623c17d0375184e321861280ef01dc05a427d848e09f257acaf5033a2caa622c24704fd30fe05f8114987b091c61f45a5987a16920d5c4b10355310e17f86698aea16aa302c6690c09310624184c0984311146104c3f88d209fa61ec6630c4118061dc83488af70f0c1d282ff0af6180261dc4650507091c141460d8c1a0f8261cc24708d20a0a0a9c12308d2054a61bc3b5062e0ba261ac443184130ce33186008b27190c2c946418c961902618c3b505d130be2958540985b19542f64c2b88d20542614c6410c9617ba613cc0b0c4515d62ba86048af715ec612c62107c1183632c86228ae715cc3064c238bda19543084bf38ba619442ce459b87f22fcc2f545718ae2166c07e454d8a5a1532610c007000210741298c1f88ea30762f686550c71306e07a80f90169306624184a88cbb174c328865c982f0fec1fe84c0982b163432f4c13824a049c0fd4c1182d2062a607c52b042212942a145bb8a4e16ea064c5750b1e0322606c5df1817196c2cd45918c5608ca2bbc5770b2117462ef865b0ba13026124824b0739301e26d834a980b02941e78bfe98070ec407e462b8cb2177a2ddc3b10a6916c621d826a899316c4263c6530b7502ee2638403099102e605c80130175179e2ee82328af315e42f345618ac218ac1fc46698c8a19a2600c3290695196632d865897ff086c5fec23717f7042c5fcc5dd17ef198c2d2466b821616b633586270b591986331866097eb18dc5f9c6530c552fc611b8bef8cc2198c2ee45a1840608dc04185e501fe16362bb85a08477020c07f80c90b36196c2c6423987860f820ecc23b03b208e25f6c3a5040603f25f5c3c7043604225f4c2c105cd) (ReplayFast.packedGroup 6 0x2f8c56983fb08662e0c01381a5179632ec0d98b98997701546524cad95a60a6c64c8c7988622ef263acc7918ea2e6263cc14b17c62b4c0d9c043089e31dc58680cf0366064463c814498ef113c02180c50332018c2c4cc630289069617a8be282972f8c569814b001631dc5ee8589034a2bbc01b8b8302aa2e64643c45d194906965d38c7717ba00840058ad3190e2e640aa844f170600ec5de8b17034a32b45e54cb38a3e2f92656cad302aa2e0c01d8bbd0042147c5f2836b0bd632ae6238b7316950696569845b034a031c0608bd7161a322e157827e834b2b4c02180610afe30b46248bd705960692643cafb161a0bec6438bca98ef002c0068ad302b22e645d38c7717960bd417d8bd7161a067406a80b698ef2b4c0ac8c8b1731052e5f18ad318ee2bbc0a5858917ba056414a8b9906a22f2a2c4c5891706328e2198c99850a2b4c1498c8d9796320e22d847c8b132b4c142815b02aa2f745cc8589179601542dc458985262b4a0a9cca507f604e20a5cad30046052c5e58153161a00fc06080610afe16246418bdd02b20d445cc4c8b88d23292641cad3018201b46418b8302aa2e6402a8c8785f231245eb4c8388b62b4c0118433026e05c404682c719062ef41658bd7055e11f2641c2ad04d1054e569815319062f725f3c52117cd054e0298ad302b22e645d3819d02a5052e56982fb161a321c5ee815917322e9c028819d0295321e5698c83974e2bec5cc8155170631f6219813898ef2b4c6388b8302aa2e645d3815b17ba31d622e8ca517c62bec58680550b6931c65d3817b0265317e62f806098db0b2c3fc4c1f983e3142633c43d027131661c08366989f10cc09b425586760952607c357051609ca5bbc43f026d2dd60bd813687eb037c036802b047e0fd45b945b585f62f2a2c9c5930b690bc6224815902890bae021815919790946175838505e106960198250829f06940a7465b86ae196a5b9c04d19752c6e27384148a030d642804073891601cc0b746538ca62c6a5b8cc1d08dd2dbe1648c2096db0cec1ba4251867609425b5c41b08dd2d9e20c846e96c3118414145ed8bda160a590c3b306912bce1da82e68c5f00bc317499b884e0952331c43104d1196e1aa8b208cab0d241c982e88ca70d5c1ac8b6c8ca318242f7464d88ae11f2325c3dd021919164cc899b0739190e1658c508c6b10b423e46338c6210740198639185a0952318c41d08e518be1658c208c4f115c23e8559182d18960cf814f88c6053a0e1c4690385187e1d28af28c3b0a54638423b841a08ea043c23d010d17d612285f48bd308fc64140578232015a098c119026104be08c812e849f08f41274251847a09420a4c11b0291050e08d814284e708fc1394145823605122a2c5290a8914d629385348a6f149c29b45478a52151a2c1c29d0b0516be2f485ae8b4717a42d145c98c4e17222edc6270c4915b62ed856c8b0b176c2c2456b8c3e15aa2ffc6450bfd171632285c48b1f19142c745d38ca2174a2e3c65b0b8d077e32d81de8bfb196c2fe45cf8cc6173a0dfc643037d186e321864c8ad3192c2b446098c9618222c4c6550b11157e329855e87f318d41fc46198c660fe230bc63107f1176631783f886ff18741bf45cf8c2e0dfa2e4c61b06fd171e30c837e83bf17640ef41bf8b9e06fa0b3c5c902cd15a62e38166801315a400445678ace00222afc55f001115ae2b580088adb15b40044b5788c209ea59cc04f19312cce1498ca284ff091c13f4b1d8a5e319a096c42502592c4607a8b388a8314ac2a04551879e2cca02cc24500b1136629784d882df04940b7454b8a5a152a2a7c52d0a9d14fe2968550829b048c0a642c584920b1209cc121027104d60908134826f048409b414b8246052a133c24504cd09b6122826c891b14c4246453d8a5614fa29dc52b0a790a06295853a8387091c1404127824e070a199c24b0665043607a810c8a8714ac2a145bb841e16ea134c24504d10996122826495f7014462c409f8a5a027a570c05502a52a2e1228c4e8bef0ef460745f585ba09a229cc32906c5079614e8538831f13bc2ae41478892046c2338146831306240f2818e8b87012c08d80f318ea31da2cac29d18d9160e0198c6c8ac711846224253886e32b2043c02f010e094a29cc03316763074636446798c211d21fac5650bed01ae5458cb300d5026615e8c4480d701ac5458b6f02b22d5c1a8809882a3048c233814c81332c745888b6f15162dac035815916ae048c5b0815100a22bec04c8b7708ce05340cf8c8a81332dbc545806b02b22d5c0288afb052a0d6c1fa80c101322b820a8ca8b16de2dac035815916ae048c5b081510296118c5b940f1824632aa035ca8b16de0aa45458c8716ae010c5888b1d16c22a2c66285f5190e2d5c5b7844919862d9c65e85850bb618f423a83530c2a170c5ba8c8d16e214e4570811b0b06187c2e0814503220fc42be86530b2a15fc32a8563004a037c00480f118fa01ac0818afb00a6325606880b2990f0d442fa4c6d847a107464345f5998a0d4c5458b6f16d608fc223804504e617d4329857d192914e629c8c6c998b2c746628b57151601046638c94999330341184cc796de11242c285830bb6187c31e85c108ea321420d8b770a2a2dd2662cb6f08d60d445b582bb06ae1ff265dc23f1975330e0148c811675)) (q (ReplayFast.packedGroup 6 0x91412389d305720d5c390402d925e240401189db03ea079c0908117024606144c989b302ae0bac35d866f00f90006497821f13b604b401089d7130207d407b81e7072203e4656801f0242045c0918185132626cc0168157009624044b680010d7619bc06f807d8afe01f42b24021843e276c4978391072e32f44d980f113ce26041b38021050a0a440e189d280430d640108901196203dc07c815b132631544e7896d0b2a308c5b640219962008465949d7850a0a7415189cf13ae10dc6434cbd997a0aa44804cbd997a1124658892f08ea0086010863b18fe00044804cbd82b22402659c44508e9317e62f85e89963107420f89cf0076264a643c2db04d127ae07b80f91961208662f8b328da713bc1a5421f8a4227aa096c6d313be24bc41089cf120204b41428293055232ca096c9010076264c010812d02b605544ed8c87136504b610f812c904324bc4ef86d30042108c410890112da0a7c2ca85f30b0a020c0308041130132ce65989da90430e241cd824d05de24bc4ef82cf03ce07d40c58820997701140638060904325b41268389072e2082659c5b913a520861a4833b10410a8616782a118a12d2e02080f28da7079c0fa818b073603dc1c480f913be24bc659899302ee1b4c17682ef048a007c09189b30812100435d81571696276a369c99302ee03dc07c86d3059e273c122801f024626cc48081550d7532ce0f381f5031603dc07c813702420ffc00f46d5843608d2369c0f701f21b4c36a801e995f022c07f4cad8496091c1b24cab886e10d41a345e1874608ca0e9c21703a608d42eac5d50bc1328e298848989120e7264cc3c50a520e942e34c97857a0ad422d828299270c441e18c91874a2d6c5bdcc2707c10e361c9838d06cd2d6e106808301fd2a3e5478b7b02b22d6a646c22d035b14241ec854e835306b40f681a899170f542ac8c79845a14fa63acbef0a8931c611483d10a8d31b621c8136835702840d54be78446151232ec4e10cb92f962b5861897c708742a24bdd8416138429a4bcb89de2e625dec5910a6908ce119862b0a6d2eee1a58ba787260bb25ccc2110ab60edc29e42d1857e0b4232ec20b0cba14d25c2c43b04d12e0e0aa8b8496530ca41b246698122062a181c66906052c5e114866b0a892c36232827a95df12ec2a3465d8cba0732302c5470c0a0c0a569c329068d2a6627e85448b3f167c169410181ce040253ecc170c99167e2ff859e8c5b10cc09a45cd8b1e16aa026c5cd0c5a013c0268a7a8c5b173454c804b14f917360208043008a2ca22dbc4310c5910be21784311775058e20f80270afe15f462584c700ae04bc178820702c6066a10fc5b718fe000600080648337112402182f1198206f410f81df0b9a066a4cdc3d50a9d1dc602985628b9710cc23e4197867e266a0a7c051029d05e620f8027089200fc2bf857d1896131c02b812f05e233040de82070326065c2eb85cb02f1102e202840a8b2b009414f8254882f2c5c5f38bdd000a2e6456982a905d600942bf8c2d0b2a2ef420b8be717ba00145cc8ad305520bac63f863b089216d60ac8474882f105c20f85b51705164e21f8b0c891700e41334005800a2e9a0d2c43f007609b20a5c447052a009c20f8592810f122c0b7403d804e0192002c005033e118c0a6400597c6052c0438bdd034a00145c1803d083e110c239403d834a00f4577814b15a618ec63f800115a6052c01e8aef034a1dc22fcc023007e17e2002c00517962ef45ebc43f0b6900160d2803d15de052c5698bd7000300140004bd7834a2b4c01e8aef0046052c0324bcb8afe30b40d28ad3007a2bbc011808717ba107412a8b16961b00ec1354771804632022fac0230886031c2c9cc9100c506960438bdd05522b4a01ec08717ba2b4c1548ba715a6069401f8b0d00862e6401e844d833a019a0d2c08717ba31c45c1841f034a2f8c221814b19262b4a213c19905e1021e0438ba6836710c415880390be906965698025162d03a622d8c8a810f052c074808717ae11340d2843117c60bd464641a597ae2bbc5698bbd04a20a6c636408795a6069456980e915de008c2c9814b010e2ef42188b4b0882116c63c8bca810f2b4c0748aef0046164c0a58caf084e2e0c215844d15a603a457780230b26052c1b581b317ca15fc2178c4b08fa30d422d80870ee22f2a226c427170631d42268bd698eb0a1456980e915de008c2c9814b17c6031c031857f185a190c63a8bbc8c8710ac321444d850a1132213cad301d22bbc011814b1946109c220845b1796164c63c8ad2884f10cc23e842717ae328c226cad301d22bbc011859302962f8c1578bcb089a31e66558c968ee32f8c0a582fb161a03543b944278ee22ef46518ad301d22bbc01185930296031c16580630afe30b46288427196531d615682f517952d2e158847c8ee310cc2dac03b02711236160848c85130b2c068877083672b4c011806500be0a1414480c1179606cc586459395a6010c01f8b9915f62c320d2cc99053e31e2074cb17034a03640dd8b4b02f62e0c0b88ad3004a052c06f851f17ca10a419e81c7186a164c07441b380a616e20d2cbe3034a2e6422e8afb197616d458641a595a62f5c65681a502f62e0c01381710296010c0328ad3004e15fc6258c35085232ca0d2c1a518ea2b4c0108027026e2e0a0d2ccad0296) (ReplayFast.packedGroup 6 0xbc20a2c41d16e2327a0a1c461098105060e3812e826b002c622412d87be157207cc467028903c6277853c81b30364504829713dd0366143828b13e5035600c8c64817b1074628409d88c21312012c60d0a6d00060028025043e240404e807d000210e40058138813b276c0ad899280fb00dc0bc4025800a009406a807d09921484144407d8a36050406c80f9142a07d404e839b017a0e241c8839712be0a1406a84c900fa03c207cc625003207ca078c03f1282294c060882081b3146c1c8845d072e036402a814281b3148450d80bd01e1027607c8181025a036415a803905ca0272096c1810306026c01c82df056903c617d852112cd03562908920816700ec0964025800a009421c817d02690096139802511f2243c08c80b3017a23b406a80f10c4a245c06d82f9121503c61398025121e23e408c80b301aa02f402a80db120e23b417b890a81ab23d405e88ed008e035447a8391072e03c448e836706b21e92059c0bf029623b402880b2829702fc0a581810375052e05080bf0ef2249a06ac00b00aa060c483879711d2111c1fa88f0804b09cc14d802501aa0154506805108aa0bec1a2893681ab09cc14d8025133a009c0208391072e03c451d836701aa052c2be8061050a0a4c0e18a0c8297311c5998c3914190356139829b004a02fc05984550182031449d8a2103020b7c04d402582b609cc012800b0c4a24dc06a89cf1331035617a82fb00d6252c06a80b2804b01040ad82730b0625a401282450552048c1cd80f707220e241cb80f90296007c3228051088e11545b985fb0b0a018405f80c1030624aa2c1c15b04e6265c4b4815b07360e441c483970b060cec2f886130b2a26a4078815100aa01440cf864508aa0bec49b459585520dd41ac897c899305f4316418381f2060a144c9ad02aa272a139c28904e6243a22ac95902b6252a1a2c463033e329a14dc98502b625f2144c289137a05544ce428982b2056c4c7427391fa055c47c41f588ba18d2059c0f901ea06740594183830202520bcc439030604da079c04701e5058e2168c828277117c262412d82fa31b2076c26f0571035e22d85b6800b277c0028a2501b60d145264035899230d2002c913054a00d41228005127a00e4076814b1382244c09d812d12ba00fc06280d71342009c473806318ee05e45228a3108c216da0a5c0f701f2048c02a801e806b00d4076ca11025a0bdc4ae403581ae26844fc842b006a04b44ae80ed017e244c14d803f0276018c2bf8c2d0b2a25da09dc0d702962682076c30713f204b44ae80d71342001449e80ed02e2244c062829b007e04ec0a5c15502b627040a08a30827710ac01a85b3186904b606b89a1000a24f418380f901ea277c06780ed02e204ec029812d016627e40c881a1033a00d42158a451382113c48981550086052c61a413b93be001449e80cf01ea04ec0d080b88277284417a8a44825b001449e8039048a277c06780d7134203dc07c80f500a602cc00f89eb033a27042db8a3102ae1b1a076c39b071203e404d809500720b9a06bc005127a00dc07c89df02f6035c04a400580f200144ae866f01da17e44e040ed9226010c09d8023018e00144ae80ed146a277c096805314222624030857d188e17a428d8a4a825b00144ae80f901ea034405a40ed82c6244c063800512ba0c1c1cd838900f20bb407b80f901da04b462a828913f103b6011804300c615f462384c70afe046c1cd838900f20bb407a80531422262411f8455167209cc07780ed0f6201fc2b241639226008c063800511ce26840fa8a31054e056c20f86431382010c2fa816300c5190e002895d00f217e607c80f500a204b40ce8c94817b067405e41f5800a257403c81f513822bec028800083eb26842fc89f90cde07d403c81e7031a244c0aa86428cdf0a9448946439226010c2188023018e00144ae830707360e2403c82ed00c615f4623864304d219bc00580d10259190e1568a1108aa303c4c445f99226008c063800512ba0a6c32189df0be62bec2c289c1008602b60aa8062800b244c03c80ad000a000402a82f71421050622e8391072e01544d14005818602b40118391072e001452289b30281050e1b3828282830bec5084005807e0a940cf8ae102a226245088c5f000902b6011803f018601b44e0811b131202b451a8155134210cc4bb80df028215942bf814305f229120a0c23d17ae27e2056c2a50bf2318c03680c3007e27044c480230bf215fc2be8c7f185a02b431d8141198231ec2298a310a36105a0a0c14103a2105c28d8a310c5e27e45eb89a10b17107c23a414388ae11f41428060815b046c2c584c7028a050c05683f301d6157a5b6c3d1021528d64e08159146116d620c85b4817b03e407a80510179279e1d8820f0a6d275e1d8853693a70ec411949cf87220e5c4d9c05508d2268e141895581e20d9a49bc9a302b628d2493c927126e0304061890a926f23a40628936924f23b449380c712a9260607a811492db1544497cbf70bcd1e5e14889068ef324841a2c0f5068907ce23181f28e4314241b1466f8f2e022c3bc44d989ce13620f9c123085a07cc1cb8483082a147c28d84d8829713240a2407d804e008c495404588ae1302016c04502950086122824705710006000821f13b604b401089d7130203dc07c890112da010406f802d003e))) (q (q (ReplayFast.packedGroup 6 0x30361d1839f11452fe65fc839a977b227c042879496ef0ef41734b1784061b52572cc0b0899298e21b826484db10dc13649d784362fea4dec205177923b61f085a5021513a62748a6289530eec57241c9843a086c3f1413b81ce07242e94139841e302c32c82df13ae01e45bb413386621352028c14b18c60baa010c0bf022a02fc099880d013e0bc422f8051045e06b44de81f30a36276c0908139097a02c4141813b004223b40fa413b817e12a209cc13b07fa04e4570c00d15c102d6006800b016926f609980bf037226f408a464b894213b429d4051845e014432544d589aa049a080c2090756040230ec3bb068d075e07781d68267238c4398133162e0a6c30e4b179152238430e821d03fe08dc58e83b11672177c46a8659077214d426d8c01162e222a30ec8a90c3a232a474c157157d04ce439880d017e20ac0418129037604ca243c48711d107360de81cc980b1414197836289a7119426945d58406301214dc211053507560de8217120217540ea4997932e239a601c21109ce14f25ffcbf912012fce10881fa97e32de45eec393170517e62fc8c0297070ee41778b8305d92eee21c84a6839b08240e685d28037006c00a80b6974714246444b8384ae0c8a5bbc48f03112dd626b8331024d28ee10e8a3a83a706f40e944a9864612a45d14b6d8a3a17da0e0c1c103f52d9658e854683572fdc33081aa96c707fc506461d841218745064b5b89de17da56dcadb0b75072e0de81ca96ab13dc1b44b398ba630541d44aad98162ab258ec20f17e103c61dd80f0839b039c0e64a6f94de177258dc3db19112c5e47183a711b52c0657d81f4937b26f404f4afb877a127c27682808a830ef42a0853d0932127c58d4aef88b61052572c4ef05012b8600580b695b7136c6004aad8bbe283254cc34b065a0cac0934075834601d20ebc22309fa075c1d3456d81c603942b64a978452239a544c4e9163904ce572813316c929be5fb8a4c8c0318041c98b3489e313c427487b08cbb12042b345f9838e16ea2e9c2090756039c07e45d18762039c32e41ab845206aa2cec2210bf107262ce85d30391072e11885d1039518ae3158230839b2fcc0e64a6389e21052529c03718cd025e00e800f012d284650885dc8f6312f43d8410987a208a40844a4d84522db2525c3b905de0e4c1a74a4584ea0aea0d4c4b1014206a245dc3290c03095c30044a9861e22ea21ac435095128ee5f885468cd731c411483d10cd528d621c84a894630ca41dc8257068d28965fb89a98442239a0e7c22307a20fd40e78108810f0ee4629407580ea021a4d0c9a1135203040628ae2942b0cc41ce416f82de07ea508c66107e9283610e8236930b089c4c2462b8c5616ea504c3b905cd27e648b859893df0e541c3834893b7276c5b18b831555276e4ed815902b62d52302c3cd0c09277e5568b8702aa2d924edca8902ae2a5a4e7c4630985272e10782889383083c6014567898a159a4dec1a103e526b604f85190aa5163603c858c9297083c1d8894a935329bc56d80c7160126865378a6301862aa24b3c9a1154925264b38921018225224d1c33307390f2e1e58229074e03bc639458d8b1a0b7a1d6c3ad059a14da0a8c15115c20da24d0ca9502ae2b3a2b8c3b91775125e27b83f4892b15c42ef43ef892e0fbc24a499d840618922a2c3cd0a89266610182190c49265e65082889327302426841ed83da06324c7c9170bb9119e10184669313080c1444985879a2bba4bec21b11cd25de1028c0492d30d441b4495f8bba2fdc473495d87060e4c177495984562c420d5cc7103562db24a5c537182a0b7a0b5c53102d607ea064c0c90b550d1602e830f0689250607783cb127b08c45fc81089277089408549378762083c49b80fc920f02c44834937982a16ea495cc290925249e05283cf17f924762ef81d8922f2fdc2a8491387f632da476c2b911da0aea483c0af003d240610b82368beb1d5c3ad84148aef0ee412b85f5068d0b0e2bb85e482df0b04161816e8f8b086c10b87c491fb00dc627405180a2329247ccc0d03b10416077810491eb177c478cc0b05bd09b601c826c91db096419048e980ea05ba473c0a5079e042a410c2f10276027a2a9c3dd045e154a3d8c4bf08291e5e1e5860c8ef305ac246466f842e1642321c5bb0c6b136c1a64625846a18762ef8c0b051118360528bfe8bf700dc5ba45f981de0f2c08445f587260b9a2f6c3b116b517a612b834c8bc306240c68169037115be294856e828b0aa40a245b5889216d22e6c2050bc116de14e85ec8b67110c5b34595883632ca0a0c429028115a61e88b1685d70aa4175402d82b600b2213c043084d09560198254837f047c0df4167823a059a262c11d0ad1113610684c487eb0f441fa43a784460e9a16fc20f05bd10be028844c885b10b421743a987522f722c1c29f193d065e0198196899300ec5bb41c380aa070a262c3af195d119e1d78235181a32ba22aca8b04a606121fac2290a890e9e1e48a9887370804118438987562d6a144c3af05110d1608585cd01950c0e2a4854485e30f74117854e85c30afc1d3837e85bf0ec407f429b894a1502144c08501fd087e1e7854f0a9608542588303021507d62838ca883e708bc325418385ae0b841ce41818052107430e4107879e310c0834179804e107c30e414b8086) (ReplayFast.packedGroup 6 0x111c14a841d16e224a20bdc17d13b100ce0b8812d01a601140278a23083a0a545138033145211fc150804501a605ea019c04501a600cc0bd893880670114069804f144600cc29881f703d214b403c818b139e26ec0ac890c809f034c1738433196e10cc022812d01a609bc14a85310a5e04845138181082a116422e8a2d009e069c49c88fd02f705ec4ec41a7884624a42f58c4708a1060602280d3144e0604514847f025a108c21982950022313c0b881a70bf60a8649c82cf125624a20d3c0450d8906062988457029f14b426040458a6214b41508045054204b40c082c90596034c173852d116a28cc49f814f182e17ea0a7c14f034d0ace0d080ba8303034c173826f052a06020d3c53103ee07c429684c10176118c0d3414f829e26d4019815912050a8617a80d3025a0b9c1508a3713c610cc45a8a4708460a542fd8943005e24a42f9858519762462150c12d05ea034c17388b5148e0b24137829508d6060615988b0825b034c17385310a560a844fb8433025a034c4fa8181054227dc21980d313ea0b9c298852f0242115c20a84a712660b3439a44a7854227dc21985f082fb14c4295843902fa12b2150c0d313ea00cc17a82f713fa25440a789b702b22412096c4a713f500ce14a87ff054200cc0698295024210cc09689f50a6214bc360841508ae0602096c4330a6214bc090812c8be317ec4e8418185ea27f2096c6cb19d100ce06982e7025a1fb4019818101a6147c1c38395069e28ac19f8808806704b40c0803301a60b9c14a8387072a17c421e834f0ff6111c3188a2b067e18ca318cb6f183a18c23fdca2314720b2419f88048be304b406982e70be21fb451145f1825a034c17385f10fdb0b2440345f1825a060401980d3052a1b142fd85f08d8b034c4ec45f18846111c2398639185a2dbc4948938825b034c17385310a5604b45dd8a26825b0604069826f052a14c4297812113de17c421e833b0ff61b1409645f1830227bc06982e704de0a543f6894f067e1fec15988b50be11fb6165880501ce1fb2318c4470c61253e524807d128924a60178cde916b14c42958bba8be310cc49f85fb13c10a86069826f0565060606982e704de0a544b98181056a1fe20c0c2c9059625e403e8928825b320c20a40d38a5e14ac0a288b5088e04b414a8cd501a60a8423a40d3872a0e1c1a388b5025a034c1378295030217c419c891a916b034c4fb812d04de0a544f78975067617c615c87fa825b14bc295814501a604b44fb8911052a28e419c85830be2184c65e8986825b111c14a812d120a05644db89d119da28d44fe89fb0b660a8631b8c4716e6260a096c52f0a5604b40a2c43d13de13d2096c145146a14ac296896f0b6e04b44f64145888e0a844f2814512050a8622382a11492051448a42a1872a0e1c1a380d304de0ae415088b5129e246a45ac29511690a861ca8387068e034c13782b9052a33b4150891b116b0ce445a42a1852a33cc52885b30c7230b415082fb128a10bc4b14cf3888e0512678c52b0a5a0fac2ae4ced8a6214b44e7c19f139d327e676891498fb28cc51a89dc929f05644e340d381a611e4090852f0a6210cc20a801118f90bbe5038c9f14b1034e069894f05de0c7a4a7c52113d9034e069894e99df12ec45f494f81b610cc326894e99db28d44814ce988f2105265bc5310a56129a177c399070e28d465b82ee85cf0e641c382e900fa0b9a66dccdb12120a945054cdb85260a2c486429599d22f5c66d428d851a243414a8a0a929f278c17d894e99d733ac14b8287141533ae4f8828b13e933a667582a919ce33a45eb89f699d733a45eb890499d30a74673829f1221339e090843315dd33960148b6e99c710e44f04c658a6214bc1238c6499c30a8c48640fb8b4603ea661c4490086330c4e84aef8a6214bc1238aee8ccf0b1c067c03702f6033c33342a1804610641504cdf859e314251ac5310a5628d266ec5310a5a050a51ac17d1469336e66d8905052627c266dc287053e242266cc5310a5a3362027c9bb009e282a66cc4610995093e21083390592093a66bc447089226e266ac41d083627fa0d2c593062e0692669c43b194912463d484910f3933462248474999f112407c4ccb84360f1c59544298bbe04c660586590c3e16ea018c031085204c2663ccc719962af2666cccd05260a945e34ccd958a0a2c55e4cb199622f1c14b8bae99970a7c5d74cc7850e0a4c55b4cb184de0a2c6584cc585820bb205cc111017102b601380ac899305ec2644cbd86ae0dd265bc17b11f932c65da8287178d31d66648bec879308741e48c7518510e161c98385068d32be1e98b28995b088c181c3c5060532a61dc8346991f0ed464783ec994b0ecc6004a6f94de0762580c55509520bc424c8b00994308b42a64c9588b609ea643cb251419320e23c82b2891b12642464c7b83fe08d23fbc20901f905e60ad81788c9708443254105844204120a0c0310281066e0ac819a804b0e8c01247ef840631ca3d7c7f70fde0f2c3d747d3841a03fa3e1c7c3074e1f4a639ccc901fd24ee051893a98db004c005809498cb11a420a426d85ca09b25c7c15b02aa2e3a631c2031655317e1c9838506950c0e18183e098ab0f145f14c53878a08745954c39964a076211dc3a5047530d610180fe985308145064c158b260942607c43104d5)) (q (ReplayFast.packedGroup 6 0x3643a6876301b60602150c1ff0742332a14ac2031995092e2aa829a84930814665417b86120f820a1c22f035904b6123824b0285033e10585910751026618983e08033168c170401182261a4c067809904920c5c1f58019002204b460d8948825b14ac09640118a560044634812c813302640bd8724849f0edc1ea855707d9033e04c80cf0ec5092604c872483f30f4c1f641f78a22027a04cc245048e02640f88521198d07c614982a9053e2eb20bec28705222aca06dc4ef048a092c30e409987fe101c142824701320a1c14e847d157502661228099154d02f61ec817c81330a1404c80bd01b60c8a0d3c29d157504b6124824b03e10366067812d017b02f4123824503ee069c06c83eb050e286a0fbc0bd048e091467583eb050e287a0d3c2470492091412581a7196207c61f383e3073902f61238249048a092c05e830719620fa41f28ceb01b20e72096c12d019e026604c8247048a0794557828b1561079614b82871571026614f8098828b07e44e54137823a047c0ef412d819e07941428323060e083c1d8810f0d66332c38a40cf828a033c3a2812d026e07920bec24704961c8209bc17d076208e40fb81f1028a09143118c0b0cb204dc16f85bb13ce01e426d848f14961d120fbc14503ee188c605865905be0b3c4f341f782fa0ec411c41f182fa0ec40f883e1077e07da0f8c145048a188c09b81f083ef091c12583e107820f1439787210e7105160be80bd076209140fb81450c4608e40f241f9810a167a0fbc74502fa0ec40fb83c307c2188c605865913820cf42dd41f782fa02f40f241f1828a1cb205ec1f107d60f9c05e41f1848a2ed44fa89f3034d05f60be872483cb103420383ff082217d20d3c3e507d230220cbc74d03030db43a2417d860e05ee12382450569051632c864282870f6c1b24137981619644e0833f0b7504b6122824b1641034e03c894a819f0ce419d8936817b09145018a0707c6302204cc247048a0a941498baa80bf030402f4067807e03141538062809f0d245c2834a808b083c4e9403785ee0bd44b0403385ea2752017cbd7006600bc6738045060e0af461e402f806e2744022802f052a013c0198ce7006e27746728c2d0c72051201bc02f0066339c0278045052a048403389f7137e00a421182c9023631442f580371472033c51b80bd089e0262067c2470a6214bc2968461182e105205ec95b05f228da04cc9f7084608f41838053017a28dc23f8561099a28f42328098817b068466c4067805e013c022830705ce0a54298852d083202f44db81590b6a019c31b8191098e034c16689330bf6033c1fd8951084e132c4fe40d38066339c022830705ce0a5409640bd808a00bc027830705ce0a541648ce5185a18e42da8037017900ce022830705ce00cc06981371425034e01989f101a6283c0228307009e0adc17382950a6214b41648ce50ff230b40ac863913aa26e44e785b3142d034e027803313e200a4022830705ce0a54298852f024210cc0698a1308460b2462885ef0c8218b40b88cb5142e115c20a82b50e39034e022830705ce22d2027c0d30066013a069c03301a6242209bc17d13a9034e022830705ce034c48a817d120502f64e38387072a0d1c05e40d381a6091c02282950a6214bc0908911123224142308415087a246c09b8b670c7230b41274137922211241a888fe825b0af43fc40d3808a0a5448889050886240c06988eb0c5e30b431c8b6681a7011448282950bf610f448d812d049d02f619c88c2809f339c4844045809e00cc0228a0f0a42287a022c04519ce013c6788a42809f00cc02780bd13e233744fe40bd809e02f406980331211034e298852d0286246205ec04f006602f450b80290066275467689b919ae05640198295006e034c50c40bd809e011466e8cf114a9019e0ac8043199d013e09b8443052a05ec31c8637185a131c0c08037009e019c482891b032e23ca033c037185a0a540338427136e271c0cb896a80cf00bc2588c2d017a00dc20c829503ca019c08d8159034e052a033c9b7129a24a40298067125902f620c829503ee07c40c881af029626dc4948029125a199c05e41e58832271c0f28191029507964ff89631252014c0338944834f0644616844308fe136c0d3851905dd069e6168419034e13343648068834f28044b2892900a6019c4a34181852a240c02789b502b2330a0bdc02f08320a5423741458b6a26d209bc443005e1064019829513e22dc414a8929126a294c50c819712e104b661686390b65013e1c78395136500be019802f142628d44ea402f99ce31f4298852d028600bc51a8a470886013c4fd81e512f1034e1b58c1d1675013e51a891502b20d444e1402f824200bc0278ce318c9013e4da8159193d00be4e8802f083a091c14a8531073207e41c783870242278421c84d3196627a2017c2950c7230b44f0807d126200bc05e82c711690116173804502f6289a022c033141601141a889ba808b00cc5058037145627d40228ce714460a542968973032e30b431c85b3025901166738a230892046c20e823d048e0a5429883990a5e07e41c783870242134c20a8a2d12e6118426681970b3628a201bc52f0a560512019c0d305ce01140bd8033009e24e401b813713b214b4067895705f604b660b8a28809f034c173812d008a013c511817b144e) (q (ReplayFast.packedGroup 6 0xe3e2778c00870f0e1c088869a870f156c08986e30cf2086c10183870d9a0a6c31286e4870f0444089869b0cf2086c4af839a86d70f645d1434f93ae07621a4c50f04710cfe22d8cb885f70c343cc42f789221dea0f2c1f103ca0bd60be8aae85a70ecc12b8c3707260d220b6c16d091903b615f830b0bfe15d416982ff049a03b2161ca97056716940cb42a786620d9a147c50f0a1a015a146c3c7127508ce102823284ab080c24a833a848f196456d40cd8586033211cc3d90a95081e2778ca483eb19646038534806b0f541db854f00ca14fa013c02702aa010c01a8cc083370084346417f82fe06ea0b2c2111806192c617849b00ad019622f8c2f090601920a7c05304f9017e241846100ad00fe01f802300bd052e10286d4802300445804147802213a2097c0110a8103e600887b081a3004427840ad8022241a034c01103e9019e0088b3080cb004426840578022105200fc011003d01266228403058900f61ec85090a9500de2bc8900806723044338b39116d00b60328cf100ca02b4016851d009100b60688065005a08e401b8033015a05040a38043005e015c668863b18fe146401e89aa80af02b4032802d047200dc01980d10282051c02b863919a1015e07c8067015a01940168239006e00cc06881470892046c625805700d103e60168033015a03440a086be80cf00b401980ad01a2050407c852d09f6200a02bc065005a08e401b8033015a03440a081470a5a200c224802f0a4a11d431b863b098e31fc0a584b502ca28a44d28027025e015c03382070335051e0a0802f0a5a26444e28119083e053c221858b000e18e428c89c9028e01a425988be828f133428e89c6828300bc0ac815b132103e606880ad0066019411c802d006e00bc07c89a5138a107c021814681f30344056803300ca00bc1238043028203e428c89aa848f02b40688033005a053c020897e829f00bc4c88027088632042c54141888600bc0218cc1098e18dc2ca80f90a3a269a07cc4431982131c31b858a81a302b40198065005a23fc01788fb02ae11242c58637098e146448f8c8511ed02b611c8911047227745118065005a00dc51b802f133e26fc0aa8033004e31dc4ad80d10a5614b43f8880110061dbc61480c711e900ce11c8032806f00dc4ee89d9054600dc4ee802f132a107c4da81570892147423a89e50c72312c0a0896e806f14b428e8519056600da024c02f083e106c4d340378a5a012466d80bb032200dc0568909121a0bdc4774049805e14c42968461098606440198037015a247c47d88ef11fe111420f804902ae03e2056c0ad083e009c0ad82470c6e053c263814b1375091e6688475088a27220a7c6370c76131c63f814b00ce2532056c02f1322269c4d58159029631842ca4037805e267c51189bf147a256c22980491222055406280ac806700cc51182a5122100ce1548ce0805b00b42318531029d00b611c8c3d005a288c51b82f5141d00b611c8033187a091c017802d00d6282c514803702b6243201bc52d100612ec17d87e9033a255a016c239006630f41238255005a10bc01b402d805e0bd44d289191286031c0164255805e0e641c783870a5a0e544848645142e056c40184bb05f21fa40ce8952806727644f1803300aa070c1c7839512a9091e61e828d144624441478a0e848b0ec43f740ad8b1202b211cc52100c90356677884680cb019450f80d5148625ec01789b10472281c215828704aa17ac62389251666146c52e42398022019450f80d514860914218851b14ba00bc4d885310a5e0e3c1ca836306aa08e438f841508ba27340aa8924848b1ffc11cc065143e0a4c49240d580ca287c1c783950522035452e836306aa1ff401782391361035601789b101aa08e60ad892481ab019450f8291088e00bc4d8841f0a2a11d452c8639189605044bd4065805e26c403280d51486055c12240d592f600bc4d88387072a116c28f8a59038e0354503834f067e21b206ac01112f600bc4d88a59038e14c42978387072a10c420a834b067a1b9a032c06514ba0e3c1ca80d5140e26341b38359038627340e88881053e249206ac06501aa11a422d8a5d148627344c6835903a2170c4bd40d580ca297401789b1071e0e5406a8a43083e08e46598637098e26341b38c850386273211cc0d514860aa449240d58a6214bc21880d51889019611c8925131a00bc4d880270552056c020806518fe18ec20f8cd1048b30f44e642398a36290a0cbc311047104b610d8203074a31ca06cc30d116102f61e3820704362caa008c0110eb602f406c40db930a16b42a840d981b2177438a833b04890366008875b0e2a036412382450cc2315427b8bf7025a2fac1b482a701b6065a153c3590ea104b61f4812d0e2a00443ad82450cc20a9c1b543e980221d6c09680d90d6e036c355836d0d59091638a80110eb60e9410183e9025a1ae4008875b0e2a091c12282b5060e332a1f4c72b0e2a04b435c80110eb60c34124412d81b21d8c06d812c87cf080c1d283e386222caa096c1110eb604b40cb43a987aa152a1b5c24716aa2f8a19dc20314190bbe1e2809885cf259c0aa815b172d0b861d283e0835706ac61242cf844e12ec05386048597088c2b742c984360e6a153c3c5078e1ae2064c0c902150a560ff8bff0b3909261d2829483030e8c12440bd817a) (ReplayFast.packedGroup 6 0x16644c48712881f103c2608712812b0ed404a440f879e103a260c3b10486090429383cf06fe052e2bc814a895b0f542ac83ec881f044c34b87190406183217fc3cf015608fc120830705fe181c2d7855086f30f6c59440a7814e02943dd402783a2009a056c0ad02190b3e2078379059d129e1778c2702e9125612082430b8d0096107802489230ee42dd865f0b1a19521a3c3b909de0e141a38a0906561264025441385b6298a207c227062212ec2b7440984322caa177c3a105dd10062fb855c87d305a40d7428f8ab20ea20eac4cd0a01003e00781d480bf003c02f4165801e0a3a032c00f00c9051e0078164806b003c01a4011801e0042097c00f15dd048e00781468243003c09740f9801e03e2068c00f01a102b600780ac80d3003c1f44067801e01a202bc00f00cd012e0078056803f003c00f403b8096327200ec03b18cd003e00e86c70242048c007852113b50076363800f00390b9e1aa8b9c824b07fc62941178a12154a041ca8f01062e440aa8ac68107056c0ab8a9e801f10042098409081e12440418711001e0f0c10183a505ce1b7410c8b2b024a0c2408b873085cf1c4400781b1024a086c1734125874a080c1e18495046e2cac39885df060e0c34605872301fe01e430081250e810b9e08786ae8107020c3ab82e70ebe1c441d183c3040a14740ec85e50852176c3a0817b07c21cc418685e90e450b9e20784090802104c24887110812100436382e7095a11f43af820507860e8c5958309094e1cc2256c2170df1129e1d18205046e26f421484db0bd21d0223bc98f08ed0e460f783910a7d045e0488116892b119c36c42e78246048402040eb94d205dc56a404185ce259c5af81591701003e020800f0ebd0106388800f092a0f7c09081d90bbe302c32c82df0b76279c03c84db091e1bb402081d718be2e0c19080eb00d5125620784090802104c248c0830be9123610c83a505a608da240c3a3032d04fe116813e801f003c347447584560682231c28911a1117e1de854288bb037c023855e88a30aac13f44478c82191a21ec21d078a2d92217c3d90a121554116854e8857039c12a4427964a0e6a0e5c1ff0395036618480d882fb0a4c0be41178422045a0fcc3b303f10e3e1dd838e854f0f6c15341c787662b4a018c1c70061108e24e8778883f00bc47d441b805e267a1f4c52b1325072e10b81ca83af08242fc41d587b20a3c2a740f18aaa03c201ac5570069074e10884a50cd106862958bf2833708740224193837a075a0c6c3af0fdd04962e986ec822f04940908116816f080c10d83c7049208dc0618bfa809b080c62940178406039c63a400f809a02fc29580170422003c4c08c12801f085400b8211024a0484007818d094a1c444ce8730812f080c63a400f802e02fc0078b6d012d003e05f800e803b048c09089de802f074c02680bf03360c440ea8c93017e064c0e98203074a048c00b8121003a314c36d809f03e602dc0d089df0d75074e0ea855503a6087410b86fc83a7074c02684090826100420785f487cf08741f341d5809a0fa20e9c1d3078a0f9c0ea43f984060f8a1f4c70d03ab324c36741d399261b6a0c9c04d187d05d61048288827f0f5429f4117894a0632075c68f06261cc2040c203075e03f2037c4df09ba0fe2020c203083e01043a386ef0ba6302c2ef841b0469010602086e70dc2085c1018429046d010659c804101021bdc59c86a90436149c1d282030246048448081bd07d201143f785dd0bbe03ac605865917da17e4072806f16bd02060908041167219c429383a50406048c08b810f0d0a1bdc10b8901037a01143f785a10bba177c040807b0bae302c32c86c309022fb42fc80e3027e2d7a037cbf70ce2045c354821b078e0fa408585d70096064c03681750cb9010659c86710a4e0e941018123022e048429086c30dee085c48081bd008a18ac3f785dd0bbe178c2eb842109ba302c32c85c502ea01bc2408bed0bf200ac071813f03aa074c0ae8b59008211145f2413f827a04fc2b3441f81061d743758b390e79106e10b86fa882b136c6524411840624ba0b9c5dd0bbe175c60581730fa510360ab88fe880f0814337853487d30f1c49e40dd840603720d4ca4d035231c206ec3c7074a08d43f785dd0bca01e45fb85db02160f84050830701b90e1e1e28546868b07641d282d38bca176c0cb420b8bba0e6a0bfca110675032e14c8c1e8107020c089804d0cf21a541c3867d0cf606f42e88685019617745fb859d0d12059e1e984068197082c36a404d82220d141f482050a4e10240918117002e103434d866d0d3a0ec40de82170ba208c435485dd0bbe178c2eb8c0b0b1e270416f85ed13960394071807900f605fc16986a3188a0c3c026856b0d3201740658233014e12040b3440d868a25dc1f4440787660ca4600851506cd0fa61a280830dde04440ff86b50df6086c1188a250bb90d1604187170dc6082c088869f0d7a1bcc0de82210ba21c1c05283cf11ce265c2d3870118160b7c03c82d3068a1bfa1c3c1110ce505fe08886a6812b0c5c1f6408382221abc08980830d1d003e007801d012a0a6c04b4083870e020c10d81ff124d020e089855b001e048400e867d04121af437982211352265c2d3870118160a6c1f480950d9e03c42548129010605fc56f43ff8cb6194a1f4c5d30e0d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c10d837e87e30fdc45383f1042e22221f8c7a5076221bc1028237137a08cc59c899d07e11056649882887ef229c3d283a307e730e40cb43f1918e177c26d88d3091e302c16f807917e10cee19d8cb4875b081411b83ad0bc90e161c2817a875b176c240438b870a0bba159c2b305190a062628280870b188c60589ca8483186c120437f846e17745fb836391ce1f7a1a4c49306771904140400380061172144c0030ad9002600180088503000c2ec424380061862120c0030c2d08fe001856a847b000c2b24239876a0c5c25641fd90a60f0c20441e798a6237a0b5c079170504360b5810d03b7006c09341cf86220b3a096ccb5088e139205bc0b70259063e330849683030a6c0c785f6828b083c62940c784362fe42a8406f889a309c0bd4069845214a45fb8661039e175a032c3d1045207fc11b85dd0cc2151c5fb8a4d05f20602007c003041208dc2ef8c0b076226f411982df138211fc036856d00dd001e232850c8007001c001800f045e130c11f8241021e2c440508691062215ea007c00f098614043a5400f801e01943b08069000603c400881fd0dea2404381406589860f0c26183a50486090406385cf03b605143118c0b07160a24032414589860e9400183e10626043c348406580ca000a063c00309860e94310838b07c20c4c032400f89860e9412182410a4e083c1b580c70e66003c1e085cf0b32188432b82df075a0f82007c00f0006043c34540c789860f0c107852709860e9412182410b9e1664310865705be0f842dd853700f20c1c26d848f0ae101a62f285db0bbe302c2ee800309860e94121824100d205143b085550286079c1e085cf07c2120c26584d1186a031c49141e7800615540a1873b0ba61ba20a2c5dd09860e941218241028901a62ee84c3074a090c120836b071601a40a2c5270786173a034c5e50bb6177c605800309860e9438c874f040630d41e0836f00f20f8439383070c021cdc1448065821e1a5a001c0030d61003e26183a506260512001c4c3078e0e941218241001e000c293820f06fe17242d1865f0b76187c3a1400f801e149c001c0030ec1003e00184c3078e0e9412182410b92197c00784db0b761d82007c003001e080c1078718801f0d34120824309860e941e385c90cbe000c007848f13ce019439b825716f21c9c194836f0e9d019626183a5078e1254311817a801f130c1d283c70482090c1bf85a301fe01e462f84950c460f8418385c90cbe000c5fa800f13ce05ec39b400f89860e941e3824104860dfc2d180ff092a188c1f082cd0e06090412184c3074a0f1c1bf85790da9000e20a800306520eec11e800707b20a04655800f0a7a13ac0328239069201a2032c06500be0d8a007c3d903c2079c29f8ca3001d0a061ec8329077614ac1408c2f09e607840f3800f091214fa11ec33b0aaa1d92003c33b0ec9000e0018385047a080c00343858006086c003423d8006001c6648003067615543a485d30de1001e19d84c08007130c1e383a500060904121837f0af22c5c389400389860f1c1d2823d047e076c5028a1d00060f8451786230556302c209859301fe293c4d78177000e084414d853b006b10ec132400789861b5c1b886d08007105401a80bf047e287411e8a050676130c003800307e60fc41fb874906e21ca41568923070a29021fbc35306760fdc003800307e6142452d84ff0c9e161449182a500c100d608180350229105626184150996130c20a84e909c6040c1d28035022a332c241c4830aaa248c05f800700060a940308c7f0c7608fc50e823d140a0fcc1f8846f1482116c156827a89d3138c26183c7074a090c120837f0af21b5426184150995138e26184150406132a241c33b09d2130a20ac4c3078e0cec1d28243048210541bf857907162c5c38d438b89de0eec2aa80f1095207841a6834b086e0e2c2a7853f0906019a20ac4c30e960dbc081833b0eca13bc19a8533006a0fdc003800307e2155452b811509c602fc324858500c2248a19dc4c30486090464c85df0a1e0cec26183c5074a090c1208c990c460f842d38665082a1a82287c10f09860e9412182411932188c28781970cfd143e2618243048232642ef833a8a1b0a0c02981f28a030db43a144858a161414025439184062502034c52d0a7e0e440f08069073a121461744f18942150a269c3190c010e16269806085d3095c18c838505d113a63a9836d0e91134e63f8c9a89a31a2c1b6868689971c2c1b68708881f103c2a344c3806a1d62260c5550e3512461178b10882b31c4207c2f9149900d601a8712828b08f4120814483bb07442e1413f8582012a01ac03503ba04fc01a81dd02221754352431b8cb210542dd41dd82221ac40ee84c2807300e42d842ff86b20fd20eec30f03b90bf613d827d07f6002c13441dd84360772127c46504fd077605284d2827f044c3404035822200d435840d384ae124426d8577070a123c0698b34806b00d4127867f027e0c1c18b8703079e029426981dd098104fe20784cb006a04fa127c0350996103c18d813f849e1c6a01ac40f047e0904268824f0aae0c1c18b831b09d2029434183cf05fe19dc116813f006a12c410882fd0cea2b9430144e98436134e11f8241079e310c08544d18eca132e26182290e26239c5fb85dd03b1130e08986908983090c12083af0b9e) (ReplayFast.packedGroup 6 0x21cc0c988db040224042ef8c0b0ba60e3c46a40098242002408f88ca82430484095c10f0fc1048641588550432082c48b885480cf155457d80f109de12a40f181e115e21264033804b0a9a115c291411f845a155457d811f0242078c09580f902da012a095c55509ce2bc208fc403097e079a044c1cd0ba627e441b40818012232a03fc203043625b2004c8a9021e047c00487e104060874233882b0362222c1e5890111b61774034c18f0351002608780bf0eaa1f8442a880d04060f4410e8529046e2ab42ee85df0bc610740408bf70cc2171403f80890212042c63883f501be011c00184b9096a06540cc823f001215f40ef8069099e090c0df812b02be0574236806083fb15540fe418586d2124c02f8c2e823f22a408f810f11c61f8444588e110e62ce411088d506d6236a08fc8a911c6047c08787e10702222c0d88169043608441018235031a08842ef807911b6302c608818507b2126c43981650ba6322446a43818fc2086c101896d10a907f61168483070231e42a784bd03f9047e087882b0fc2086c233411d823a047c2eb41f5841e07d2214c1b1182110761d78c3488232ec414f8abe85eb07c417a4401857a116c15a43bd8ab232321d6c509051d0e5e226881681f703ec305431d87862c9418e4395889a1dda1c8c79f192620921c5c32f09b106a63308bf712d206a207bc0f7003d090625d830d0add0756266824103a90de61e18c2706390dc6226881481170214045877c86470f0c18e42238622088a110c22107210ba61dc82e8863b0e840bd42fb86220bea167c311094507f62aa81fc80f7086c03d42cb804a027a0b9c20d02e5032e20e80ca854f086c49e4281841e10a212ac309061a2242127c309113900f62aa803c828b0e8c0a2422386121e3210fc51906d1061e5458455030d009e229802683af075c3dd418b872e087a098c1310b4d06160c584390309087e1ca8b7503f5075e0e787e6838b27e42e941a185520a745584133857e02ac10f412386121e7a07fc50b04ea0da203dc21d042e1f22012c07b0f22009407f807b074a30e41e1817b11761e7207fc3df022a048c198807b01fe0e943d080e704aa1eaa091c07b099603fe3c1807b804a0d140d0807b01fe0e940cb86210c462fdc605817511761f2c4d4887a81ff009403d832903420d1418883c3074a065c31086230cc230cc6058175117612bc27b813310f62f9c279407b83420d1403d83a5032e18843118bf71816174c09189a910f901ee1a281a107860c440b883a50412065c31086231866302c32c87f70ba613fc07f870500f604cc0a1804d11460b3c29a84dd09be071443e852904460b2c2eb84b3096e0a020d0c34510c1050e5b6829a8267124405085090aa60da4258826f060900961ef8025074a04cc3c58781061a0f0c1f086231816174c3c7865904120e3c3c981d70a6a091c26d83b9069a0c74545806a8267009417d83a50786049661c83e082471f342e987bc804b0f7c012811481772c6c2858122809b22942e9886280670f6c257824f06c9009618883df064600941948411028612bc1bc850b09c609fc4ac80ba804b0f7c1918311006600941988133024a0132099c1330535013602683711141013626182cf107100961d284eb092a13941e283e10c460dc460586590716228c274848f004900ce01983310622068414d8125009908ae0b48474834300cc198831107be0c8c092804d026717dc25283bd08020e345bb82ed012616c2092c3db01ea05a41158b11034204941b4813306c9049613f84050a160a9c093404d874a049402643318aaa050a019c31107be0c8c24a855d00660f6c1d68369180a0d9428580d507060e4c19882ed012602b466680ba875b0f7c19184950aba0f6c27880150016014c58880ad158a085405d805d075a0dc44054033874a0f7c19184950aba13041158b11016213c41b484f7199a00cc1e281970a922f8a278cc450b7210141fd850b09ea148a260c3df0aba0c441d280bb024b0dc42788125098113fe0ba87f701ce226a279c89f02ea218a278c869133220c2026c04d0985052e0a586288717226c1c588a289d3217c45182df03ae13a2275c89310b62ce444b44e5914a139443144e980d601e460a44e5967222ba268c4d10f45138e28d8bd505522b12208c36b0aba084420844d18f0a2ce43d644cb8f422ce43d440f781ee2852200c5090a221002262c21109da13c2261c8991092266445944c1918a22944cc8850892b142424a44a386121e72250c1ff081112761e388ec892f2ba456180c1161112561b485530ee207ca249c38318b10356251849d009502ee05d80d517b1122623c847b009502b611580ac890b0cbc1b344119636104457a441580920e72091c329024612141308ca88823128424d848486c708244cb40c9814a032204fc7a5114e027c3ef821b08220d8a04fc111013d07f6325806683cf019c650409f91b61e9404f88a706220e9410181e6813f1e940fe88a70912027c20a4489816e1f7a04fc37f0aaa192c04f844705e107f63d28311114e080c1d281fc890715543258147180603e42838ca088bb08741d285a0888f140c07c43f78942126c02540378c5207fc01b433b896e12cc19d428d841203fa04cc28d17ee18841e383a101310dfe1bf88dc87e3123c4ae437f87e21e9408888a7040a)) (q (ReplayFast.packedGroup 6 0x26e23388ce80eb22141bc837080cf086c233886a80cb007c1e38011074a0194033882d03ce052c164881e80cf019c1e44065803e0044032806700ea0dac46e81e711720e941e380a911b901d603a82950136079c446409b852a0dbc441406580ca028404d81e711762372054c14b05910286090809b813601d41d2830d0179019603a83a504360dbc05080650632033c03c87ee80cb22fc03288bc814304841b7809b872e22fa03ac3a5078e08fc1f0807510e222ec186886480eb0dbc43281e7024221da039c2a706b205fa00fc011000e1ee400f87d9089a302c31182d2803f0e941dc801f0fca079c3ea836f0fbe0ca40fa891c803f007c1c787de803f0dbc09087d480370894055830d0939005e2a8883c8023004400b800711421f4443081c51081004600b8007003e22841d280111816188c3e883c707a10046008801a803f005c00f88a080af2fdc33082ff0211007e00b83a5000e1f441e388610ba62ce42cc8c0b11562fdc311811f07c222b41148242802f015c00f8073002e209a039c057003e005c10d8bf9078e086c08580a917d6011c063873f040602fc1248097046e0c3407280e30512178c11e863d0b8a15fc2de8061101204a40b0815d08922dac0e58148802f086c00b401f9022007c436821b06da21c40638835085e0a0443b401f90da080c1d2801f10f1015e00387c1022e1f7200fc20118a5006e2e9880e8023113407e889b01ce2172003c011021e0b3c0038011021e026c00d83df064212ac0db8ba115c60bdc4d080a1010a08ec411401b80ea015c1b58011021e0b3c1ef8321003601d4003821300ae027c03980b1015e08bc29680f5192e26b412f825d0346007c0e080f8811702ec068855280e70f0400883a507c2188c314857906de302c0ec82de800f0044087805700ea0f7c19082cf000d006e0f98056800f0dac2aa809f05e2001c1c040118116004408783df00ea015c0398213045e14b407a81f300362b8463784d502de07ec2438b828117015c03a80ad07ba022c05dc0d103ed02b61dc855301a20d341a58261065603e2008c0750022015a045c3b906960d341968263015901ce2a98213045e14b407a818f081601cc0ed81f280e707ec0b780731705015e03a808b021e027c1ed8c8909ee015c17d83a5059e32b417a405780ea043c04580ba80670ca41ed83651912119407a852b010e0b0402b8a31195200cc0c18b1103c2117a05dc09f077203d41ed832906ca322405d853105820d820bac3e106de0c1c0df408b83e2043c16783c101160e9464883e10c46302c0ba81a71312208a0d3c819094e203a0bac3f102ea0e42045c1f1021e0b3c1e083a507c2188c60581a7040630d4629808b0f3d07c61e081f105f60f9c649881c85f7043c1a441f180ea043c1e083a506a61eac3c8821d18c60c1c0f882fa85eb1e24649881483bf0c443c1412189de048412b83190802127c1a3419784320f8a03ac075032e206c0878075032e324c3c7419780ea043c1a287a080eb077c0cb80750921062e10c8c7a822f23e42e94075845e0cc42848117042601d40c584ae83bf043c17a4197832e077c08787a1032f043c1cf83370712174c6058623032e1e421c4c7811926203a19bc10f0712087400b821d078a0e7c1fc83c5073e1dd41fa83e1040308741e2852904060e7c04b8237066e17742e7866104010fd610e8426871323e41c443f18f0a324c40943898ba61e141c48812874f0e9c5f781d887b30e9c45343d1849e0f82170c2cf05c10f2641783978406086c1cb4399859e0f821cbc5e7078e0e9464383e104a3086c128406f80de22721cac2170f8d0e1e18382cf01a60bea1c1c0ef054d0bd61b6809e83e3095c3008c6d192d077e0ef88a0834f0e543c6417d85ea07c40be81a687032d141ab8bc6841b0e0c5d340fd841a0e9407e42e785ce2ea21a4c7ab192620ba179c4bb0fcd04c62a8820f02610ba606d88ac85bf0e5c44842d386461f62166c30d0fa90a06140839a85930c341f04251878e2fdc121c661081d08fe59282c883430684430412789ae049a119c31310d5043607a810d1041082e16f89e700f20fc20b7c39902dd065645088a7032a22aa102c4210691068608781a084030bcc1c3417b878605ec46441e78632034a0c6c203074a063411982cd1655078e5bd898883bf209c22e88d883431e0c0d0883483930b4c62e414584060e94204412d843a0e8c0a2836d062604b20dfc0d30f3504b610283c1046e26f42e685dd0cc204b20d4c21906222cba096c4210792151c27c812c8343080c24641958772091a0c7cca707f630620b6c15915f1003e4548873001e002447040cf966a095c1608251086a0ba2007c10f019e07240ff82370bba19845fb85df0a4e04dc47187e114de04241fa8c71008e112c00740cf8f8a033c46a836b0fc2236c14a888a827f09445fa8261027d057e0af8a9116fa05645ae415f82be055c0ad8aa082bf2e4c0aa8aca825704ac0d0841082570a5c15182a51565022655f829115710206205891309e900260448081001208442528af50012084404884a50852043c0af80db107e20cc095884c82bf1f3c3df812b0fb5022608780090422020404884a50bee0a6c57a842909b6155446b87e3011221d2095c3ab0855002600488a882430c642bb4009825620ac004888b11c6) (ReplayFast.packedGroup 6 0x7fc0e4407f80562d6c3d6401b8036001c01583df030222ba00dc003000e0b2c015801a806f00f40d0802b00060e9400382cb078201fc01b84a10626233a01bc00305960f041d2803680ff00ac001800705960f0401e81a100cb1e540158003177a227c1d280af051900f6001803c80af12ec21e403d805600f40eb876b007b015c032803d00fe02b4427808b10ae0e8c161408b96b6001a03fc03d00d101d603a81f4807b00f4032406f80562364037800680cb1dfc06d806080af015c03280691096129c41a406980562162032c065014602640348569119213f44424069813200ac467406180561eaa02bc77f0f221e7403287a5078e0e8401b878300ae17740c5403780561e1409184a08057000c003802b05960f0401b8877074601840ef8124806f000c034811f006d01a6030802b00ca027c1e0886b0f060e8418981e280c300ac4304037800600ac0d08c5a8057000c00382cb078201a41ef807f03fe01841d2802b012e0db404d8385006e022c1c383e10c4604246058659042e0a3429b888500f2034201bc887006e120204dc00705960db41d283c10f421e2410b80a8812f0fcc3d4402b874a001c001806103fe0b2c1e0809b0156025c01540d1891e2fc2015c02b043202ee08484808157001c165836d074a0f043d0877f043202a61c380a182120f8204dc7a9032e215a04bc387024901fe034807f011b08241d28003000e0b2c1e083df011a1e4403983b90902188c605865903ea0a3405d8536811b000c00380a9059501fe0038003115601861178555042207f4178850300c101d61c9816a80e70e8c3c88385113901be1b682ca80d3000c62d4065804a001a030c3dd021900f61d282b2803f0d6453c8b1f02b22c6200dc36d114900460d681eb01a20784284803d030a124c276853c8007006c003801102d206c4001801f03a6013645588a11672218200fc01b000604541e383a5049e0f843118659003e22ac10780a110c1007e08a83c7074a000c12783e10c46302c00d8007002207f40268115078e0e94001824f07c218843308007002206c443f806907b1006e003801b003e0244269401f800e00440d88003022a0f1c1d2801f049e0f8409d8622803f000c4558115078e0e94001824f07c2188c2fe8011000e08440fe8af509de123c00f889f05a209341a6401f800e084457a8011022a0f1c1d283e10c42198400d81690362000c114830301ca13dc0f5887f15120f641b4827507ed006e00380110362000c08a83c7074a006c00f81390c4605141f0401f800e00440b481b10036074c00188aa8037001c00881b1000604541e383a504aa0f843118659022e000c0038011036222ac0b48126802f22841b688a68023005c0088003022a006c45588410262228200dc0070496007a00bc0070022024426981150022000c1d2801700de0dac0018075114d005e1d2800716b6006c1dc83c7013621fc1e582c90c42188c5fb8247002d011e1e5887a8023000c023824f000604541e383a507c218843118bf718160042023c003008e093c0018115078e0e941f0862117ee22b443f859d06d6005a023c003022a0e9411480fc80231544008402b906a2ce44274003822a001c07a8007008e0454030824b058e086c10183c7074a033c05f8097046e17742ef8bf718162fac0858c35005601b40468587000604dc29385510dbd018600380f500c201fc10d83c710ae063442540618436080c003821101e2025c11b85dd17ee154441a80e7109d011e0038061008e045410d8203078e08dc2ee85df0cc2302c5fe81290ba602ac41a4047800e011c030c1b101b1011e0328203022a011c1dc838f0daa17742ef8bf7048e154442b4047822a01940398285071e0d4c19a821b04060f1c1d280bf07be025c2ae815106ea184430a82a717fa1fbc2c2804701be01b40158061047a046c55240d981ba0452039c0d90491019608a80f9000e01cc04881150492134c08a830d00c901ce08a821b04060f1c1d282370bca176c0bd80730442223a08ac007024206c408a4145861a2252094c84f130a2362090c10f0fa20454094800702d2074c08781210786043c1d282cd024904e61dc8c0b0cb204e40fa8bd7041504ee32c81390b76136c5eb834c822f045c09c4129821e30e41694127842213bc0c3834c822f16ec5458634822b045408787d10786001c08b824b0f76051416681218f821f9459c81e70fb9045e1e183a50f7608643ec830918c5045608787d1021e0f0c10187bb05e628ec3f3410984122c9a07ec24f0ade12ec42040f9800e03d60d880dd84360372072c3c5074a06aa071c2090275038607a822a81a314141c540cf82e2001a05ec0e1024d02c60698257060e0f843118c0b0cb202c205dc079091e2f72058c20b03e902be1898b7a815b0e7c16140a986da2282050cc0d0a6a13844504011906a174c41d4007800e0f7c00881148037210c00d88968137036c41c406f908a006c44c4067844e090200fc2e91081004603383c7003e00441d2881d00de0e9419a8075114e22ec44a830d07c2188c1c7819480eb0dbc44a812103ce22aa033c007003e1f42032c8bf01b6211a00fc01f002201940338823063a0762033c06700ea086c233836b119101d603a83a50436026c5b180bd04a2177203ac86b047e0c8a033c067052a01d2039c20300e5))) (q (q (ReplayFast.packedGroup 6 0x2aa208fcaab01a62e7a06ec0dd017a01fc5dc411781a6031c05d8aae822b045451080bd1215045606980ab121d03365a18359179d017602e80cc806f115c23e8a7d0c4e146c01b411395ae01fc5df40f181e2034403f8bae80e3114c03840bf817e2ac40688baa817f01fc05f8ab882230d845864037875200dc489410b81b60272009c3fb0216004c622410f8ab612a2086cb1f15020554596410b87fa0984162410982122ed40698ab6821302ec03f8ac481fb02241f580cf819e034407e41038b76279c2f6820481fb2af405e8bc881f302ac53340f594ca02f457340f1956e02fc55e40dd959e037455b40578f6e015c3da40cf959e033c55e40e787a6021a046c3390b06308c04640e198560382038c03b03a201c2072c769133a1f5a066c0cd03b1013e1d9804e80c70a1403140e3850a11ba070c28508e5025e1428096811b0a14046407f853e01fa06ec29d00fd017602e807e80b7016c03f40db861e01fa06cc29900fd034e152807e81a30a4c03f40cf852201fa063c28b00fd02fe143807e817b0aa403f40ab854601fa050c0110141020622d80aa8023000c1de83ad002200ac489864c8023000c2ac85090a460dac1de83ad0022020205dc29700fd02e6182837b060100260da8009037102de282848481630ecc00140af82560af403f402f805e2a2c2c982d5010d02b6138807e81570abc2e540898576022403f409b856e079403f408b82fa01fe44a80650faa01a62ea806780420272032c11100050116551835914f500ce1348cd304cd00960298b608043044c001c0030066022c04e8067004200941d380648067000c04e8067004a085c022800f03fe08d42ee85df133a2fdc605806f0ba601a4019897d00fd01160018045013901d628d8368804300842aa8045813602fc0338025042e003c0de81d90ba201142ef83b1133a01a424787ef00de0ee403a40a9815229cc57f815515f902a60548a6d02ae29aa054c15b02d901ae0358b8f11d22a6a044c089054a0a8c1458aba811302241548293178501ce0f081ec8013044c0d8810f00fe0024012847700e501be44e806f040604443ec821b046217745fb806f02221f64089897d0139028613d8b0d08c20a3a04ec09d0ed60444050409d81521ea404e87ab0a521e4410d800f01421e240c987a5040e1e840e684db01562e643bd40ab837a038c1d5817303b1027600780a107aa02b43d28559077a0eb428481ad03de02bc05587a916721e841d983290a72328c04e40ab814215640d681e1077a1dfc1ea83b7008e30bc2628307015502b60568790815f1dec3c880c70efd02b600782950f1102ae050855707aa0a6c24d879d02ca04ca054c791001e14cc0508b390f421e240ec82950bbe0c6c1bf40a7862e011a030cb8d166e0d6c5cd40318fea1fac59c87f28013002404d401b867a00c46268098801f003c03087c0801f218410d82030036249c3c140038006003a004c0030011008600180208147000c2db40a180061e9a04dc00311c102660018372812f000c18a408d80060dda045c00311b501fe00187e080e7000c42a406f8006232a034c00311a9019e001888a80cb000c4714061800604444394057843a0912023c3b70ab60fb201ec52f0a62012a015c03d08f211ec015814d022600ac02387730ab21e2409e81b9170d011e015877e807b02fc23d802b017202fc23d802b037215645818111014d00ae2ac802b006d001e1db8006806f08b44cd402b888e322a012c0031151006e001811310e5005e16e848a800f156c0a340038006001c00b80cf006e006c01e812d10c1001e00b803d10ee00dc1e08007074a009400b809704660f840158622807b005c3c1402b9816001c00b809710c226244354025802e21b41b680368037005c0158878802f000c00d804700ae001c012806500ce00f401b836f002e018444a4067806e22ac1d3888c80cb00dc1b7836d0f521e84030879880af006c0238057006e0f04039821d02120b8202bc7a9094e2332023c03706de00ac023805700de22fc030c3b9074a00dc1e080b080af006c01588e4808f08241d280370782006c015804700c20e144674047805623443d680af08c500f610e80ba8037000c01e801b000e00dc1b683a7110e2d6c02384a71109011e1d38788803700f400d8007006e009400b83bb09de2d6c0238a9901c1011e02b84a7008e019a02bc78707961d9a01ec003006e0db401e836d0036001c03f80e1017a01a41dd86d2807b0f04081800700ae2d6c03280b70079015e0158057114901fe01587e680d300ac46c406780561f2c3e1854905dd015e1e0802b03fe0e0c447403d80561e543b6812305421e7a00dc01b006f001c00182ca803700f400180570782068401b821d00360c441d280a08037006c3bf4057803601a201bc841003700dc0e7801a806f006c01b801b00ae00f40d0801b00ce000c046800680cf000c1d283c500fe0e6201bc227000600dc1d284bb00ce15bc3c583070446034c045409780560f7c0c0408d85961ea41b68b5b0f41022e00180070f262d6c01b407f83fe089c59340378006001c165836d0f1d006e0018007059600dc01e81a1003601fc10c81a90006001c16583c1074614cc01584d1021205d203fc01b007a02340d040658056000c032401b806e001c001801b00de01fc01e81a1074a) (ReplayFast.packedGroup 6 0xde0018145000a008400a8041009a007c234803704f2096c4f5827500ca095c04e818718ae0ccc01e8182803f000c0268259002a010400281450262012c00f82c1008a00e4176404d8006005408a8041855a05441608488802b0104002801506a201160c289da8083000c156845b002a00140a2813108f6012c5f48185024e00e606d8c6a802b000c0a28131002a00e422d80d517d2122201cc015022a000a01bc1290282106c0aa89be802b001400182ad02620514049808f04b20b6401b8c6b04e6095c01c8279002a31ac01ec133008100e600182ad02620514049808f04b20b6401b8257007230ec0a184f50266148a01cc13100060514049808f04b20ab416c80370506110461d800505ca31ac0418091013e095c0b88079058e03e420c80a701c6013431c81d90c7e177c47883ee806f05345228277007a03da00fc13100960354662400597ae000c0a280af028a04c422d82ad0866012c1608be900fa05fa001c001006e000461e8c9508b611f421980050006049a002c00102c60362000c0d7004230f408f800108c22d5c2b1805f0016007c01c8273008a09ac0028b56808b0534130813f065200f41714039887e164c2fd813e803f158c0058b57003e05746338164803f337416a856300162d5c61e827301ce09ac002c011182d000608f8c3d00022f5c0028b0d013e03e405e804502ae007c5494005987a09cc16e82db05aa06ec039801d0bc211441fd81e901ce09ac03280b48003047c5eb8001187a01ac01680ab01a62b24090824d000a11fc61e806b01a602ac54e844f151a1094139814d00720d7c23282e304fe01b404e403980d602ac086814d01a62a3408c8a9d022e32241b381d1041a00e40ea815e800330f4059806b091e00041298125029e2c3403680c10f49049606980ab12220b5c09883610376129406080db06fd048658680c1013d047e5eb8c3d13b5017e21b805e8237048408f40bf856a02fa00ac131007a0a0c02580150582268a08ac145015d0446010818a81f304341ac8acd172a05545bf40f584062c5c50687e681bf0d5c5424013815e004c0444081826e037402ecc9501e1000e183802101be05ac0968003026e03c40dd81b9187a03a40408163028605a40d7807300f2027402e804c81bf147c09640d982fa02fc0198c948187080c3cb40c181a604540558359150102a607a849702ce0d640608a7e80db01ac05480c3018a03e202dc44508e2318401d4059968a03645a4404988ae310201bc12d015d00be0a68138803b06ec1f48008801b003400e813701a22f3200ec13715a90036002800d017601fc560400d826e001403f8ad4800b00340178059006e30f402481251722046c021800500b6020c5d28593003a13240b28b1315d609ec0a78b57161a11045a38b0b031e105c0e880df00da0522002cc3d1722001401080d317a2044420b812b013e0d645a3412b86a62d1c0e8803b0b7e165c5a58b12824b0124006802f00b2001464a85b90016303c01980e6809300bc5db845b167e32541a98037187a2e24006813100b200140198361082e11f4219842d16d213340aa80708067146c1c6400d805e016401b8005001a06340698bb2801b0bf40a68033001a002c622804907f609941a1816480b328cc4fd8431025d00de0178ab5158e10c422d8037026a09a201bc431122a001464a85b9001609ac07382d5025500be002846b017a2ad448a802101562b0402c8ad114ea00dc0888c3d082e2a7c0928353029a00bc04181dd150500de21d803504d2003400582fd009200da02cc0ab158224540028059082e064e0888465161a31140058032822304c416a811080b302ac560802108d6001461e8a9f024a0d4c0a6802f010601645414125813e0d645414117822a2f4c05e8ac2822b02ac0698acc816302c406980d1178d02c655e80c7158901662668070809f0f3c0568c430209004e00981250b71004e02c82fd005a0ca40a680b1022a0e7400982690016013a02cc05904ca099c1fd8135011102fe08b80be80ef064c09b845900ed064e010810b08b22f140688ac2831f2e44585819917b503261e780c8829308f42de8148831b008418f40fb875603ec1a0404f8162013c08a800d0829062e037830b0139061e03580a9018603145338a5f02ae298206dc02101b602720b3cb07017a29c206dc14d030e04c409c80650042011c0b380b70a42087c057835117ae036c01885d50f65036e4ed806b0376035413a80da830f0194010814d008e00440b3809d00de013403d899c830b00840dd4037829a0d0a001c0370005043e0878002830332bc001404f809e000a073c0e7000505fe618800282fb2bcc0014095812a000a019c03300050286050800282f72f2c00140a7814e000a015c02b0005011e0238002800f001c00141758472000a0b9c3a9000505be256800282db07e4001416782ce000a0b5c1c700050596652800282c3323c001415d834a000a0a8cc37000505361e9800282970f54001414787ae000a0a2c317000504f62ad800282771564001413987da000a09bc3eb000504ce1f2800282630ed4001412d80060fac06e412b80060f4c0fc85171911022e15c808a8253107c206891081fb03f400141278a42277a092c00b0cc501de5e780d115b1014e02980768193036c0644123933a01ba090c0bd0156)) (q (ReplayFast.packedGroup 5 0x2f40558ac48003002400080cf000a03740168192800b248405e8a3e8003002406e8021000a007c1ac809f029a0da41b38c89065e05742098017001a006c01a8001187a00945678aa50832016a012c0bd17022bb45cb842502ee009a00dc01f06b2006a00fcad9017a2f8200dc01f017a2b5c54a8a7701d6006a00fcbdf17022bb458a817700350026004826f004200141ab8075013d0026010800900ea0092004c00900163122004c01f0012147c03f805d029a03c405b835312420084016800502260ce404c860f098e0c7c61e81310066000c552836100762b6200fcc0f0042007c0c08025813e146c066401f8cc6303c16a81b3004200b40748c9501ce252404e400980420c7c07880e9160a001455b8a03005a04c461e8c9517160d4c0a6803306c202dc1ce8bc100060c9401d81d100e216fc2e084cd0b2e184c63f80f3013200fc07d4005931a262c0028b450012051400f8b49004a2d0c6248c9500162a1c0a68033010e01fc6078b40804b00145a28009028a0344543401f800a2d14004814500490026543801f169200145a28009011600a45eb8b228053007c5a48005168a00240bc8b42804b02f4543401f950e00145a28021063e00145a282b116820abc00f8513011a2d4200fcb4300422d4c1b48355013d00160888005003e031c5a1401f803e00140128b41060e008e2dc8c95001605b4607401f800a02ac5a44005950e0b1c00280251682095c04a8147005200bc5a4825b060e0224635801f166e010c01b8add0046018c2c08609012d00de2248025168209b45a68b0f08320384175402f860e00dc5a78a87005e022201bc2f915ee2cf465f819d03222cdc5438b4900a22c3a014c025168200141568b430042027c1aa851b16a5009605d8111000a00941268307012a02fc0b0814b067e012457b82f9169d0096012830700b22d24543811100520b1c6108651012d009618380591692093408882c7000a2a1c04d8029018a2bdc0128b4f0886032c6358159166d00be062802515ed002654380bd055e2d2415580091681007e0ad815916462cdc02a81528013028c5874005829a0252001c0030072051405f8bd7000a146c0028039000600dc01e8489004204c4017809f003e0024173401f800600dc01e8021026200bc04f83ff00c2033400f815501bd00f62908004801300240c2819f084500e60028003006e14840584037800a000c01b851b06d2051404040378042051428d8369013e10c423e852100ee007e1aa80cc800b000c0024015814a1f42002c089028a03f2001c13100060514002801500820084032801f08c211a4022803705da062403980530039) (q (ReplayFast.packedGroup 4 0x11c0a1800702f6003c03780e5031a021400680ff013d00160b887c700ce087458e8545076214a40ec840709f617744ce819b08420012004c0090042019c03783af010a1f440c58015002222b41148363001d00460108067057e0f3c008809f10fe041402785ab005603b2004c06700421f440988015079e004c456813b002205bc0ba809f060e002443f401380ce1c3c3e88a970cd615a42d384b3096e302c32c8013000622aa00cc1370001002605680088027019c2dd84cd0025005e10d88e717ee177407a40018016025400040038016029c00140139396040a005c021029a051c00587d102961f9c04f83a70f8d003619380190201002e010814d0296002c04f809d018622b2005c021013a00840a6809f079621fc05283bf069d00262ce80ef0b5616a408385750ae60df405c835d096213dc0b940058cc208741e68547023a0cea001c003000a03f2001c003026e0002001c00d000a008404f80af0386028413d8b57001209f40a78b0d080a0fec005800304d60194085809d0152046c03c8253003a043c10a87af0192015a006c001026e00840a6800d0262000428c813d0022322406d8065016e0e3400182ed006201e402b807b01920272006c00500250026010831f002500162908001800202c40848023000a2f540698ace800b) (ReplayFast.packedGroup 2 0x194004806700d20e540918067000201a43dc83950736177c60585ed00061f92000c0670002086c091800100320014033813102de005a002c0670436048a000c0050fce04ec00080670f8e085c09140058016019c01082030a5208741e680050fca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18566 : (runProg 6 (evenMask 217) (s18566,get4 s18566 0) p18566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h76 h80 h92 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s18566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5380 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1502 29),Z6564,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2510 113),Z3680⟩,⟨⟨(R u14 Z258 14),(R Z5666 u91 91),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1815,(R (R Z6773 u68 68) u75 75),Z1815,Z1815⟩,(R u49 Z2688 49),Z4011⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5982 u24 24) u68 68),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u39 Z2000 39),(R Z7110 u24 24),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R Z3023 u60 60),(R Z4518 u96 96)⟩,⟨⟨Z1137,(R (R Z6246 u24 24) u75 75),Z1137,Z1137⟩,⟨(R u109 Z2313 109),(R Z7556 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3353,(R (R Z4827 u90 90) u96 96)⟩⟩,⟨⟨⟨Z35,Z5474,Z35,Z35⟩,⟨(R u29 Z1565 29),Z6606,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2527 49),Z3758⟩,⟨⟨Z300,(R (R (R Z5734 u56 56) u96 96) u120 120),Z300,Z300⟩,⟨Z1834,(R Z6815 u68 68),Z1834,Z1834⟩,Z2778,(R Z4211 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6026 u64 64) u68 68),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7318 u75 75),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 (R u92 Z3096 92) 124),Z4568⟩,⟨⟨Z1184,Z6382,Z1184,Z1184⟩,⟨(R u45 Z2331 45),(R Z7662 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456,(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6671 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2575,Z3813⟩,⟨⟨Z354,Z5788,Z354,Z354⟩,⟨(R u109 Z1905 109),(R Z6858 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2834 u103 103) u120 120),(R Z4276 u84 84)⟩,⟨⟨Z954,Z6086,Z954,Z954⟩,⟨Z2161,(R (R Z7361 u64 64) u75 75),Z2161,Z2161⟩,Z3208,(R (R Z4658 u56 56) u120 120)⟩,⟨⟨(R u93 Z1299 93),Z6430,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2383 45),(R Z7768 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505,(R (R (R Z5243 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z5604 u56 56) u90 90) u96 96) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1755,(R Z6718 u68 68),Z1755,Z1755⟩,(R u113 Z2613 113),Z3880⟩,⟨⟨(R u65 Z452 65),(R (R Z5864 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1967,Z6951,Z1967,Z1967⟩,Z2965,(R (R Z4422 u90 90) u91 91)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z6156,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z2232,(R Z7504 u24 24),Z2232,Z2232⟩,Z3318,(R (R Z4715 u56 56) u120 120)⟩,⟨⟨(R u93 Z1484 93),(R Z6476 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7842 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3616,(R (R Z5303 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6570,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2514 113),Z3691⟩,⟨⟨(R u14 Z265 14),(R Z5693 u91 91),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1822,(R (R Z6794 u24 24) u68 68),Z1822,Z1822⟩,(R u113 Z2719 113),Z4026⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5996 u68 68),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u39 Z2032 39),Z7150,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3031 124),(R Z4527 u96 96)⟩,⟨⟨Z1144,(R Z6274 u75 75),Z1144,Z1144⟩,⟨(R u109 Z2317 109),Z7592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373,(R (R (R Z4845 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5495 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1569 29),Z6616,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2531 49),Z3764⟩,⟨⟨(R u39 Z315 39),(R (R (R Z5743 u56 56) u96 96) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u44 Z1838 44),(R (R Z6821 u24 24) u68 68),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2782 u120 120),Z4226⟩,⟨⟨Z894,(R Z6036 u74 74),Z894,Z894⟩,⟨(R u109 Z2110 109),(R Z7323 u75 75),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3121 29) 45),Z4587⟩,⟨⟨Z1197,Z6394,Z1197,Z1197⟩,⟨(R u45 Z2335 45),(R (R Z7687 u24 24) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463,(R (R Z4899 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5550,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6680,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2579 49),Z3849⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5803 u56 56) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1936,(R Z6870 u68 68),Z1936,Z1936⟩,(R (R Z2838 u103 103) u120 120),(R (R (R Z4299 u56 56) u84 84) u120 120)⟩,⟨⟨Z962,(R Z6098 u64 64),Z962,Z962⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z7387 u64 64) u75 75),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z3242,Z4671⟩,⟨⟨(R Z1328 u28 28),Z6444,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2394 45),(R Z7786 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3524,(R Z5257 u91 91)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5618 u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1761,(R (R Z6730 u64 64) u68 68),Z1761,Z1761⟩,(R u113 Z2617 113),Z3884⟩,⟨⟨(R Z483 u12 12),(R Z5954 u68 68),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1972,Z7014,Z1972,Z1972⟩,(R u124 Z2975 124),(R Z4447 u90 90)⟩,⟨⟨(R u93 Z1070 93),(R Z6178 u74 74),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2239 u75 75) u108 108),Z7526,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z3323,Z4777⟩,⟨⟨(R u93 Z1488 93),(R Z6488 u24 24),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u80 Z2477 80),Z3620,(R Z5330 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5439 u56 56) u90 90) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1535 93),Z6582,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2518 113),Z3726⟩,⟨⟨Z289,(R Z5708 u96 96),Z289,Z289⟩,⟨(R u44 Z1826 44),(R Z6803 u68 68),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2754,(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z6008 u68 68),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u39 Z2039 39),(R Z7207 u74 74),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3079 124),(R (R (R Z4538 u56 56) u96 96) u120 120)⟩,⟨⟨Z1148,Z6352,Z1148,Z1148⟩,⟨(R u109 Z2321 109),Z7618,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3397,(R (R (R Z4855 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5514 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z6654,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2551 113),Z3771⟩,⟨⟨Z343,(R (R Z5757 u56 56) u120 120),Z343,Z343⟩,⟨Z1856,(R Z6840 u68 68),Z1856,Z1856⟩,Z2787,(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z908,(R Z6056 u24 24),Z908,Z908⟩,⟨(R u109 Z2122 109),(R Z7328 u75 75),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4606 u56 56) u120 120)⟩,⟨⟨Z1230,(R Z6400 u64 64),Z1230,Z1230⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7742,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3488,(R Z5199 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5571,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1734,Z6692,Z1734,Z1734⟩,(R u49 Z2589 49),Z3861⟩,⟨⟨(R u80 Z387 80),Z5816,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1945,(R Z6875 u68 68),Z1945,Z1945⟩,(R u113 Z2921 113),Z4331⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z6132,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z7396 u64 64) u75 75),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3261,Z4688⟩,⟨⟨Z1380,(R Z6456 u24 24),Z1380,Z1380⟩,⟨(R u45 Z2398 45),Z7803,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3564,(R (R (R Z5264 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5639 u56 56) u90 90) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u39 Z1770 39),(R Z6740 u68 68),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2650 u56 56) u60 60),Z3947⟩,⟨⟨(R Z534 u12 12),(R (R Z5962 u68 68) u74 74),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1976,(R Z7055 u75 75),Z1976,Z1976⟩,(R u124 Z2986 124),(R Z4467 u90 90)⟩,⟨⟨Z1095,(R Z6200 u74 74),Z1095,Z1095⟩,⟨(R u44 Z2253 44),Z7541,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3331,(R Z4790 u84 84)⟩,⟨⟨(R u93 Z1492 93),Z6536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2493 49),Z3637,(R (R Z5363 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5455 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1555 29),Z6592,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2523 49),Z3735⟩,⟨⟨Z296,(R Z5716 u96 96),Z296,Z296⟩,⟨Z1830,(R Z6809 u68 68),Z1830,Z1830⟩,Z2768,(R Z4190 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6016 u68 68),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2069,(R Z7307 u75 75),Z2069,Z2069⟩,(R u124 (R u92 Z3085 92) 124),(R Z4547 u96 96)⟩,⟨⟨Z1167,Z6366,Z1167,Z1167⟩,⟨(R u109 Z2325 109),Z7625,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3451,(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5532 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z6664,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2555 113),Z3794⟩,⟨⟨(R Z350 u103 103),(R (R Z5775 u56 56) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6848 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2805,Z4252⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z6072,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u44 Z2150 44),(R (R Z7334 u24 24) u75 75),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3195,Z4620⟩,⟨⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z6416,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2360 109),(R Z7758 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3496,(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z5583 u56 56) u120 120),Z148,Z148⟩,⟨Z1750,(R Z6708 u64 64),Z1750,Z1750⟩,(R u113 Z2603 113),Z3874⟩,⟨⟨Z395,(R (R Z5849 u56 56) u120 120),Z395,Z395⟩,⟨Z1957,(R (R Z6883 u64 64) u68 68),Z1957,Z1957⟩,Z2942,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z999,Z6146,Z999,Z999⟩,⟨(R u44 Z2199 44),Z7495,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3296 124),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨(R u29 Z1468 29),(R Z6464 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),(R Z7814 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3591,(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5649 u56 56) u90 90) u120 120),Z247,Z247⟩,⟨Z1801,(R (R Z6765 u68 68) u75 75),Z1801,Z1801⟩,(R u124 Z2662 124),(R Z3998 u90 90)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5974 u68 68),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1987 39),Z7082,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3011,(R (R (R Z4498 u56 56) u91 91) u120 120)⟩,⟨⟨(R Z1119 u24 24),(R Z6216 u74 74),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2299 45),(R Z7545 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339,Z4803⟩,⟨⟨(R u93 Z1498 93),Z6550,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2505 49),Z3649,(R Z5373 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5381 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6566 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2511 113),Z3682⟩,⟨⟨(R u14 Z261 14),(R (R (R Z5668 u56 56) u91 91) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1817 u103 103),(R (R Z6774 u68 68) u75 75),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2708 113),Z4015⟩,⟨⟨Z724,(R (R Z5984 u24 24) u68 68),Z724,Z724⟩,⟨(R u39 Z2001 39),(R (R Z7117 u24 24) u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3026 124),(R Z4519 u96 96)⟩,⟨⟨Z1140,(R Z6256 u75 75),Z1140,Z1140⟩,⟨(R u109 Z2314 109),Z7559,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357,(R (R (R Z4834 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5477 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1566 29),Z6608,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2528 49),Z3759⟩,⟨⟨Z308,(R Z5736 u96 96),Z308,Z308⟩,⟨(R u44 Z1835 44),(R Z6816 u68 68),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2779,Z4214⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6027 u64 64) u68 68),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7319 u64 64) u75 75),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 (R Z3099 u108 108) 124),(R (R Z4574 u56 56) u120 120)⟩,⟨⟨Z1190,Z6386,Z1190,Z1190⟩,⟨(R u45 Z2332 45),(R (R Z7666 u24 24) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3458,Z4888⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5540 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6672 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2576 49),Z3823⟩,⟨⟨Z357,(R (R Z5798 u56 56) u120 120),Z357,Z357⟩,⟨(R u109 Z1906 109),(R Z6861 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2835 u120 120),(R Z4286 u84 84)⟩,⟨⟨Z957,Z6088,Z957,Z957⟩,⟨Z2170,(R (R Z7369 u64 64) u75 75),Z2170,Z2170⟩,Z3209,(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R (R Z1304 u90 90) u91 91),Z6432,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7770,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3506,(R (R Z5247 u91 91) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5607 u90 90) u96 96),Z164,Z164⟩,⟨Z1756,(R (R Z6719 u24 24) u68 68),Z1756,Z1756⟩,(R u113 Z2614 113),Z3881⟩,⟨⟨(R u14 Z465 14),(R (R Z5865 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1968,(R Z6974 u24 24),Z1968,Z1968⟩,(R Z2967 u60 60),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R u29 Z1044 29),Z6160,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2236 u108 108),(R Z7506 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3319,(R (R Z4716 u56 56) u120 120)⟩,⟨⟨(R u93 Z1485 93),(R Z6480 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2470 80),Z7844,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3617,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5401 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1507 29),Z6572,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2515 113),Z3715⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u44 Z1823 44),(R Z6798 u68 68),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2720 113),Z4027⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5998 u68 68),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u39 Z2034 39),Z7158,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3033 124),(R Z4531 u96 96)⟩,⟨⟨Z1145,(R (R Z6290 u64 64) u75 75),Z1145,Z1145⟩,⟨(R u109 Z2318 109),(R Z7596 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3382,(R Z4849 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5499 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1593 93),Z6620,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2532 49),Z3765⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1845,(R (R Z6823 u24 24) u68 68),Z1845,Z1845⟩,(R Z2784 u120 120),Z4228⟩,⟨⟨Z898,Z6046,Z898,Z898⟩,⟨(R u109 Z2115 109),(R Z7324 u75 75),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4588⟩,⟨⟨Z1198,Z6396,Z1198,Z1198⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7733,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3464,(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5555 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6682,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2586 49),Z3854⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5807 u56 56) u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1937,(R Z6871 u68 68),Z1937,Z1937⟩,(R Z2839 u103 103),(R (R (R Z4300 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z6114,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7390 u75 75),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3258,(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R Z1329 u28 28),(R Z6446 u64 64),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2395 45),Z7789,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3527,(R Z5259 u96 96)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5621 u56 56) u90 90) u120 120),Z194,Z194⟩,⟨Z1762,(R Z6734 u68 68),Z1762,Z1762⟩,Z2628,Z3885⟩,⟨⟨Z524,(R Z5956 u68 68),Z524,Z524⟩,⟨Z1973,Z7022,Z1973,Z1973⟩,Z2978,(R Z4450 u90 90)⟩,⟨⟨(R u93 Z1077 93),(R Z6184 u74 74),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2240 u75 75) u108 108),Z7531,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z3325,(R (R Z4780 u56 56) u120 120)⟩,⟨⟨(R u93 Z1489 93),(R (R Z6490 u24 24) u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u80 Z2481 80),Z3632,(R (R (R Z5341 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5442 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z6584,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u113 Z2519 113),Z3729⟩,⟨⟨Z292,(R Z5710 u96 96),Z292,Z292⟩,⟨(R u44 Z1827 44),(R Z6804 u68 68),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2757 u56 56),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z6010 u68 68),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z2045,(R Z7278 u74 74),Z2045,Z2045⟩,(R u124 Z3080 124),(R (R (R Z4539 u56 56) u96 96) u120 120)⟩,⟨⟨Z1160,(R Z6354 u24 24),Z1160,Z1160⟩,⟨(R u109 Z2322 109),Z7620,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417,(R Z4857 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5516 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z6656,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u113 Z2552 113),Z3773⟩,⟨⟨Z347,Z5760,Z347,Z347⟩,⟨(R Z1865 u108 108),(R Z6842 u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u39 Z2801 39),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z6064,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z2133,(R Z7329 u75 75),Z2133,Z2133⟩,Z3158,(R (R Z4607 u56 56) u120 120)⟩,⟨⟨(R (R Z1248 u84 84) u96 96),(R Z6402 u24 24),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u109 Z2356 109),Z7743,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489,(R (R (R Z5204 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5573 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1735,Z6694,Z1735,Z1735⟩,(R u49 Z2590 49),Z3866⟩,⟨⟨(R u80 Z388 80),Z5838,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1946,(R Z6876 u68 68),Z1946,Z1946⟩,(R u113 Z2933 113),Z4334⟩,⟨⟨(R Z988 u91 91),Z6136,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2189,(R (R Z7397 u64 64) u75 75),Z2189,Z2189⟩,Z3263,Z4691⟩,⟨⟨(R Z1381 u28 28),(R Z6458 u24 24),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2409 109),Z7806,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566,(R Z5267 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1789,(R Z6742 u68 68),Z1789,Z1789⟩,(R Z2651 u56 56),Z3982⟩,⟨⟨(R Z536 u12 12),(R (R Z5964 u68 68) u74 74),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u39 Z1980 39),(R Z7059 u75 75),(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z2989,(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z1101,(R Z6204 u74 74),Z1101,Z1101⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z7542,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,Z3333,(R (R (R Z4795 u56 56) u84 84) u120 120)⟩,⟨⟨(R u93 Z1494 93),Z6538,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2497 49),Z3641,(R (R Z5366 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5457 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1556 29),(R Z6598 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2524 49),Z3739⟩,⟨⟨(R Z297 u78 78),(R Z5718 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1831,(R Z6810 u68 68),Z1831,Z1831⟩,Z2769,(R Z4202 u90 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6020 u68 68),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2074,(R Z7311 u75 75),Z2074,Z2074⟩,(R u124 (R u92 Z3087 92) 124),(R Z4551 u96 96)⟩,⟨⟨(R Z1172 u24 24),Z6368,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2326 109),(R Z7632 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3452,Z4867⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5535 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6666,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2556 113),Z3799⟩,⟨⟨(R Z351 u103 103),(R (R Z5779 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6850 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u39 Z2807 39),(R Z4254 u84 84)⟩,⟨⟨Z936,Z6078,Z936,Z936⟩,⟨(R u44 Z2151 44),(R (R Z7335 u24 24) u75 75),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3205,Z4651⟩,⟨⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z6420,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2361 109),Z7760,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498,(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨Z157,(R (R Z5598 u90 90) u96 96),Z157,Z157⟩,⟨Z1751,(R Z6711 u64 64),Z1751,Z1751⟩,(R u113 Z2604 113),Z3875⟩,⟨⟨(R u80 Z399 80),(R (R Z5853 u56 56) u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1962,(R Z6889 u24 24),Z1962,Z1962⟩,Z2946,Z4366⟩,⟨⟨Z1005,Z6148,Z1005,Z1005⟩,⟨Z2209,Z7496,Z2209,Z2209⟩,(R u124 Z3302 124),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨(R u29 Z1472 29),(R Z6470 u24 24),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2421 109),Z7833,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3613,Z5293⟩⟩,⟨⟨⟨(R u14 Z249 14),(R (R Z5654 u91 91) u96 96),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1812 u103 103),(R (R Z6766 u68 68) u75 75),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u124 Z2668 124),(R Z4002 u91 91)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5976 u68 68),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u39 Z1996 39),Z7087,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3012,(R Z4506 u91 91)⟩,⟨⟨Z1133,(R (R Z6232 u64 64) u74 74),Z1133,Z1133⟩,⟨(R u45 Z2303 45),Z7552,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3341,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R u93 Z1499 93),Z6552,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2506 113),Z3651,(R Z5375 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5383 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1504 29),(R Z6567 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2512 113),Z3684⟩,⟨⟨(R u14 Z262 14),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1818,(R (R Z6777 u68 68) u75 75),Z1818,Z1818⟩,(R u113 Z2713 113),Z4022⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5992 u68 68),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u39 Z2002 39),(R Z7136 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3028 124),(R Z4525 u96 96)⟩,⟨⟨Z1142,(R Z6270 u75 75),Z1142,Z1142⟩,⟨(R u109 Z2315 109),(R Z7572 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359,(R Z4837 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5480,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1567 29),Z6610,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2529 49),Z3762⟩,⟨⟨(R u39 Z309 39),(R Z5737 u96 96),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u44 Z1836 44),(R (R Z6817 u64 64) u68 68),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2780,Z4215⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6028 u64 64) u68 68),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2083,(R (R Z7320 u24 24) u75 75),Z2083,Z2083⟩,Z3105,(R (R Z4576 u56 56) u120 120)⟩,⟨⟨Z1193,Z6388,Z1193,Z1193⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7673 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3460,(R (R Z4890 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5541 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6674,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2577 49),Z3830⟩,⟨⟨Z360,Z5801,Z360,Z360⟩,⟨(R Z1920 u103 103),(R (R Z6862 u64 64) u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2836 u103 103) u120 120),(R Z4288 u84 84)⟩,⟨⟨Z959,Z6092,Z959,Z959⟩,⟨Z2179,(R (R Z7376 u64 64) u75 75),Z2179,Z2179⟩,(R Z3234 u64 64),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z1317,Z6436,Z1317,Z1317⟩,⟨(R u45 Z2385 45),Z7774,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3512,(R Z5253 u91 91)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5613 u56 56) u90 90) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1759,(R Z6723 u68 68),Z1759,Z1759⟩,(R u113 Z2615 113),Z3882⟩,⟨⟨(R u14 Z476 14),(R (R Z5871 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1969,(R (R Z6981 u24 24) u64 64),Z1969,Z1969⟩,(R Z2970 u60 60),(R Z4434 u90 90)⟩,⟨⟨(R u29 Z1057 29),Z6164,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z7511 u24 24) u64 64),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z3320,(R (R Z4719 u56 56) u120 120)⟩,⟨⟨(R u93 Z1486 93),(R Z6484 u24 24),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),Z7846,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3618,(R (R Z5308 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6578,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2516 113),Z3719⟩,⟨⟨Z270,(R (R (R Z5703 u56 56) u91 91) u120 120),Z270,Z270⟩,⟨Z1824,(R Z6800 u68 68),Z1824,Z1824⟩,Z2731,Z4030⟩,⟨⟨(R Z776 u75 75),(R Z6000 u68 68),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u39 Z2035 39),Z7165,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3037,(R Z4534 u96 96)⟩,⟨⟨Z1146,(R (R Z6292 u64 64) u75 75),Z1146,Z1146⟩,⟨(R u109 Z2319 109),(R Z7604 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3393,(R Z4850 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5504 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1594 93),Z6624,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2549 113),Z3767⟩,⟨⟨Z321,(R (R (R Z5749 u56 56) u96 96) u120 120),Z321,Z321⟩,⟨Z1847,(R (R (R Z6828 u24 24) u64 64) u68 68),Z1847,Z1847⟩,Z2785,Z4232⟩,⟨⟨Z906,Z6052,Z906,Z906⟩,⟨(R u109 Z2116 109),(R Z7326 u75 75),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3147 93) 109),Z4596⟩,⟨⟨Z1199,(R Z6398 u64 64),Z1199,Z1199⟩,⟨(R u45 Z2337 45),Z7735,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3465,Z4903⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5567,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1712,(R Z6686 u64 64),Z1712,Z1712⟩,(R u49 Z2587 49),Z3855⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5812 u56 56) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1940,(R Z6872 u68 68),Z1940,Z1940⟩,(R u49 Z2895 49),(R Z4318 u90 90)⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z6120,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z7391 u64 64) u75 75),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3259,(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R Z1330 u28 28),(R Z6448 u64 64),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7790 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3538,(R Z5261 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5634 u56 56) u90 90) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1763,(R Z6735 u68 68),Z1763,Z1763⟩,Z2644,Z3907⟩,⟨⟨Z528,(R Z5958 u68 68),Z528,Z528⟩,⟨Z1974,(R Z7026 u64 64),Z1974,Z1974⟩,(R u124 Z2983 124),(R (R (R Z4454 u56 56) u90 90) u120 120)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6186 u24 24) u74 74),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2243 44),Z7537,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3327,Z4783⟩,⟨⟨(R u93 Z1490 93),(R (R Z6492 u24 24) u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2482 u108 108),Z3633,(R (R Z5343 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1553,Z6586,Z1553,Z1553⟩,(R u113 Z2521 113),Z3732⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5713 u56 56) u96 96) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1828,(R (R Z6805 u64 64) u68 68),Z1828,Z1828⟩,(R Z2758 u56 56),Z4042⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z6012 u68 68),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R Z2056 u56 56),(R (R Z7282 u64 64) u74 74),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u124 (R u92 Z3082 92) 124),(R (R (R Z4540 u56 56) u96 96) u120 120)⟩,⟨⟨Z1164,(R Z6356 u24 24),Z1164,Z1164⟩,⟨(R u109 Z2323 109),Z7621,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3422,(R Z4858 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6658,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2553 113),Z3774⟩,⟨⟨(R Z348 u103 103),(R (R Z5770 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6843 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2802,Z4246⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z6068,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2136,(R Z7330 u75 75),Z2136,Z2136⟩,(R Z3181 u64 64),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z6404 u24 24),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2357 109),(R Z7747 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3493,(R Z5206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5577 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1736,(R Z6700 u64 64),Z1736,Z1736⟩,(R u49 Z2591 49),Z3868⟩,⟨⟨Z389,(R (R Z5843 u56 56) u120 120),Z389,Z389⟩,⟨Z1951,(R (R Z6877 u64 64) u68 68),Z1951,Z1951⟩,(R u113 Z2934 113),Z4336⟩,⟨⟨Z992,Z6138,Z992,Z992⟩,⟨(R u44 Z2197 44),(R Z7489 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3291 124),(R (R Z4693 u56 56) u120 120)⟩,⟨⟨(R Z1382 u28 28),(R Z6460 u24 24),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2411 109),(R Z7807 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3575,(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5646 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1799,(R (R Z6759 u68 68) u74 74),Z1799,Z1799⟩,(R Z2652 u60 60),Z3991⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5966 u68 68) u75 75),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u39 Z1983 39),(R Z7060 u75 75),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2997 u90 90),(R Z4479 u91 91)⟩,⟨⟨Z1105,(R Z6212 u74 74),Z1105,Z1105⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z7543,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,Z3335,(R Z4800 u90 90)⟩,⟨⟨(R u93 Z1496 93),Z6540,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2498 49),Z3642,(R (R Z5371 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1557 29),(R Z6599 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2525 49),Z3741⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5721 u56 56) u96 96) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u44 Z1832 44),(R Z6812 u68 68),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2770,(R Z4206 u91 91)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6022 u68 68),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2078 u103 103),(R Z7312 u75 75),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u124 (R u92 Z3091 92) 124),Z4556⟩,⟨⟨Z1180,Z6378,Z1180,Z1180⟩,⟨(R u109 Z2328 109),(R (R Z7659 u24 24) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3454,(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5536 u96 96),Z88,Z88⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6668,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2557 113),Z3800⟩,⟨⟨(R Z352 u103 103),(R (R Z5784 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z6855 u64 64) u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,Z2828,(R (R Z4270 u84 84) u96 96)⟩,⟨⟨Z941,Z6082,Z941,Z941⟩,⟨(R u44 Z2152 44),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3206,Z4654⟩,⟨⟨(R u29 Z1255 29),Z6426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2363 109),Z7761,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3500,(R (R Z5236 u90 90) u96 96)⟩⟩,⟨⟨⟨Z160,(R (R Z5599 u90 90) u96 96),Z160,Z160⟩,⟨Z1752,(R Z6712 u64 64),Z1752,Z1752⟩,(R u113 Z2605 113),Z3876⟩,⟨⟨(R Z402 u68 68),(R (R Z5858 u56 56) u120 120),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1963,(R (R Z6931 u64 64) u75 75),Z1963,Z1963⟩,Z2953,(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z6150,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z2215,Z7498,Z2215,Z2215⟩,(R (R Z3314 u96 96) u120 120),Z4702⟩,⟨⟨(R u29 Z1476 29),(R Z6472 u24 24),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),Z7835,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3614,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z5656 u91 91) u96 96),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1813 u103 103),(R (R Z6770 u68 68) u75 75),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2677 u84 84) u120 120),(R Z4006 u96 96)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5978 u68 68),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u39 Z1998 39),Z7089,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3018,(R Z4510 u91 91)⟩,⟨⟨Z1134,(R Z6238 u75 75),Z1134,Z1134⟩,⟨(R u45 Z2306 45),Z7554,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351,Z4812⟩,⟨⟨Z1500,Z6556,Z1500,Z1500⟩,(R u113 Z2507 113),Z3672,(R Z5376 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1505 29),(R Z6568 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2513 113),Z3688⟩,⟨⟨Z263,(R (R (R Z5689 u56 56) u91 91) u120 120),Z263,Z263⟩,⟨(R u44 Z1820 44),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2714 113),Z4023⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5994 u68 68),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z2030,Z7146,Z2030,Z2030⟩,(R u124 Z3030 124),(R Z4526 u96 96)⟩,⟨⟨Z1143,(R Z6272 u75 75),Z1143,Z1143⟩,⟨(R u109 Z2316 109),(R (R Z7577 u24 24) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372,(R (R Z4838 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5490 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1568 29),Z6612,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R u39 Z310 39),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1837,(R (R Z6819 u24 24) u68 68),Z1837,Z1837⟩,(R Z2781 u120 120),Z4218⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6030,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z2084 45),(R Z7322 u75 75),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3115 29) 45),Z4583⟩,⟨⟨Z1195,Z6392,Z1195,Z1195⟩,⟨(R u45 Z2334 45),(R Z7680 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462,(R (R Z4894 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5547 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6676,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2578 49),Z3845⟩,⟨⟨Z366,Z5802,Z366,Z366⟩,⟨Z1924,(R Z6869 u68 68),Z1924,Z1924⟩,(R (R Z2837 u103 103) u120 120),(R (R (R Z4298 u56 56) u84 84) u120 120)⟩,⟨⟨Z960,Z6096,Z960,Z960⟩,⟨(R Z2183 u108 108),(R Z7383 u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3235 u64 64),Z4666⟩,⟨⟨Z1327,Z6440,Z1327,Z1327⟩,⟨(R u45 Z2386 45),(R Z7775 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3521,(R (R (R Z5254 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5616 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1760,(R Z6725 u68 68),Z1760,Z1760⟩,(R u113 Z2616 113),Z3883⟩,⟨⟨(R u14 Z478 14),Z5935,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1971,Z7010,Z1971,Z1971⟩,(R u124 Z2973 124),(R Z4442 u90 90)⟩,⟨⟨Z1065,(R Z6166 u64 64),Z1065,Z1065⟩,⟨(R (R Z2238 u75 75) u108 108),Z7523,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3321,(R Z4773 u96 96)⟩,⟨⟨(R u93 Z1487 93),(R Z6486 u24 24),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2476 80),(R Z7848 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3619,(R (R Z5309 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5432 u90 90) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6580,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2517 113),Z3725⟩,⟨⟨Z283,(R (R (R Z5704 u56 56) u91 91) u120 120),Z283,Z283⟩,⟨Z1825,(R Z6801 u68 68),Z1825,Z1825⟩,Z2734,(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z6006 u68 68),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u39 Z2037 39),(R (R (R Z7187 u64 64) u74 74) u75 75),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3042,(R (R (R Z4537 u56 56) u96 96) u120 120)⟩,⟨⟨Z1147,Z6350,Z1147,Z1147⟩,⟨(R u109 Z2320 109),Z7606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3395,(R Z4852 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5505 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1595 93),(R Z6627 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2550 113),Z3769⟩,⟨⟨Z340,(R Z5752 u96 96),Z340,Z340⟩,⟨Z1850,(R Z6839 u68 68),Z1850,Z1850⟩,(R Z2786 u120 120),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z907,(R Z6054 u24 24),Z907,Z907⟩,⟨(R u109 Z2121 109),(R Z7327 u75 75),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4600⟩,⟨⟨Z1200,(R Z6399 u64 64),Z1200,Z1200⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7740 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3467,(R (R Z5197 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5568 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1733,(R Z6687 u64 64),Z1733,Z1733⟩,(R u49 Z2588 49),Z3857⟩,⟨⟨Z382,(R (R Z5813 u56 56) u120 120),Z382,Z382⟩,⟨Z1943,(R (R Z6873 u64 64) u68 68),Z1943,Z1943⟩,(R u49 Z2908 49),(R Z4326 u96 96)⟩,⟨⟨(R Z985 u84 84),(R Z6124 u24 24),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z2187 u74 74),(R (R Z7394 u64 64) u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3260,Z4687⟩,⟨⟨Z1376,(R Z6454 u24 24),Z1376,Z1376⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7796 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3559,(R Z5263 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5638 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1765,(R (R Z6736 u24 24) u68 68),Z1765,Z1765⟩,(R (R Z2649 u56 56) u60 60),(R Z3911 u84 84)⟩,⟨⟨Z531,(R Z5960 u68 68),Z531,Z531⟩,⟨Z1975,Z7029,Z1975,Z1975⟩,(R u124 Z2984 124),(R Z4462 u90 90)⟩,⟨⟨Z1091,(R (R Z6188 u24 24) u74 74),Z1091,Z1091⟩,⟨(R u44 Z2247 44),Z7540,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3328,(R Z4789 u84 84)⟩,⟨⟨(R u93 Z1491 93),Z6534,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2491 49),Z3635,(R (R (R Z5352 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5454 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1554 29),Z6588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2522,Z3733⟩,⟨⟨(R Z295 u78 78),(R Z5715 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u44 Z1829 44),(R (R Z6806 u24 24) u68 68),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2760 u56 56),Z4043⟩,⟨⟨Z830,(R Z6014 u68 68),Z830,Z830⟩,⟨Z2067,(R Z7285 u74 74),Z2067,Z2067⟩,(R u124 Z3083 124),(R Z4546 u96 96)⟩,⟨⟨Z1165,Z6362,Z1165,Z1165⟩,⟨(R u109 Z2324 109),(R Z7622 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3427,Z4859⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5527 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6660,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2554 113),Z3793⟩,⟨⟨(R Z349 u103 103),Z5773,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1867 u68 68),(R (R Z6847 u64 64) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u39 Z2804 39),Z4248⟩,⟨⟨(R Z932 u84 84),Z6070,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z2140 44),(R (R Z7331 u64 64) u75 75),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R Z3182 u64 64),Z4615⟩,⟨⟨(R (R Z1251 u96 96) u120 120),Z6412,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u109 Z2358 109),Z7754,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495,(R Z5207 u84 84)⟩⟩,⟨⟨⟨Z147,(R (R Z5582 u56 56) u120 120),Z147,Z147⟩,⟨Z1749,(R Z6707 u64 64),Z1749,Z1749⟩,(R u113 Z2602 113),Z3873⟩,⟨⟨(R u80 Z393 80),Z5846,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1956,(R (R Z6882 u64 64) u68 68),Z1956,Z1956⟩,(R u113 Z2939 113),Z4343⟩,⟨⟨Z993,Z6140,Z993,Z993⟩,⟨(R u44 Z2198 44),Z7493,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3293,(R (R Z4694 u56 56) u120 120)⟩,⟨⟨(R Z1383 u28 28),(R Z6462 u24 24),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2412 109),Z7810,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3589,Z5278⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5648 u56 56) u90 90) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1800,(R (R (R Z6763 u64 64) u68 68) u74 74),Z1800,Z1800⟩,(R (R Z2653 u56 56) u60 60),Z3995⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5968 u68 68) u75 75),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1984 39),(R (R Z7067 u64 64) u75 75),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2999,(R Z4486 u91 91)⟩,⟨⟨Z1114,(R Z6214 u74 74),Z1114,Z1114⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z7544,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,Z3337,(R Z4802 u96 96)⟩,⟨⟨(R u93 Z1497 93),Z6548,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2502 49),Z3644,(R (R Z5372 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5469 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1564 29),(R Z6600 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2526 49),Z3756⟩,⟨⟨(R Z299 u78 78),(R Z5724 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u44 Z1833 44),(R Z6813 u68 68),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2777,(R Z4210 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6024 u68 68),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7314 u75 75),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 (R u92 Z3093 92) 124),Z4566⟩,⟨⟨Z1181,Z6380,Z1181,Z1181⟩,⟨(R u45 Z2330 45),(R Z7661 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455,Z4875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5537 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6670 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2558 113),Z3811⟩,⟨⟨Z353,(R (R Z5785 u56 56) u120 120),Z353,Z353⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6857 u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2831,(R Z4275 u84 84)⟩,⟨⟨Z944,Z6084,Z944,Z944⟩,⟨Z2156,(R Z7357 u75 75),Z2156,Z2156⟩,Z3207,(R (R Z4657 u56 56) u120 120)⟩,⟨⟨Z1278,Z6428,Z1278,Z1278⟩,⟨Z2382,(R Z7767 u64 64),Z2382,Z2382⟩,Z3503,(R Z5242 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5601 u90 90) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1753,(R Z6717 u68 68),Z1753,Z1753⟩,(R u113 Z2612 113),Z3878⟩,⟨⟨(R u1 Z408 1),(R (R Z5859 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1966,(R Z6947 u24 24),Z1966,Z1966⟩,Z2964,Z4413⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z6154,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z2229,(R Z7500 u64 64),Z2229,Z2229⟩,Z3317,(R (R Z4714 u56 56) u120 120)⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),(R Z6474 u24 24),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2435,(R Z7841 u64 64),Z2435,Z2435⟩,Z3615,(R (R Z5299 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R (R (R Z5659 u56 56) u91 91) u96 96) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1814 u103 103),(R (R Z6771 u68 68) u75 75),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2682 49),(R Z4007 u96 96)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5980 u68 68),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u39 Z1999 39),Z7101,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z3020 u60 60),(R Z4514 u96 96)⟩,⟨⟨Z1136,(R Z6244 u75 75),Z1136,Z1136⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7555,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3352,(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u29 Z1501 29),Z6560,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2509 113),Z3675,(R (R (R Z5378 u56 56) u84 84) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18566 ok18566)
