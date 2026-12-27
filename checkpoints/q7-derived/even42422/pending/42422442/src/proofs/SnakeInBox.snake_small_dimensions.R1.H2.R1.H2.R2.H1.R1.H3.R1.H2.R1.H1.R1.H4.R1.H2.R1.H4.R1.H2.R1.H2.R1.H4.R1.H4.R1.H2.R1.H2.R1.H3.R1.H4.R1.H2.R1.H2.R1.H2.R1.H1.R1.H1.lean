import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 8264952078723155656732) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306960629957) (lf 15033172046) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 9002749776382260445198) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268778631) (lf 1080971124496269356) (lf 10268778631) (lf 10268778631)) (node (lf 16308920467) (lf 918821190503039006) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406084) (lf 936833944576983060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300533) (lf 118757322850326) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46731190542357) (lf 639043) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1071965573368102982) (lf 2056415) (lf 2056415)) (node (lf 211114554949696) (lf 107764488110136) (lf 211114554949696) (lf 211114554949696))) (node (node (lf 12416393365) (lf 810731500642664472) (lf 12416393365) (lf 12416393365)) (node (lf 117111747289221) (lf 12885491776) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 8707691939896383438856) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 7969930296323065118788) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 89620398800920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 10469572636) (lf 7046733833) (lf 7046733833)) (node (lf 44535523156041) (lf 131955757547606) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590573) (lf 82473304375316) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 1008905283517022260) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447573) (lf 123155906297886) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1130511269750145062) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 91270471270436) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 14362632278) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 78074452492296) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 118760544075846) (lf 3178765) (lf 3178765))) (node (node (lf 10478020865789331144716) (lf 83568118792216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1035945575395639430) (lf 9298113881832055013440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645)) (node (lf 3457357) (lf 9002947965552190685254) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074117765) (lf 864780749122306076) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238057828838834188) (lf 117658213859356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 1130517864806744072) (lf 1728595) (lf 1728595)) (node (lf 131957436235950) (lf 101165002326036) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 43432789794823) (lf 1008913531800387648) (lf 43432789794823) (lf 43432789794823)) (node (lf 16577355943) (lf 8265006130714777223212) (lf 16577355943) (lf 16577355943)) (node (lf 53332287348809) (lf 15570526312) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896681) (lf 7305739405685070168100) (lf 16577896681) (lf 16577896681))) (node (node (lf 10671546515) (lf 16913031292) (lf 10671546515) (lf 10671546515)) (node (lf 16980091053) (lf 1008905279020531764) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 7674521149379438624776) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 130857453863016) (lf 3490077) (lf 3490077))) (node (node (lf 12953313437) (lf 116558433779736) (lf 12953313437) (lf 12953313437)) (node (lf 48933166948361) (lf 13690830920) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 7969660049559096819724) (lf 7986798663) (lf 7986798663)) (node (lf 3359067) (lf 9003056057440805912656) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 918823944785068062) (lf 4765048839) (lf 4765048839)) (node (lf 105015105872015) (lf 95668115193886) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762089264516544363790356) (lf 16845488142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 7674737328758622568468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1712271) (lf 138549404860488) (lf 1712271) (lf 1712271)) (node (lf 12416622745) (lf 7896161321232462676012) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 891820486613844036) (lf 14564368537) (lf 14564368537)) (node (lf 2072827) (lf 9002983975657512042532) (lf 2072827) (lf 2072827))) (node (node (lf 48929945329673) (lf 7527046284777389129752) (lf 48929945329673) (lf 48929945329673)) (node (lf 565315) (lf 116560312827956) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 9002758780282980319240) (lf 15101272273) (lf 15101272273)) (node (lf 3391797) (lf 8781541992974418231352) (lf 3391797) (lf 3391797))) (node (node (lf 352291) (lf 7084324429206577840156) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 13690847308) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 134149814779916) (lf 16175145191) (lf 16175145191)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 864776895597117468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 8265105231896812109908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 127552879132686) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597722763) (lf 13087637548) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 8265060166213724373022) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1071941933398343700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781667380) (lf 7969822184643240591382) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 99516071190675) (lf 1008922875703066708) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 11677532206) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1130531063778312272) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 127555697705016) (lf 3219847) (lf 3219847))) (node (node (lf 12416393353) (lf 8855247886883911794712) (lf 12416393353) (lf 12416393353)) (node (lf 1026932878448541828) (lf 8265060184905422045248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 9076734940747651481668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 954852741401444376) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 9298077833243826683932) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 138553498501216) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 7969669061156398088212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 12080144436) (lf 11610988677) (lf 11610988677)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 1130533259983028262) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705544077493) (lf 9002758795676143108132) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230220957683957892) (lf 1080987068958376032) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074909) (lf 7527136372163099492404) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 81372987424776) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 134153707094086) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 1134990677303164952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259987013) (lf 9298122889031309770816) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 9076734907762302648328) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 8781623065464292442182) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 107212853329948) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 131951865233436) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 127553281785876) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961593105864873598982) (lf 12885450816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 855785096216887446) (lf 918828887084433452) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332287332377) (lf 15973179502) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580633) (lf 9002839860469435924516) (lf 16443580633) (lf 16443580633))) (node (node (lf 118208171532423) (lf 702645109585575960) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 918833285265195060) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 6125057697579801018376) (lf 15101321431) (lf 15101321431)) (node (lf 3440927) (lf 134156257230956) (lf 3440927) (lf 3440927))) (node (node (lf 1581215) (lf 8855446045267516456984) (lf 1581215) (lf 1581215)) (node (lf 57729796874249) (lf 963886874261880904) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 6789140486433576091660) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 8707908156658962727000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 810734799580200990) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400518164) (lf 936833944174329870) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507124990160) (lf 8560226080294565445652) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1712265) (lf 954875276826345539) (lf 1712265) (lf 1712265)) (node (lf 12953526453) (lf 116559775957036) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 972885279906660420) (lf 761931) (lf 761931)) (node (lf 8389566573) (lf 107763280150566) (lf 8389566573) (lf 8389566573))) (node (node (lf 10330573028832560988180) (lf 8264916047727113371672) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 114358336749576) (lf 827459) (lf 827459)) (node (lf 3522869) (lf 8707800052675719594040) (lf 3522869) (lf 3522869))) (node (node (lf 1400995) (lf 8855211860285916020764) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114947140) (lf 117661435084876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 9002839847275296391180) (lf 7449976939) (lf 7449976939)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3211649) (lf 1204359) (lf 1204359)) (node (lf 3825524773) (lf 8855301932278463594524) (lf 3825524773) (lf 3825524773)) (node (lf 61028331806791) (lf 9298167936022699835476) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307900154029) (lf 8560172033800502018062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155085) (lf 11677491246) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 1008893184392675358) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 828747553654112278) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549875) (lf 8560172038198548529174) (lf 16980549875) (lf 16980549875))) (node (node (lf 117110136283283) (lf 1135023665269669972) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466523) (lf 963865983540903982) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 1130531064315183192) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211))) (node (node (lf 7969822186296669536392) (lf 7527136356769936703512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 47834058006599) (lf 954868679756595264) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 9002893888271801679880) (lf 7047258181) (lf 7047258181)) (node (lf 3260743) (lf 8707908145663846449220) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 1080971123154092056) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 1080949679992717340) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192781) (lf 1130485978969063432) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 6789140490831622602772) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758734477) (lf 918839888039215168) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 13154607172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 205616661282918) (lf 114360215797796) (lf 205616661282918) (lf 205616661282918))) (node (node (lf 17044108140551) (lf 15033983072) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107741) (lf 8265006135112823734324) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 7674512142180183867400) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 129756331606096) (lf 3326231) (lf 3326231))) (node (node (lf 8117414155484147122316) (lf 9298077831044803428376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 123158187999296) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 9002983960264349253640) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 9003056051943247773766) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1543577607) (lf 1134992876326379548) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 7527046288075924013086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 1130481581190922252) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 7231952420594004721684) (lf 7584211025) (lf 7584211025))) (node (node (lf 96217938911371) (lf 5235081251) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974287171734) (lf 1080958476085690412) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691792317210304249880) (lf 16510050422) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135256306680024) (lf 8707745998485074772004) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1253401) (lf 8855139800492854706200) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 112162266251316) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 7969876246530466807864) (lf 3260709) (lf 3260709))) (node (node (lf 1581213) (lf 131951596797976) (lf 1581213) (lf 1581213)) (node (lf 1663051) (lf 14362001480) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 91268860657676) (lf 16040911047) (lf 16040911047)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 878297596391964716) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 98966650126366) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1071941932995690510) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 90170020102166) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 1080976073842098252) (lf 10134659219) (lf 10134659219)) (node (lf 1007677) (lf 9298167914032467279916) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1130534361507938372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054572732) (lf 127554489745446) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 84122774184073) (lf 6641611576436974796824) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 138550545711156) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 130851011411976) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 9002983986652628320312) (lf 3506491) (lf 3506491))) (node (node (lf 3020201989) (lf 7895990175650529263644) (lf 3020201989) (lf 3020201989)) (node (lf 100344827939107644646129676) (lf 9298239989218691383372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 81373390077966) (lf 15906726059) (lf 15906726059)) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 810731499300347928) (lf 1335435) (lf 1335435)) (node (lf 7046897703) (lf 85767142047772) (lf 7046897703) (lf 7046897703)) (node (lf 100949364644900102929465414) (lf 138552693194836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 8560226076996030562318) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217674757) (lf 107214463942708) (lf 42334217674757) (lf 42334217674757)) (node (lf 93091568025198314593222676) (lf 8265105202209998159902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 11007123492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 8560181045397803286550) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056347) (lf 8855392014166615818286) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 76974940848136) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 8265006119719660945432) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 12885540928) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 8560181037701221892104) (lf 7852564549) (lf 7852564549)) (node (lf 3457353) (lf 7969930297422576746566) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 8855392004271011168284) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 131957436268774) (lf 8707601874500905631764) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7527046286980775231620) (lf 954870336271843392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416508055) (lf 864785691287486508) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 13959913552) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 130852890460196) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 16107724912) (lf 10268893331) (lf 10268893331)) (node (lf 12685058221) (lf 918833285130944564) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 82472499068936) (lf 16980353181) (lf 16980353181)) (node (lf 3375389) (lf 129756868477016) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777399822) (lf 10201186328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852101) (lf 954875276826345544) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 9076842994153359736840) (lf 7047274567) (lf 7047274567)) (node (lf 3408215) (lf 8707836094666878156880) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617368583) (lf 13087506460) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 94568603549726) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 1130512367516958732) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584161873) (lf 7305793440084505690132) (lf 7584161873) (lf 7584161873))) (node (node (lf 1171597) (lf 116561319460936) (lf 1171597) (lf 1171597)) (node (lf 35737953542169) (lf 8265060173910305767468) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509721) (lf 972878684984377400) (lf 123709622509721) (lf 123709622509721)) (node (lf 135255501242552) (lf 8560181053094384680996) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 31337759301641) (lf 86871619387416) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 7896161325630509187124) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 7674593206973476683784) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 7674737348549831868472) (lf 3457325) (lf 3457325))) (node (node (lf 1843393) (lf 8264852999531353325596) (lf 1843393) (lf 1843393)) (node (lf 1053954476615417994) (lf 16107044936) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 114358605185036) (lf 15503777959) (lf 15503777959)) (lf 3195235))) (node (node (node (lf 1122313) (lf 107213927022636) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 10403086356) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 91269531746326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 138550008840236) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 972886381565771846) (lf 2056413) (lf 2056413)) (node (lf 8389533761) (lf 8707745999584586399782) (lf 8389533761) (lf 8389533761))) (node (node (lf 101715094462601) (lf 8264925054926368129048) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 963875879145504832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 7305739390291907379208) (lf 1990887) (lf 1990887)) (node (lf 3440961) (lf 8560181070686570725444) (lf 3440961) (lf 3440961))) (node (node (lf 125906229502117) (lf 7084360458003596869660) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 14227767374) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712109) (lf 6789140487533087719438) (lf 62129722712109) (lf 62129722712109)) (lf 3342711))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 9297969746852769595420) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 1135039055815114830) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 107761669537806) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268778629) (lf 1135014320024813612) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 1008893184392626206) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 936830094608564244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 130851950936086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 1597518) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548443) (lf 8855301942174068244526) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1130534361642156102) (lf 1826971) (lf 1826971)) (node (lf 211113749512256) (lf 108863999754296) (lf 211113749512256) (lf 211113749512256))) (node (node (lf 14563877013) (lf 810731501045317656) (lf 14563877013) (lf 14563877013)) (node (lf 125908377182341) (lf 918839882334961728) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925283) (lf 8781478916191355863048) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 8560226106682844512324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 107212584845336) (lf 1089541) (lf 1089541)) (node (lf 7046897673) (lf 7822338307344378200092) (lf 7046897673) (lf 7046897673)) (node (lf 53331750412365) (lf 138552827412566) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 6789077440436839301140) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472331) (lf 1080962877555081268) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 9298239963929923944478) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1130512369261789222) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443416757) (lf 6789149506826970382372) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575901) (lf 131953073193006) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 7231763262812585050120) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 127556637229126) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 954846689523990552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035945575395639430) (lf 116561118134336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477)) (node (lf 3539277) (lf 9076734941847163109446) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221601413) (lf 878307490923020316) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 9298167905236374257692) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839167571) (lf 972862740790706184) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 107762072190996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43433863667727) (lf 1135012670153392192) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577454247) (lf 8855301941074556616748) (lf 16577454247) (lf 16577454247)) (node (lf 53332287348761) (lf 16846225512) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798361) (lf 7969822192339821985828) (lf 16577798361) (lf 16577798361))) (node (node (lf 118208171532435) (lf 6420169582758764707864) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091037) (lf 1080962874132201524) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 7969669054559328321544) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 134155988795496) (lf 3522845) (lf 3522845))) (node (node (lf 15100797085) (lf 8855401009271242670104) (lf 15100797085) (lf 15100797085)) (node (lf 57729259970569) (lf 117653516173384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 6051207673089068548108) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 9076843033735778336848) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 954852741804097566) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 7084360459103108497438) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 828747553117241358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 7969885233938512265236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1155209) (lf 589891) (lf 1155209) (lf 1155209)) (node (lf 1515701) (lf 8265096202707324796972) (lf 1515701) (lf 1515701)) (node (lf 15101272217) (lf 1130512371275055172) (lf 15101272217) (lf 15101272217)) (node (lf 2056435) (lf 9076770951952484466724) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846101) (lf 774702704026288152) (lf 48932092846101) (lf 48932092846101)) (node (lf 581699) (lf 8855401024664405458996) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 101164197019656) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 9002902921859335503928) (lf 3424565) (lf 3424565))) (node (node (lf 417827) (lf 7527046286976412385308) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 7231952416195958210572) (lf 16175145189) (lf 16175145189)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 7822284264148849655836) (lf 11745419399) (lf 11745419399)) (node (lf 8707854109071898132620) (lf 8855401042256591503444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 7305793436785970806798) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624254603) (lf 95668450951214) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 8855355976573503766558) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1130534358286712852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 8707691947592964833302) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 1008922871206674499) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564827) (lf 7822338317239982850094) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1071971070926241872) (lf 2056395) (lf 2056395)) (node (lf 3260675) (lf 129754720993336) (lf 3260675) (lf 3260675))) (node (node (lf 14563877001) (lf 9297969744653746339864) (lf 14563877001) (lf 14563877001)) (node (lf 1026937276495052932) (lf 8855355995265201438784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 7969876220142187741192) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8560262135479863541828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 954870333587488792) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 112160655638556) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 138554572243056) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855504637150434525356) (lf 8559964871516177481748) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 13087703092) (lf 13758472325) (lf 13758472325)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1130537658029604902) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 101166076067876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957885309060) (lf 1135030264486920288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107765) (lf 864790089736650804) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 6789068426640514777096) (lf 16980386013) (lf 16980386013)) (node (lf 3195157) (lf 135253218738246) (lf 3195157) (lf 3195157))) (node (node (lf 10537312397) (lf 10201137176) (lf 10537312397) (lf 10537312397)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 8560262102494514708488) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 9002983994349209714758) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7231862348606289805445) (lf 954852741669879836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 138548935098396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 13087801408) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974287270054) (lf 954857684640268332) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48933972287513) (lf 16846274670) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443580601) (lf 7305793448880598712356) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429708439) (lf 702645109988229144) (lf 14429708439) (lf 14429708439)) (node (lf 4362592287) (lf 7822338320538517733428) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 90169080578056) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 135255768875116) (lf 3473695) (lf 3473695))) (node (node (lf 1843359) (lf 9298167903037351002136) (lf 1843359) (lf 1843359)) (node (lf 57730333745161) (lf 1008922871206674504) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 7305649320498383061004) (lf 15638257863) (lf 15638257863)) (node (lf 3375457) (lf 8781695132953935151192) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134610055) (lf 10603749406) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260750) (lf 7822230222052832739358) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530437) (lf 1130517865209397262) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124957392) (lf 8707800032884510294036) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 114358739894408) (lf 954875284275494988) (lf 114358739894408) (lf 114358739894408)) (node (lf 12416622745) (lf 8265105209906579554348) (lf 12416622745) (lf 12416622745)) (node (lf 1007709) (lf 1130522266879852612) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 108862791794726) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10330573028832560988168) (lf 8855211858086892765208) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 118756383326216) (lf 942147) (lf 942147)) (node (lf 3359035) (lf 8781587028970692018232) (lf 3359035) (lf 3359035))) (node (node (lf 1466531) (lf 9297933718055750565916) (lf 1466531) (lf 1466531)) (node (lf 100344237589254090412032012) (lf 8855446073854818779212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 109412288176133265261412394) (lf 8560172032700990390284) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3244417) (lf 1335431) (lf 1335431)) (node (lf 2617548809) (lf 9298023790048298139676) (lf 2617548809) (lf 2617548809)) (node (lf 44535523106831) (lf 123159530176596) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 7674737325460087685134) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957888523) (lf 864790095440904244) (lf 24740957888523) (lf 24740957888523)) (node (lf 93089501971846011145191444) (lf 10603839518) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 1130504671606538262) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662549) (lf 8707745990788493377558) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190661) (lf 1135023667417153620) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056371) (lf 1008901980485697582) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 1130533264412213352) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251))) (node (node (lf 237595) (lf 864774696573861912) (lf 237595) (lf 237595)) (node (lf 56630687948871) (lf 963875879145553984) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 9076680864566774104072) (lf 7852630117) (lf 7852630117)) (node (lf 3293511) (lf 9003056050843736145988) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 1134996726496591896) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 10469621788) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1130494775062216712) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 7231862348601457147924) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95118293049477) (lf 918841539252813888) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 7896017206044386557996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 16845930564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1684411689229664342) (lf 118758262374436) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 47830836387863) (lf 1135039060579942512) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559221) (lf 8855301945472603127860) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 7969660047360073564168) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 130855843250256) (lf 3408153) (lf 3408153))) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 131954281152576) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 8707908112678497615880) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473749) (lf 9076843028238220197958) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2617319431) (lf 10469269532) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 8264916051025648255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929188018558074372242) (lf 10403020812) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 7305739396888977145876) (lf 7584194665) (lf 7584194665))) (node (node (lf 96217938911367) (lf 10939383880) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989973884518550) (lf 1135001672419442732) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123709622509781) (lf 16846340214) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306679992) (lf 9002893903664964468772) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 13745439023113) (lf 9297861658262689251352) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 963869282075787316) (lf 1564847) (lf 1564847)) (node (lf 6510338137) (lf 9002749773083725561864) (lf 6510338137) (lf 6510338137)) (node (lf 3309861) (lf 8560172056890246201400) (lf 3309861) (lf 3309861))) (node (node (lf 1843357) (lf 138548666662936) (lf 1843357) (lf 1843357)) (node (lf 5302231115) (lf 1080987063388209224) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 810742501865848876) (lf 13355901063) (lf 13355901063)) (node (lf 3557187603) (lf 864777994706092062) (lf 3557187603) (lf 3557187603)) (node (lf 121510599237829) (lf 1130534357884059662) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662547) (lf 7231862349700968775702) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 1135019269370642508) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130537660042870852) (lf 1827037) (lf 1827037)) (node (lf 1139548160517701820) (lf 8560118003799113007142) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268893321) (lf 7084333434206809341976) (lf 10268893321) (lf 10268893321)) (node (lf 46734412161093) (lf 918839882200711232) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 134149546344456) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 9003074058645175894072) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338053) (lf 8264925057125391384604) (lf 29140078338053) (lf 29140078338053)) (node (lf 100344827939109294114897932) (lf 131955086458956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 6051207674188580175886) (lf 16040943819) (lf 16040943819)) (lf 3211639)))) (node (node (node (node (lf 1597579) (lf 810737553325326360) (lf 1597579) (lf 1597579)) (node (lf 7046750217) (lf 954848888547246108) (lf 7046750217) (lf 7046750217)) (node (lf 100948774286038799349235726) (lf 9298167937122211463254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 8560262105793049591822) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217805837) (lf 954862087988478004) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 8855401012569777553438) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 16845668388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549845) (lf 7969930271034297679894) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670533) (lf 1080981571400237142) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150015983770) (lf 116559910174766) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 6789032397843495747592) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 130855037943876) (lf 3178761) (lf 3178761))) (node (node (lf 1269907) (lf 8855301930079440338968) (lf 1269907) (lf 1269907)) (node (lf 126458200121538) (lf 7896161332227578953792) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564517) (lf 8707754990291166740488) (lf 7852564517) (lf 7852564517)) (node (lf 3375437) (lf 8560226107782356140102) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 9298113862040845713436) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16174948557) (lf 1130511267736879112) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 9002749779680795328532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 963875884313002048) (lf 1171471) (lf 1171471)) (node (lf 16577405095) (lf 7527136367765052981292) (lf 16577405095) (lf 16577405095)) (node (lf 53332287348821) (lf 16846028880) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 134151425392676) (lf 2023655) (lf 2023655))) (node (node (lf 118207768879251) (lf 16912449571) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 98961281581108) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 6789077433839769534472) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 130856380121176) (lf 3391773) (lf 3391773))) (node (node (lf 10671546511) (lf 8265096191712208519192) (lf 10671546511) (lf 10671546511)) (node (lf 57729796874309) (lf 963882476215304264) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 9003074032256896827400) (lf 7047274535) (lf 7047274535)) (node (lf 3424599) (lf 8781623070961850581072) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 810737553727979550) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 7084333437505344225310) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972254741) (lf 1130531059214909452) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 7674728321559367811092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026924173) (lf 117658683621448) (lf 14026924173) (lf 14026924173)) (node (lf 3825639449) (lf 112161729380396) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 1130531062167699512) (lf 14564384921) (lf 14564384921)) (node (lf 134155989614776) (lf 9002902910864219226148) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 48929945346057) (lf 6420241640352802766872) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702584) (lf 8265096207105371308084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 7969741112153366380552) (lf 15101321425) (lf 15101321425)) (node (lf 3457327) (lf 7969885253729721565240) (lf 3457327) (lf 3457327))) (node (node (lf 1008911880251736216) (lf 8855148809891132719132) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1679437) (lf 16912449608) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 118756651761676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260771))) (node (node (node (lf 1677795335) (lf 918828892922937388) (lf 1677795335) (lf 1677795335)) (node (lf 16308936883) (lf 8265006123018195828766) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 9933119508) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 107762206408726) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 116561319460942) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 7896017207143898185774) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 1130522267014070342) (lf 1810587) (lf 1810587)) (node (lf 8389402689) (lf 7969930279830390702118) (lf 8389402689) (lf 8389402689))) (node (node (lf 119307280507017) (lf 8855220865286147522584) (lf 119307280507017) (lf 119307280507017)) (node (lf 97926681115941660810297348) (lf 1008911876090298432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 8707755023276515573828) (lf 3506497) (lf 3506497))) (node (node (lf 125906229436549) (lf 810733699665920028) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301381) (lf 1080981565829988430) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792478797) (lf 7231862345302922264590) (lf 68726792478797) (lf 68726792478797)) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 16107044942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 114358739402766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83572078723204) (lf 11544059948) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339638579237) (lf 1134993975838048286) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 1130517865612050452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781798484) (lf 7305739397988488773654) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46732801187861) (lf 963886879429279828) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 9298023799943902789678) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 972891879123910736) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 114361557975096) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 7896017195049270280216) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026937276964839618) (lf 7822338327135587500096) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990851) (lf 9002839845076273135624) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 8707800059272789360708) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 918823944382414872) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8265060165114212745244) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 9298240000213807661152) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127393965) (lf 7305586274501646270484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093899) (lf 1135006073083625524) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 131951999451166) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1130522264866586662) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 7231871364596804927524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230220957885309074) (lf 14362894422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389140541) (lf 138550143057966) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 7969633025762309292040) (lf 8389369885) (lf 8389369885)) (node (lf 3162383) (lf 129755660517446) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606868) (lf 963853888912949272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535120453701) (lf 8265105220901695832128) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 8781587002582412951560) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 8560262136579375169606) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074183301) (lf 89620667236380) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 123155772080156) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151123) (lf 1130522262853320712) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 114359142055956) (lf 1974385) (lf 1974385))) (node (node (lf 9961593097067773902854) (lf 1135014321366990912) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16577454231) (lf 9298023798844391161900) (lf 16577454231) (lf 16577454231)) (node (lf 48934106505241) (lf 15838961772) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577798329) (lf 8560118002699601379364) (lf 16577798329) (lf 16577798329))) (node (node (lf 14429642899) (lf 6641530511643681980440) (lf 14429642899) (lf 14429642899)) (node (lf 9298023808193998979228) (lf 1135006070465953844) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 8559964864919107715080) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 135255500439656) (lf 3359007) (lf 3359007))) (node (node (lf 1302681) (lf 9298122867041077215256) (lf 1302681) (lf 1302681)) (node (lf 57730333810761) (lf 131948912164936) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 6125057699778824273932) (lf 6912794663) (lf 6912794663)) (node (lf 3473755) (lf 9003083079038570184784) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10134560903) (lf 963859941058854942) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 810734799177547806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974708232082422267924) (lf 891797947900542990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507124990184) (lf 8560181044298291658772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14026907785) (lf 1597512) (lf 14026907785) (lf 14026907785)) (node (lf 1581241) (lf 8855392013067104190508) (lf 1581241) (lf 1581241)) (node (lf 1008925627905638552) (lf 1130517868833275972) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056427) (lf 9003074047650059616292) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846089) (lf 7822194189957278826520) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 117659824472116) (lf 614467) (lf 614467)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (node (lf 3473717) (lf 7969930289725995352120) (lf 3473717) (lf 3473717))) (node (node (lf 1351843) (lf 7895981168451274506268) (lf 1351843) (lf 1351843)) (node (lf 59928820162573) (lf 8855392030659290234956) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957033582820) (lf 7674674273965792755724) (lf 131957033582820) (lf 131957033582820)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 7896071240443822080028) (lf 15503581351) (lf 15503581351)) (node (lf 8707854107422429315212) (lf 117661971955796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 7674728318260832927758) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624270987) (lf 1008901984982138926) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 9298077834343338311710) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1130494776001740822) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 7305793441184017317910) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516339626131) (lf 1008922877850550356) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 8265060175009817395246) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1071971068778758224) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 130854232637496) (lf 3293443) (lf 3293443))) (node (node (lf 14564139161) (lf 98966247473176) (lf 14564139161) (lf 14564139161)) (node (lf 8412670172895966150788) (lf 9298077853035035983936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 8560172030501967134728) (lf 7315726437) (lf 7315726437)) (node (lf 3211591) (lf 8707836088069808390212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 954848888547295260) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 1130481580922486792) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 6125057704176870785044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11611119757) (lf 105564055601216) (lf 11611119757) (lf 11611119757)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 12349300792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 107763145932836) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 7822284277342989189172) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 7231790284410349322248) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 118761215164496) (lf 3277077) (lf 3277077))) (node (node (lf 12684861589) (lf 8265060162915189489688) (lf 12684861589) (lf 12684861589)) (node (lf 48933703852103) (lf 8855446067257749012544) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 8707836055084459556872) (lf 16443547845) (lf 16443547845)) (node (lf 3375445) (lf 8707908146763358076998) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 963859940924637212) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 7084324430306089467934) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 1130537656016338952) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 130851816718356) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222791) (lf 112155286896675) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974287270038) (lf 963864884029227052) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287234073) (lf 16375832692) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443449529) (lf 7969876235535350530084) (lf 16443449529) (lf 16443449529))) (node (node (lf 14429642887) (lf 7895909108658213191704) (lf 14429642887) (lf 14429642887)) (node (lf 4228243487) (lf 8265060178308352278580) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 6789140484234552836104) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 7305793459875714990136) (lf 3490079) (lf 3490079))) (node (node (lf 1286297) (lf 123155503644696) (lf 1286297) (lf 1286297)) (node (lf 99135164195684672269221896) (lf 1080980466318344264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 8707601870102859120652) (lf 15638257831) (lf 15638257831)) (node (lf 3408225) (lf 9003074076237361938520) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 7896017198347805163550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 1130531059349127182) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506990739664) (lf 8560262109091584475156) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1204243) (lf 1008918477656555596) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 117659287601196) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1130531062973005892) (lf 778323) (lf 778323)) (node (lf 1139548161054703836) (lf 114360350015526) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330573028832560971784) (lf 9297933715856727310360) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1663171) (lf 9298239976024551850036) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 127552476479496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 9002947957855609290808) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 9298167931624653324364) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 8560262104693537964044) (lf 16040960235) (lf 16040960235)) (lf 3195253)))) (node (node (node (node (lf 1597575) (lf 734172511369134104) (lf 1597575) (lf 1597575)) (node (lf 7046750245) (lf 105563585773596) (lf 7046750245) (lf 7046750245)) (node (lf 61028331806735) (lf 9298239993616737894484) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 7969885230639977381902) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42333143932939) (lf 878307492533633076) (lf 42333143932939) (lf 42333143932939)) (node (lf 93091568025198314593337380) (lf 8855392005370522796062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 1130511268676403222) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 7674737329858134196246) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235077) (lf 14228414548) (lf 117108257235077) (lf 117108257235077)) (node (lf 1400987) (lf 1080959575597367342) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 1130537662458789992) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 118760409858116) (lf 3482023) (lf 3482023))) (node (node (lf 253979) (lf 7822284261949826400280) (lf 253979) (lf 253979)) (node (lf 47834057990151) (lf 1008911876090347584) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 7674737322161552801800) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 9076843027138708570180) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 1135014318682636312) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 7896161312436369653788) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220488) (lf 10402988040) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192090799) (lf 7305649324896429572116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093893) (lf 107215269249088) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 13288824902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 127554355527716) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830836371475) (lf 16107462768) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 8559955857719852957704) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 134154378182736) (lf 3424537) (lf 3424537))) (node (node (lf 10551960965571011592206) (lf 1008889885857792024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933166964745) (lf 138551351017536) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 8781695088973470040072) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 9003074066341757288518) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 8855211861385427648542) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 16845471756) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 7674674278363839266836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 783713206178758790) (lf 5235081283) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 11543314476) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 891813891691561016) (lf 14564384981) (lf 14564384981)) (node (lf 135256306548920) (lf 9076680879959936892964) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 31337759301653) (lf 85772107743256) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564831) (lf 1008905279020580916) (lf 1564831) (lf 1564831)) (node (lf 6510288977) (lf 91268592222216) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 8707746009480191049784) (lf 3326247) (lf 3326247))) (node (node (lf 1581209) (lf 7084261378811794538524) (lf 1581209) (lf 1581209)) (node (lf 15772262603) (lf 1135030259721961544) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 864785697394393132) (lf 13356032135) (lf 13356032135)) (node (lf 7717953587) (lf 7527136360068471586846) (lf 7717953587) (lf 7717953587)) (node (lf 121510599237781) (lf 675621316220600340) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 7305649325995941199894) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 13691543628) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 9298239971626505338924) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 936857584546742342) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 8707691956389057855526) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393367) (lf 783709903281045528) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943860034904130) (lf 105558351347776) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 135249057988616) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 7674737355146901635140) (lf 3375425) (lf 3375425))) (node (node (lf 88255274414894044026257412) (lf 8855220867485170778140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 82472901722126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3228023)))) (node (node (node (node (lf 1335443) (lf 864780748853870616) (lf 1335443) (lf 1335443)) (node (lf 3825508361) (lf 1008892084880998428) (lf 3825508361) (lf 3825508361)) (node (lf 100949364644900102929465358) (lf 123159664394326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 8781623034677966864398) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797112474035109892) (lf 963869287243235380) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 117658348077086) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 11141341222) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 8560226081394077073430) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136348821) (lf 1135024764781297750) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548349) (lf 8855401021365870575662) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 7305541231908302716936) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 134153572876356) (lf 3211529) (lf 3211529))) (node (node (lf 1269899) (lf 9298023787849274884120) (lf 1269899) (lf 1269899)) (node (lf 117661100425350) (lf 8265096213702441074752) (lf 117661100425350) (lf 117661100425350)) (node (lf 6778560549) (lf 9002902895471056437256) (lf 6778560549) (lf 6778560549)) (node (lf 3391821) (lf 8707800060372300988486) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 734173611149213724) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 116558702215196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16175079633) (lf 891797947497889800) (lf 16175079633) (lf 16175079633)) (node (lf 1080995317913796782) (lf 91269397528596) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 25840603750411) (lf 963877535526600768) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577405079) (lf 7822284272944942678060) (lf 16577405079) (lf 16577405079)) (node (lf 48934106603593) (lf 14496784472) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023639) (lf 135250937036836) (lf 2023639) (lf 2023639))) (node (node (lf 10268893319) (lf 16912769148) (lf 10268893319) (lf 10268893319)) (node (lf 16980091061) (lf 954862082686779444) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 7231799291609604079624) (lf 6510338135) (lf 6510338135)) (node (lf 3440925) (lf 134154915053656) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140077751713934) (lf 8855392002071987912728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 1008918473160097864) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 81373255860236) (lf 7986864231) (lf 7986864231)) (node (lf 3211609) (lf 8707908152260916215888) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617434119) (lf 864780749256523806) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 783713201815928862) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 1130533258238197772) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 7969876226739257507860) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1171593) (lf 123156241842248) (lf 1171593) (lf 1171593)) (node (lf 4362543129) (lf 1080958476085739564) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 891820483057057819) (lf 15101272277) (lf 15101272277)) (node (lf 1024123) (lf 8560262117887677497380) (lf 1024123) (lf 1024123))) (node (node (lf 48932092846103) (lf 7084324427007554584600) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559225) (lf 8855392017465150701620) (lf 12953559225) (lf 12953559225)) (node (lf 15101305049) (lf 8560036922513145774088) (lf 15101305049) (lf 15101305049)) (node (lf 3506479) (lf 8560181064089500958776) (lf 3506479) (lf 3506479))) (node (node (lf 303139) (lf 9297870667660967264284) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 1008918473160114252) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (lf 3309923))) (node (node (node (lf 4899151881) (lf 918841537910636588) (lf 4899151881) (lf 4899151881)) (node (lf 1466515) (lf 9298023791147809767454) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 891797948303196180) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 108861718052886) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944596496403) (lf 131954482479182) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564861) (lf 8264952088618760306734) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1130531063107223622) (lf 1827027) (lf 1827027)) (node (lf 7584096321) (lf 8560262118987189125158) (lf 7584096321) (lf 7584096321))) (node (node (lf 119309428007063) (lf 95667712540696) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926681115943859833552900) (lf 1080969471201968192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 7969822176946659196936) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 9002902928456405270596) (lf 3522881) (lf 3522881))) (node (node (lf 810742502000967812) (lf 7527082315773431414812) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323589) (lf 14362001486) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722662957) (lf 7305649321597894688782) (lf 62129722662957) (lf 62129722662957)) (lf 3187075))))) (node (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 864776895194464284) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 16912449614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 118756785979406) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 11543273516) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 10603790366) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 1130531059751780372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781798452) (lf 7674674279463350894614) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83418980840614172431630340) (lf 963886881576763476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564851) (lf 105564793733166) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1130522267685158992) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 118759604551736) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 8264952076524132401176) (lf 119307280490633) (lf 119307280490633)) (node (lf 954875284410613892) (lf 7896125303430559924288) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990819) (lf 7305793433487435923464) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 9002947964452679057476) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 89620398850072) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 8855355975473992138780) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 131956428636256) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 7674521155976508391444) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537246853) (lf 12080930868) (lf 10537246853) (lf 10537246853)) (node (lf 134702591025301) (lf 138549069316126) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1130531060959739942) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 8560036937906308562980) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230218758660702340) (lf 1080987066810892384) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 864790089333997620) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 5534689829625983565832) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 130855172161606) (lf 3211535) (lf 3211535))) (node (node (lf 10478164998020038606860) (lf 1080947480969412632) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933166964805) (lf 8855401031261475225664) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 9002947931467330224136) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 8707836089169320017990) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 918841536836894748) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 9298239962830412316700) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 118757188632596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593105863866925062) (lf 12886237248) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16577257623) (lf 105564659515436) (lf 16577257623) (lf 16577257623)) (node (lf 53332287332425) (lf 16846258284) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577667257) (lf 8707691955289546227748) (lf 16577667257) (lf 16577667257))) (node (node (lf 10671546503) (lf 7084252369413516525592) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 12080185396) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 8707538817509052563464) (lf 6375989279) (lf 6375989279)) (node (lf 3408159) (lf 130857722298476) (lf 3408159) (lf 3408159))) (node (node (lf 12953313433) (lf 117657945423896) (lf 12953313433) (lf 12953313433)) (node (lf 48933703852041) (lf 639048) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463)) (node (lf 3539291) (lf 9076870055333542608976) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208302727) (lf 1135014319085289502) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 7527082316872943042590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726246480931749908) (lf 1130512367651176462) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 7969930269934786052116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1712269) (lf 112163272900684) (lf 1712269) (lf 1712269)) (node (lf 1515673) (lf 9298113870836938735660) (lf 1515673) (lf 1515673)) (node (lf 761939) (lf 972885282054144068) (lf 761939) (lf 761939)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701))) (node (node (lf 10330573011789929414664) (lf 7895981166252251250712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 680003) (lf 8855446060660679245876) (lf 680003) (lf 680003)) (node (lf 942181) (lf 108860778528776) (lf 942181) (lf 942181)) (node (lf 3506485) (lf 8560226100085774745656) (lf 3506485) (lf 3506485))) (node (node (lf 1368227) (lf 8264916049926136627228) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 116561923440716) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 8707691942095406694412) (lf 1925227) (lf 1925227)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 8855446078252865290324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 7969876223440722624526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 112160789856286) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 10403102742) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101521842143284) (lf 7674728322658879438870) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 117108525670547) (lf 1080980471888609364) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 112161863598126) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1130534362313244752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007049) (lf 864774696171208728) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630279) (lf 112163071557696) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 8707745983091911983112) (lf 7852597349) (lf 7852597349)) (node (lf 3227975) (lf 9002983993249698086980) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 1008913529116033048) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 963856087936253980) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 1130484879457419272) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 13758603405) (lf 107215269199936) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 16845832248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1684411689229664342) (lf 108862657576996) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (node (lf 8389107757) (lf 7896071253637961613364) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 7305577260705321746440) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 127557308317776) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 8855355973274968883224) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 9298167925027583557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 8781623031379431981064) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 8781695123058330501190) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006706695) (lf 1008895937198424092) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 774706002158518302) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 134150351650836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745353871) (lf 112163272884296) (lf 11745353871) (lf 11745353871)) (node (lf 1107986675349635222) (lf 1008900880974020652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691792317210438467608) (lf 16846323828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 8560172045895129923620) (lf 15638143161) (lf 15638143161))) (node (node (lf 7895918115861830975622) (lf 8264843990133075312664) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581247) (lf 8855355988668131672116) (lf 1581247) (lf 1581247)) (node (lf 123160269340830) (lf 8560027915313891016712) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522847) (lf 7674728341350577111096) (lf 3522847) (lf 3522847))) (node (node (lf 15100780697) (lf 9298239960631389061144) (lf 15100780697) (lf 15100780697)) (node (lf 99135754527527676485861384) (lf 14227767368) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 9076536751577721241612) (lf 16577847527) (lf 16577847527)) (node (lf 3440993) (lf 8781713156148537688168) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 783720904101576748) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 8264952079822667284510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1130533258372415502) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 8707836061681529323540) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 1008918473160097859) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 8855446056262632734764) (lf 499755) (lf 499755)) (node (lf 680011) (lf 1130533261996294212) (lf 680011) (lf 680011)) (node (lf 1139548161054703804) (lf 118758396592166) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893333) (lf 94568200896536) (lf 10268893333) (lf 10268893333)) (node (lf 1728707) (lf 131953475846196) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 129751499767816) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 8707836081472738623544) (lf 3473723) (lf 3473723))) (node (node (lf 3557138469) (lf 7084333436405832597532) (lf 3557138469) (lf 3557138469)) (node (lf 100344827939109294114947084) (lf 123158993305676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 6051198666989325418510) (lf 15906726091) (lf 15906726091)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 734173610880778264) (lf 1204363) (lf 1204363)) (node (lf 3825524745) (lf 918820090991411228) (lf 3825524745) (lf 3825524745)) (node (lf 61028197523471) (lf 131955623329876) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 7969930266636251168782) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957888517) (lf 98966985834548) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025198314593337364) (lf 116558836432926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 1130531059885998102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 7969885235038023893014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136316053) (lf 14227767363) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056363) (lf 11677581358) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130534364192292972) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 127556503011396) (lf 3514795) (lf 3514795))) (node (node (lf 1286299) (lf 7896071238244798824472) (lf 1286299) (lf 1286299)) (node (lf 98531217785703672605851654) (lf 1080969471202017344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 7969885227341442498568) (lf 7315693605) (lf 7315693605)) (node (lf 3424585) (lf 9003074065242245660740) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 8265096193911231774748) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353741) (lf 16845438984) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 7969732111551181389844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 954868685058244672) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 16845946950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023667) (lf 129753378816036) (lf 2023667) (lf 2023667))) (node (node (lf 10256777027746147745798) (lf 16107044931) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980123837) (lf 105565196386356) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 9002677715489687502856) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 127557845188696) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613777399830) (lf 1080947480969461784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259986953) (lf 112155421147208) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 9003056017858387312648) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 8560262142076933308496) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 9297933719155262193694) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 828747552983023628) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584194641) (lf 7969822183543728963604) (lf 7584194641) (lf 7584194641))) (node (node (lf 9597722761) (lf 13086867528) (lf 9597722761) (lf 9597722761)) (node (lf 4362543157) (lf 7822338316140471222316) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 1130512370469748792) (lf 15101272279) (lf 15101272279)) (node (lf 1108019664322756792) (lf 7969885242734605287460) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48929945346069) (lf 8264852997332330070040) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819226783) (lf 12080234548) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 6789149491433807593480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 9002893914660080746552) (lf 3391789) (lf 3391789))) (node (node (lf 1843353) (lf 7895918118056491204636) (lf 1843353) (lf 1843353)) (node (lf 13758980235) (lf 15033172040) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 108861046964236) (lf 16577781927) (lf 16577781927)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 878307491996762156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482931) (lf 7822284265248361283614) (lf 1482931) (lf 1482931)) (node (lf 134704738771141) (lf 1130494775867523092) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 8560027923010472411158) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 13690830915) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 131952938975276) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1130517868967493702) (lf 1810635) (lf 1810635)) (node (lf 8389533793) (lf 7969876236634862157862) (lf 8389533793) (lf 8389533793))) (node (node (lf 14563877015) (lf 7822203197156533583896) (lf 14563877015) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 954868679756546112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 7231952413996934955016) (lf 1925351) (lf 1925351)) (node (lf 3408193) (lf 7969885260326791331908) (lf 3408193) (lf 3408193))) (node (node (lf 99517413499013) (lf 95667980976156) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 1080980466318344270) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 878307490654584856) (lf 1597587) (lf 1597587)) (node (lf 7046897701) (lf 1080949679992668188) (lf 7046897701) (lf 7046897701)) (node (lf 1712209) (lf 9298239994716249522262) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 6051207677487115059220) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 1008905279020367907) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 9298167906335885885470) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 16845684774) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547861) (lf 8707800033984021921814) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283269) (lf 1135024766928781398) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 117659421818926) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 8559919828922833928200) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 114362497499206) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (node (lf 126457193447558) (lf 8855392024062220468288) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906709733) (lf 7969930263337716285448) (lf 15906709733) (lf 15906709733)) (node (lf 3440973) (lf 8781587036667273412678) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000375941) (lf 810737553593761820) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 8855401011470265925660) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131956429430988) (lf 1130512367248523272) (lf 131956429430988) (lf 131956429430988)) (node (lf 131957436268718) (lf 7969741118750436147220) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 43432789794827) (lf 1008911880586788928) (lf 43432789794827) (lf 43432789794827)) (node (lf 12013854871) (lf 7896071249239915102252) (lf 12013854871) (lf 12013854871)) (node (lf 48934106603545) (lf 16846094424) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880279) (lf 7231952429390097743908) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 16912449603) (lf 14429659287) (lf 14429659287)) (node (lf 12684992669) (lf 963869282075738164) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 7305586267904576503816) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 129757942218856) (lf 3473693) (lf 3473693))) (node (node (lf 1302685) (lf 9298113859841822457880) (lf 1302685) (lf 1302685)) (node (lf 57730333745221) (lf 1080976068271767624) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 7674512144379207122956) (lf 7449927751) (lf 7449927751)) (node (lf 3277145) (lf 8781695128555888640080) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764917767) (lf 89620801454110) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 8855220868584682405918) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632900) (lf 10403037198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 8560172037099036901396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026924169) (lf 131954482479176) (lf 14026924169) (lf 14026924169)) (node (lf 12953526453) (lf 11543363628) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 891820488761327684) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007723) (lf 8707836070477622345764) (lf 1007723) (lf 1007723))) (node (node (lf 31337759285257) (lf 774702703623634968) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304824) (lf 9298113875234985246772) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101305041) (lf 8707610875103090622472) (lf 15101305041) (lf 15101305041)) (node (lf 3375413) (lf 8707755016679445807160) (lf 3375413) (lf 3375413))) (node (node (lf 319523) (lf 86871887822876) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 1080976068271784012) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 129751768203276) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342691))) (node (node (node (lf 9740205143286557491204) (lf 1008900885470511148) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1990835) (lf 105563719991326) (lf 1990835) (lf 1990835)) (node (lf 134704470204565) (lf 1130512368053829652) (lf 134704470204565) (lf 134704470204565)) (node (lf 64329148440629) (lf 114359276273686) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004497941) (lf 138551552344142) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548467) (lf 98967723868206) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1130533262130511942) (lf 1827019) (lf 1827019)) (node (lf 211114554949728) (lf 8707836071577133973542) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 10268876937) (lf 7084360455804573614104) (lf 10268876937) (lf 10268876937)) (node (lf 125908377247941) (lf 1135012667535720512) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 9076689904751377694788) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682631049378) (lf 7896017197248293535772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724033677) (lf 1135030259721961550) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 8560027918612425900046) (lf 68727060930637) (lf 68727060930637)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc3d547238ffe1c8a382c7fd0e0917ae3f385ea8adb1f7c2b647c58fba15b23e1c7db0ad913c63e384f08f831f1427847718f8213c23b7c7c309e10bee3b882fa8edb1dbc17d470b8eda0bea001c70b00051c1638280028e1b1c3400147118e22000a861c5c500c2104c1cb50c18ba20e6a851c05b21450b0e1da82c2856f0dac15b420583ca081282bc6e320ad1d4603087508e6b0db439a412b8dc204aa1f9c54707e51c261b48708873b01cc1ce503186d240c2816c073205940be2e6902e81f3066c07c46798dc619e2107c1e7041d0f661b683d88363065c0d8420383ca080a0ffc1e503fd08060f28200870f0da41c3438d86d20e322fac6e50be91bc637086f08ddf1b8437746ed8dc21bb2229c36f08a507f60f281fc837b06640de46f58dc21bd21c4c36907110e161b48384a03f0da480f43ff87fe0e2285fc30f06120b2a85ec44709591c96322863884ab1c943c0424f849e0c0412a47bd8d7a1b5a268d06f0f7a134285dc069202d42e603490b78ba2405a168c36b09420b4285ac5ed0c4d42ce3f28396a11f16a48474fe186a63f82858c03d01091d563b98754930b00e44c147d980ce429209bc66f092a04da398c03d20c904de09b86b30fb21cc24c1c06701091e2e4c2839113051c6e3c587fd0e36054c03f50af8f161ff438d807ea0c7175483147af900a1eba7f5cfeb06b511f61b190ae88e311f4238437b86c20dea857c491073141fe83f87aea15b17bc287501b86d6176480d509f80ea3fea3fcc0ef02ae04da0c2c185213d12a625487f8a12701cc849446d88da143a855c5fb0d0942a62978484873f172c1b58075073d429e0bf80848e4b1ff439250a5830e427a822c5a3208906ee0dd814ea08b11e4822476b901e1dac17d5099882e4264851c5bf082e0e5a850c6bd059d122e0b88084890f121c27a848aa13f00e4042509d8d7a12ca1c5c3690715426e1cb9099818e1ca43c75097861e099284ac30104c9423e1b4908ea127172c81650918af615f4010508f8086100c1c447f9894a143a161c05520f10b0616082c306351f663b987f88f0f1ffc3ec856c8e1f1c3c3c3508d802e02e2845c5ed0c5542261b0802b06f5421e32d900ca08b0da4822463d8cb618f2842c73b0e8d420e118831aa10306bc094507f900a1f342ab507d86d2168c1c5507b82de06ac01f9038a0f30d8c2e0848f073141de2d180eb06d2010c1c5507588f2048a3f2c7830f191e4e3c987e50bbd41ce27f84048c7715fc31d50718afe190a3f2c7c90fc941be1b0859908b20dea823c28f020d12d61b59046896712cc27e84b4a0db01d4805506b888e12c2338c6710b5a1622834c5ad08ee4122320c3690c81419e2e08495073141960bd83a180ca0212168c5d500d20e82167c2cf060e0b42394c7f70e511fa6002814e87370dac1cd472f8fd21cba15bc06f073d0ace15b82ff0565418e250839a8d5f15b435787d90ffe1fca830c1e5008207f282fc0f102411d663f58758840b16c4102447188e2143a82ec3530591416e078814ea0b315bc2b8863a8c8f3cc479986471e5d415e22486788fdb1ffc3f6505583d208ac01047518b8a0e5e1b183968d1b166c0fa868d0ea21fbe3f487eea0a709dc18d5051808e048a827c1e70ba61622826c3c9075e30fa825c22904c91ec63fd87b0a0930da4823c03d071519d62c486e30cea143a822c0470715410e17d8775101e1daa1bcc36106f141063fe878aa07f13ec28684068ce71b8c339503d86c216441dd83788ce719cc287503b8d4e1bc281cc0f102450fce0ca834d018606e21f6c3ed09d20fca24dc49b206f1c4c3a4503597621bce61386f9185104ae29a86f2824b0494004812aa067079401d85af054a080a384c047070d1c1e00187090e0d1cd62f983d8874701cc1d144ab8ff61cd21d1c36b095617541d150318b460e12817c5a50bc940b61b5901a88f711bc23d850ea05709fc18d50298a5e102a813c36b0b960e82812c2770595408e00b814e873b0dac1ce5021888e143a3f8c22904951cae3ff872a8e1f1c3c3f84c7198e631c4287501f8b6201241c444a38f921e1a1cec4a3073940762e59016a037128c1d0408f833a023a3dfc7e90f7d40661b5839ca02f0dac1cf50158ba21764133500b86d6402a809c5250a322bc2804c35106bd1d168048744a023106c38ac7150e95403e2d5862aa01b17b431c500b8bb20e7a804c80f0f95401e08d810f0041401608581150041400e114826aa00314bc2414fff93a21bdc4e94ffd86d60e8a7fdc36b0bb20e8a3d2c80f0f491cb63f4872c8ed314a420347198e321da2409c7f710251eee37086f28f071ffc3c147b7901e1eda3d4c73b0f991c5638a87a88eaf20143ab47138e261eea7fcc3351fd91ef63c187ff0f793fde3b187fb0e793fd63c187ff0fc53fce11482669fe315e42bf8638901715bc2b886388e2f1c5c405426f85a60c3c1374fef83d207ac18d4fed845209427f5c7770e77201439d4fe9852e3f9e3bb8761900a1d827f2c36d06de143a7f1c44309353f8613b8fdf84520ce418d4fdd832614940d24fdb8882143a320c5ad071518fe31f85770c811df638c877c8eb71fac3ad4fd9888e1212401c80510053f5e3ba874d901e1d123a0c7d50e991c5e38b87409fab064c28c832303493f4e0ca8541069606da7e8c3d50809) (ReplayFast.packedGroup 6 0x269619c8fec827704ec07c49a180ca05e404248d58d46415a3d5c5a5040110d63d58435203d203e071840a8fff17342d2820f04063f8410047e58b62080a3eac30904a11f262d882008f7f00ec0fe440f80d24072204c40909ee103a131c2630fb511d61aa82cc88db11d4236447d80be11f23c6c6910b111e2e1ed86268edb1d643b6472b84ee0ab2394c5d7041d1c9e11885888d67124c35947078f260e5a2b2c5770c4d133e7fa85de86ef15440ed42578a52158a064d079091e032212ac52b0dd904d62c686550bbd03263c887bf099d031e3b88738817b149c24140579bee02f40338ffb1d62235475880c90f1602f40338ffb0aca04d40428023007a00dc2e6820f04ae1c1c01c89a10e4e1ca436486cf00ae095c75882b30e561e346e490671c623b24043845d018e09541bb478d85b62cea395cebf02aa38ca394c7290e560aec36584870f1a38dc7718ee1092a11745e4478d8922055c5e484591c751cae3e48e3102ae3b0a393c0571d96372c71a880f010e433436580c71db61c9c22e85990f060df2383ce751ce6370c209805b010e0f8c86580c6826b02f40338ffb0f1615940648eb1026a015c042803d006e3abc20987068e5338cc0ab8ecc8e0f3ad47568e771b8d044608880f8826f00c43ff413580ce3fec042803d006e373a05ec0bd1bed03161af82ff059102f675087e51d62104c064878b0faa39c405e8bc3092a1b1475e40bd9d621594064878b0faa1f942098e7101c6432486187950eaa1e3c394878d0b8a077c02d8363018a26940978209017a3aac6e3870702ba00c409b8eb2818b1cac2e281df00b60d8c2488135041202f47558dc71d661c1c01880c4903316641bd47e58c821f566fb878b0aca032475888d101c623547388eaf0fba2064750836300ae077c3ea90c321921e343ca9041025e04cc3aa87e1041202f475a8dc70e0e1f94011802d1d5a38bc23f8ebb0b1e19642ef4819934a124424a8eb30d8e3af2407cec102aa38d2402ceb309263af23e4c15502ba38da3c5c80f0f92159475888050d9e203c75885650f9203246f988050ff628648228def20d238046fe8df905660554147878a900b37fc8638804901f1f242b280c91d62203c0338ffb1b8a021485286c9004600f401b8ed50d9e0acc8628dfb00ae372c71a8edb1d96021c0778155051e11741b088189b8b203c0338ffb0aca3ac485887fc901f1f2440786cf1b8938b617e82d29b8b3ac42b287c911a2203c06480e31ce23abc1d2836300ae433c7518ea51b8a41a42d19045010e3aa48248e2d05661154077802d02aa0a3c40cc10710321f4a867ceb10f92234440780c91ce23abc1d281379d5a015c83490450d8617147558ebb1c5e3af40aa80ef026d43361ed83e31d96411e01e8ed98b460e22062c0571b8e3ab404390690b4641140628ebb209238bc09a813308aa00b4823480f91a2203c75847d58b76171476c47c99d6215943e487d5218f00f40348084a18b3b041d28ebea16713f42b1503d84fa03e23eec7dd1d553b7622e8bb89dab39d41d28e728fcb00c42dc87ff0fca0e62767c505080d39de01887ff0b7242ca6e7cdc31cee39d473985b90826016c01890b30ffd1f563ea8069204e3b3c76683bb1db915962b28df68c831fec7574565831623442b280c91d6223545e18eaf1ce21244759447f88fe1902468c06920311fee03490268acb02040c58565204e3ac43e4ceaf075a3aca2b2ceb10f9201a42b243d787ae023a137c35304dd1f2675890190acb062c3e440c99d6201943fd8009004600f401b88d1207a05cc0a781b3218a37dc209805b2192431c16385cd041e095c06487270e521e0c3c783970aca170476a8dcf07c60de2863c05b0826371475290c7010e0314865c7270e521e0c3c783790aca0e5a862c06511a2409c757503d80ca234481387fb007a3ac47578dfb874a3ab25bac6c9091128666fe83a51bf5234675890c511a237dc46ac4131d5d23466fb817300ca1fec004814f03664314758803d006e40f401c802311a2268446a81c9037e2dd450c90cd05ba0ae47608dc91d7e38c4762805b21954336757805b219237147528e2d1d4e432e04387ff01fa1c143c050c980b6430c3c78729018a021c6e3503d80ca40f2863cdc507c63a92862c0652031419e75f83e31b9140f680c87fd8ffa3b641dd8eca9d9f0f141dc8ece886b0f6c21a503b8b720e5a76bc5d11ff937fe6ff83af1bf9203e75783af1d6920166ff83bb1bf51fee03287fa8fff0f8c81e47fd875e0e9476747fb82e602123fbc5a907111fae1a982ca8fcf171c80647df8c9e096420a8b148f931f2476b83af1db91f7675a82191d411f6e2e9820e8fab1f5476b83a51d991f561dc83ad1d951f4e39680028f930f141d68ed88d1b077434643ff86d20ffa338c3690ce11f1e1b190668eff1b8481d41a5832606920dcc19503711bae36e86ea83eb07740fa41a78326069a0d4c193035106860c981a08347064c0d1437586c20dd21bbc36106ed0df61b0837c836f06540db41b5832a06d2104c1df04110e661b183988e9f1dfc3a747438efe1d0a3b9c7d50fa51cde3ea87368e231dcc388471f8ee61c7a386c7c90e191e863f587a08f331fac3cc47978ff61e5a3b1c7fb0ec517ae40285ea8edf20143b7470b900a1c2a3cec8050f391dc640787708f57)) (q (ReplayFast.packedGroup 6 0x19842cf84930bc9128e12c8c9c89270c5418585c70b9a172c6648c9d04ce32d4029887118be021c1bcc25921310b0e03d8cb101fa30d40fa8cbd0782314c65c903f07c632e465e850309f6158c2aa8bbc83eb03f461a807b1962012c0fa8cb9077a314c1f1903f178107d62cf86610d9e179465685cd042e327207ec07b009600e40fa80fd197907d6658803918f2314c27d85090972116c24181f5197240fc1f183b9177107d625c859f0a06142433085e50b96172465a8cd1095a0e9c2478bc881fb31e4658830309f60c4428486c90d9e33342448cad056211741478b6080f7012401e8047193230d463c85030a1208741098cad193a0aec15c8cd1191e01443678cbd0962124c3fc872f0f220b0c4b0404b862a0c0c128886f198a314c0258cb1009200f464c8c3500f6088410e8cc10d9e32b203dc03d186a011c63c8cbd02c2012464c8237032e140c284821d042601ec6568c9d05760ae466884b1191e124c4f2896715c204141708ab280f700f461a80491932011c27d8509090a088410e8cc10d9632b2025cc53198a21bc181831504a2143427d850906e216541f3840d009608dc64c803b008a30d463c807b197a120c1e0845b177101ee0228c79007630d41b88023032e13ec284807b01fa0de43c4871f03fe16bc666848908ba2d2c51180ff03e903f61e183ab0ea6330203dc03b186a0114181831100f60f0c66086cf155e0ac203dc04518f200ec61a83610046065c1bc87810f121c7c0fa88cd142e01ec04980fc83eb01fc02a805300a232d464e901b191d012e27d850d06e210346298cc507ce21bc181831504a2012c01d8045186a07d42518cad044633045648aaf87821b2465e4961a04e32d2251c1f50b5e45920facc7906e213ec2848ccd09122b5a025c4fb0a1a0dc42068c53198a0f9c2ca886f06060c5412881f5186a012c2518c35193208746564753a03a32d2251c18107ce258403e8ac883eb32640cb89e3004600e463c81f5051603fc656818912c107d6181819706222abc0fa82ad0ea60624251837d22da278a8b7c5d322c2083a07ec0fd0e0934166828cf5078e33e2682c3b1076a341256bc45d15ad45b6080896090f7173410744a189420b32437c303062a094443d886ea2d703841354871833a066406a486fa2d60c0c18a82510a1a066c18584fb033a06646628c53199232644388237081a0da401081e704ce3274437825901aa317a8b5c303062a0944286819b09f606746628c5322d63264438840b081a0da401081e7193a15f42ba82151db63302438cc99046e066c0ce887107ce32c41b480210aea0e228b5c303062a094443dc19b033a21ea8b4c3a5119d21ee10081e50ae60082438c19b033a21ec43e802090df066c0ce887110de00828b3c13303691dfe298833d0efd459615281fea2c7026c0d351618c6e405a8afc6090c2a16228aec4230a2a026c0d390d3228d456e2d485a7090145662a686bd029612c28abc3430a7244dc3dd86912289455637285f30a1d454e0f481e704c9454628c90e6a29f047c3518486a29b050c0a48020a29708bc135514986d20db420251478a2a44828a2c6130c0e1622177c6970d4a1622121c53d175502d62d6847f071602d40d8423d84860bbc11e51438a8229fa8a0cf831b420eac7cd508b8cba422a89fcf011e0e0f046b1513d8a661a6c89b513b88ae0fc289cc5ef07b144de1a186f0a26b110c25f8462a24714e489143dd8642449a136c4ef07ba1182134c26d061209a2899c619080944c62218770a25f42fc133512d83de0a4a86cc4f509611d7619690d90d061d0c40691248c7715e431d425d8eba0972895c5ab03fd1d763a0875ca253449438b81a8852b07bc11d82f90529449e113823ea24b181429086eaa2470d0c3dd511f8eae1d8488f512187a60fba88fc23f05f20a5a88ec69d0de1446e2d3908aa0bb082c82e51198c2e182c2c451038682440a88bc0a90142008288ac2770561444e27f840aa22308a406a510f8b520e2a886c5050815442e1a091098a561bc2883c3d307d1441608b8484a20714ac87851018b5a0e2287fc2131de143f610580cd04c943ee3a187b4a1f316ac10150f7888e12ba20ec3d3083943d608b82b0a1e701b401050f18c361eea877c61d21db02c412850eb8e2a1072874c5d50735439e07f81a4a1cb0c3c12650e3888e1202870c3090499437e3028a46a1bb110c24b50db8512090286cc3270a36026c08281a8a1af033c13550d59016171c2f250d38f421cfa868c03b0109433e2d781fea19b0f6428750cb8e761cca864c4850902431602387f6a1873fdc14c50b1808a07f2857c5a503fd428e0ff81fd0ade0014107508180e640620b8c17120b5419e2d28ffb80760802771c06f216d3b6e32f85e49033117440c426380da098a76ac0410401127e2d8849e9bff01146ff4ecb8b461792754c03f21013a9602285af0556080a73bc043070d39d62d88049071939ce0c081249c7701040754e3581e20a8c093449f80920e2a24ec49f093a143a1ffc5b107fd38ce2b084e49c03168c1ff447f808e11fa1ffc04307fd37fe2d28dfd8546080a6fdc073203937e61ea85f49bef172c2f24df384ee0b326f7c06f2039373e2ec820e809f009402790af2145372e2d782029b8b062c0424dc384ee0d4c1664bc389e612c250cc56f202d) (ReplayFast.packedGroup 6 0x31c61a581b88e9f0d5418d44938e9e124a632c117090d318e2c48c5f041a0b2a129c30f04a5317e35b86bb0b1111d613b847498af0ce40fc8229049913a631a86370b1109b6274826c98a70cb48ae47238d461c8a05ac5ad0169128e29e84a29793107c5e44b118846451a570c54522cd1b7e19490e6837701ac0dd45eb8dbe17aa557c32d0f290e5e19e839685470cc415148198b963b2a019c033103105c60328170942f0cbc89249618b4a080a3e3c36b20c5017e02f87c690df0dac63847c980921f223e9c539226d081602482048f2b148c8b147918a463fac8b1478b823606c2391c277023a1e4238fc51d02020cc40d2471d8d6e1aec8af460b8a5210dc2b140b5870a14dc05a45e78d46121224dc49b036d16fe043802d0fa5166e2a28133036d128e25d8fe289270f4c28d84f088031a8c88243978d3a1bba044c26704d60224879430b8672439415742a38a4a069a0fac61d04a106be312812a82eb0fdc200850e813f00fc0d7908d1d5100be0cd819d005d01fe002901680f701ac06a4053882e33d2027c0d9004500be0f2804100410096662804f00a6285c0178249004601d40278053142e00bc124802300da16ac0028201046605d410182a5054601c4026830309f6319465a8c5f004a31e46298c8f010e105c209802702a6332465c807f0bda197438e87230de21e2c04f402f805e3302029c07b18690096027817518ca323c65a8cc100a608842dc8c99072e16ac12487950046314c38f8005004a01fc249815318f105d666082231959013e18585c9210e332403d81f5049230d425180230bce01d465a830b02ea01b462f8417009d05d681786610d863412027c5bf00f607d41248c3518a60094011804d072e1e5438f807f03ea0924011807b186a128c2f3806d00ea0c2c0ba86c3009e056464744a38d8a0c2e2cd817580f607d41248c35004601c4039806b0bce2584664860b00fa317c65a802300d60c2c038831504ca105c25181748c173324011804d193a314c62f8259010e426465a459b86160c442cd85cd05a5166e0fa8249004600143d5859f040600540f283110a12182c152859a8c170c2c18882cc8bcf327410b8cac8b3719e42c4860b0b290926020824883eb01ec61a807b12ea326410e8cad0576140c0fa8cc90572323c0ee85cd03ce167c188850919a20e7c36585bd196a12dc666867906c61254337859b0bcd07d62e681e710de1b3c0fa45e78d5e24942f3858892eb327464c82131869013e6488c6319aa336462b815b009d0de60238aae849316ac124820080f701ec032837880f701ec185831101c6008c03382c880f7062403d837900ca323a2e2c4170b8901ee03d8005006e008a1bcc0e3004501ee1bc80e9010a018c033806900f625843628503025a142425b830b062a099465c8c5f196a32746648cd115c2096424a8b1080f701ec660437981d20c5418585ab2066080c10082a30492008c031806704ca25d46588379203e187431f43798046018c0338c5f197201a4011804d18a6330465a8c9d1992021c1d78378996313ec284910f0d9e12124bac2490a1a13ec203802300c601a465c8c5f18a632c465a841312e9339e073840c8e3716b438d4cdf81ce008a638c19b033a079c03a802092eb0f8c1d28bb682eb05d44ba44d989b20e6a634c5df1fea04da632ccc1076e32d25e4cab315c310542098d0095af01d46e74ac9857612c2559c50d0a0613ec2848c6918e210446324aaf8336065c83a4a17993a086c66049e58d9a1bc24b0c013002a171c43747d38fa6041a1efc3df0ee1241e173813f0d7a0b32466c5ed0b8e196c31c48718d2219e2437c59f062214242f685890d961b1433c47f98d221bc23c8c2e305611e263c483b50756339a3c4ccdf078233e23a9d041091a0e6238dc4770709171602d909a873301541cc404b8bda413a017c2211931008e0178cc118a6012c2e28cb50b72008c61a803d007632c464c83a9043e08540748cad193a32e415d8137057233443c08c8f2082017c24a83988047088411183b7043632646568c9d008a0aec63c8cd100aa008c15c8c8f0e361f1a2e2c02f198217143a98c348b8b012c0178cc10076326410a85c48ea7086c2e2d00b193903f60fb824a80a7014c0288c9d0572323a025c19b033a03f401085730095124e1118221195a37f464c404b809600bc66080e9186a088c1108cad19320b8c10140fd805e03f4660447d8b520ff41c4404b805e33040cd819d0096008407ec1e503ce01ee64c82151939012e65c802f1982314c28684fb06d232c420383bb07c6233a017cc530a1a066c27d819d00f600bc010836906d632c465a804b1972101c1f19168809701ec07e872f00950b0e33085e483eb32f41b58cb506d232c428184fb0a121b2c3628ccd090233442568459091e241a0c2c6c90de100be0178cbd03ca32640f38c9d0d9e0b0a030c69b0de100be3a9807b01fa012c2cf802f075a17943308cb8805f12e40fa8c3518a6079464c802f03ce327403d804b0b3e01843c08211195a0614658906f0d9633320c2c4fb0a121b2c1c58185090901860f38c9d00c217140f28c99208211f483c8c8f19a20af4161c211195907d60f28c9903ce084c64e40fd83360674848407b8096314c03d8cb101fa30d40fa8cbd0782124c161472f8cc216562cf85e48927))) (q (q (ReplayFast.packedGroup 6 0x16842d282aea473145c2898ba0a46f28f42648954a46b48d44ca84c3173548d626484bb132d48ce2648ba2a463146428a85131445094e024825291d7145428988ea8f230cb43c8522f9d663bbc1098d6aa45b048c8ce522b8a6e10127f7d01f05653bce1c4800b0b1109e60558020822309e40884ec58b563fea09dc27902750aae80f82aa9d4f145c28c851514510aae24182ab090132c619c8cb09d473fbc7b44d4f9f323edc1db8d9e9a9b16a41c24c918b52324266ac03919aa02124f5c32306420c944f5429f8e8a06da14dc29f053535266a78ea31a9a08541108d489d47353c11182191a9135366a6821b1d45353e6a78ea7042208746a44ea79de6084c6bf4d4f9d8a3a9c10b8d4e84a70ce4021804704a548a69148ee71de2088c6aa5229a45235b410c8d62a453086c10b8f08a44f3ff42bc8452a44b01ac036915c971b145c28a8b8ca447096479d496d95a613344b652219e72376c11b8eb29c8f48746b5815f1c8d487e7408d6b02a6391a90ecf071ac60584720469f8d261a7a682c5311a0945de04d860322ee2aba90dc34b15411e5604d86030f29446e3e9911b224548662d3862aa42f1f2489590610811485616d89c8a42742c4720521180460c6a907c1ef1661483609e820b059d482e1c4848691831be446052098ca6368a69bc683020a34da4ecc6210d321bba3c5c193032a2762145c6a321e90a160c98285051606a2059c533067e02cc3c551e381fe478a903c54d20d52bbe0f78aeea40b433c8959061040a42c48d452038d7a053a900c33723ff0d3c8f051fd866e01828fdc045049547e635a844d095919d66b58d6d0766359a2eac5d50ce947de0819134a3eb089c193870aa3e70cac37550718af241c28ead1d5052d47c63ab870b051208ea8d2c6bd09aa1b52666d1a50bfe33328d2d1a515dd1fe61a087f8a3df0d0418d51ed8b56189a7fbc3291fee46fa8f5c08d07b146e619480ff23721b7a8f4c0fb0525479e13f82ca88a3114433c51e586e611a28f1c103146d06be1a081aea3c30b941af40618a6201827fbc1051fed477e30c86eca3bb04cc0b4478d8a6a1e328ddc69b2375476e19b86f08f1b187c34c86ec825714d409586f10c1a187c3c651818b961622682c69b0dd91db61aa918085170a2c143876d04710a1619382848f2b449c6828794a3b3138424051d7a31a1cf2142c7390e7e1dac3ac82f9050a08e28eac7370ecd474e1a5835a9a3b0e4468e51c78b56471a8e8c20b04c90afe15f8264a39f09f418d51cd808225828e5c27f23931a4c82b51c78076080a8e2c6bd027e428456b9164a387169412751c18d5a1b628dfc3290a3e04140d251bd807204828ddc4e10da91f9602487e4a3731cf43b182929fef3fdc14b469f8d3e16226aec52506623574151468f84a209340208dca8d130dbc1b48480807f010401f82ac8acf1a3c2b38688a36f0c8411d51b59ad219646b651b3800a048a8d8d039233946be1588045055d3b560d58ed4a35b462c37751ab867a1a9c29886f4a35314bc20685050911469e01e8408a34b18145f540a5845e02941eb51a3828e41728d0c3911e3d046608c81fb83f60aca8cfc1e903ce099a6e9cf0b1d5608dc6e9519d855a45fc100519b84ee1a8434a8c62a1071b948415199828e05040105197866640228cac52f230d0ad637182b4a32700fc02082b2a3230cf488e50218a5e40828c7c749231b12ac0b4509b86aa426a08ec6a30a66047276ad17f1daa0ab280dc67b203545fe15685af05611d3e13b874e8e83089c8bf449b8a8a12fc24d411d823a461a17dc74105f5462e15785ab125113be265837308be13bc1f451898072048a11fcd05047d461e26a8fd8a30b15340de51838a5e10128c0c54d029606f28bfc63304b945f66828238a28f087c7784d5d8e86451a6abc34d154135266ab8d49043e35728bdc50709f2120a8bbc73f0eb208f2865d0cb02d945ce28f9176a1ff45cc75a90ff1ad945ce8b9821b04423a828bcc51f064645de08081a4a2eb04f482e50e1a1c20d7a8b9cd4b042a35528b8c38d1cea010c125516d8af6160431c50e7867207dc873516986721a9431086ee9fbb0cc47ee5167889a1ad434a8cd08937110c24d516589b612ca8b1c3a91b29457613b82c8a28f203437551379ae61ba46b75125986e32bc1118cc2a227175c036820ea20b18cc60050f38dd2361214ec29d0635439e01b824aa1cb019c3944c578c2e315a7f1c4bf1fc5426e35e814b0599323e2998c8ea10f09dc0fc8fe10dc6421a84cc33d20154246191832113cd423630d8396a10f09dc7f083530dca318a83cc6a3022e0aca83ac69d0fa541be30e824ea0c7186c891503f87e6300280dc1ed055d402e30c812a9feb08347f94fef87ce3d3a7efc5f713493b2e27991129d531b94116831a83f30ce40fc86a1055d373e0bf82b281a7066c13c8fde81a3034c06843dd87ba34163ac873e9a0301c4107410d821a04640104cf98f920ab267ac30f06020c543934cd9861e0c0415740d181a2008266ac1090041334613d867892530abc15880450401249e49389290b1133363008ad8999314842928a2484bb0fcc1a6825c8e4f3fbc393831a996b01043d542b584f60c6a129c253056932c618d8fef045a1622656c1f9049d32767eb835a9923010c1c6429b85360c6a647c11d0361) (ReplayFast.packedGroup 6 0x178c2d1802912da254c4e785c90dd23d541d383c11ebe42ec6c04ad19eae1b0c36086c50b3e16942f185a3005225b44a989cf074e0f0456849b18bc600a45d986c30d821b142f1859f0b4600a42d2896d12a626c416b89cf074e0f045f58ad18d821b142e48f63217636124d8c9b1173e0b5c565cf57143f1ba47aa49cfa53a3dba4dfcf731ee23d5c1dc83c107ce3db46c280e51bd126c634192931eae12f416b86bd174d25b689183971a0a2764377878d0dda14ac4b68bad17162ccc5618b7d173e0dcc0f784c71d9925b64b68a1f16862f345688bbf05ae04140f7809b1c62027c6e4496d92da26a616b8b6e92db25b47a889a797e60dcc60b496d8d7a269c4b689a916c613045b349a983de2bbc2638ae4934f0bf417f83a3213e0b224a9c5e3185500a62d1859f0bc6169436286c10d8600a44a9498b8a4e12024b6cebf074e3b024b2cd65074e359a4a9d15b21c2254c569928d03aa2d144d4895f83de0b6c755495392be254c92180e903b243848ad8acb251a25942198f2c92cb2bc45b48bed03de10bc7584953a1c2456c0ea89651316456c0ec81d112da272c4a984c722ee26fc67389b09317456c0f781d912da4a344c5496d899a131435e8c1a92cb25b40ec8af092bf43848ad81d915ea30944af8c1519ce2fc421689a712ca13340ea89ce934f03a48718eb11b9e07bc5b64965a2b625924afd15b03b23094263895f12cb07544e7807d1ad5257e0ea915b03b23094263915b139e11548708af5251a07440718acb16da291c0928bf10206026c6e040298bc61b04361802912be2d7422a896503b2075494c84cb15d5259636186c10d8a16942f1859f0b4600a44af8b5d134e03a48708ad10c0a25945df4bd38dd23644769821d1ead269e77090e1134e076466684c71ac1269e77084552516269c5e984cb03aa2baa4d3c4c9098e07544d34b5d92be00a42d1859f0bc6169436286c10d862d7477090e121ee3b945e6928b181e13340ea89bca1ef339c8708af70c0a2fca673cef50a5e339c8c14d61977e18145684d539ac2354c10890f29aa71ba46a94d618dd236446b083a7213e36725aec0290b46178c2d286c50d821b0c5ae81d521c607646074b5d92be00a42d185e30b4a1b1436086c303aa438c5e689bd099a4a7416d928d16b9438e2438039010a004401c81d1251a048277ac50509ee1202772cae50c0a2f924afc0290b46167c2f185a50d8a1b04361895e9d1705fc2434beb96de1a0c60b4b4f8a9243da566c527216612024afcacd21c2257c0ec81d501d2038c5f58ee5251a2d3c7454ee585b648544d7896b134e07bc2168eb0969f2d3c5a18989085a13347dc4e8ba42a2d9a5f5cf6f1eaa3da46f3855507c62faa575c9bd1392131c4d34acd9596257e89b8f0b0057087475b40298b46167c2d286c50d824a6c015895f0052351c565c0e912cb038c204495f80564a6c2d1859f0b4a1b0436181d50c024a549458965159e257c26184c9159a438c565496595d625a426084c712ce438c4b24ddf8a5e1202575c4cd0996131457190e315d500ae2cf85e30b4a1b1401581d90dee4384666402ba536168c2cf85a50d8a1b040154d5f9eaa084477c44d180ce083a015c0291a8e03a40ec80e30dee3cc46ef8f1907c60ee45de402980523b447638ee50dee0f04015816509a100a610e821300523d547b98ef507821bdc16384d102b63a2a6a3cdbb1b1e35446c086f7006a08446af82c71a8e057426883a71b364a7e35e909e89a31164268529b8d821b0c94c929a9dc34a74770821d1b613b863748ee0a53b1ba47b8529b8b3e1b0c79c52998dd23cf294bcedf043a3dba8d9c0112365438619a90e0a52b02c412752939f1e1ba47c64db19b5a1ba46d8529183464a3e3d48556a51b0ccc92a835ea51710e429490730ac5438e29790e2a2b70cdc377507f8a2614f483f91348a5b14b40d84fd98a4e134c7ec50ada2b6189c37290aca10b3f7484281b6a5131b7c842859aa1eb09dc17090f4a50f18646825285866e402a941c1ef1d6149862e5839aa1d7030c875406d80da21ea8a8d26107860edc7884c8f8646323a4ecc34113b1332628b8cc88e470cec391445186524542140c28108a14a0618a80250bee0c0c1284089a33e022288fc327223d0a561938294931f4a045bb84c9131d4a0626684c7132949fe35e84aca4fb362c1dd8daaa4470abc23f82ac9c0f381c9118eeea4f70cb40d35279827e427293bc277030605dc158927585fa0b32647c32d191d49ce26d8ffca0f30bac83c413b821204ea938cd6904263bb2937cd651dd2085c780526d8a8214f454e526b9e2635a41d58f1ea4d316b41c652678696166a932c0731ff932462ec85888807100c64852639aee0ea46bc52619e2e0eac791525f9ea60eac7ae425384a60e1a92ed245248f362c9238daaa4b735b46b283a91acd3fbe7f78488a4b315bc7fe52579702131c5d15255860e0bf415740f581ea048a925c1e52495494e87f829b198630dc928c21b193d323e1988ac491ab0cec64741118896044213dc27b11a9493e1e18f808e9f06643a7524d8646069a922d2451f160eac7d2524b83d20932924d2451b16491e1d48d96a48b0edc1e18f76a4873c1c6b5821d1d65490624f8408889f010c205413b889e04ea91fd01f070a1c242d682b2a47b35a410b8eeca477)) (q (ReplayFast.packedGroup 6 0x11f462585e904b203b462786c7059103b60ef866f0ada1d541044059958a1284623806914322b142508c4700d200ec042836b03ca17ec1018ca700b234241dc818b1a2101660ef8283010a05441b083170a160c4c28380df01ca31b462d808f00b2008466a80ed01f2321c2df906508b63442562c1e50b4a270a250c3c11a2212841ce86c7061a0c4c83682d289430e7466d830d0626128410b8ca68943128484f45fb8dca1b8c1b58c90800317ec00087869577193c6654a1f808a38d24e7c591078642221ffc049062e0c141ff447d8dca0c5c18685d11dc6099432143ff87fe11f412849c38dca1b8c1b59180937f0c3418982c8936330cc65183ab1941269e4d38c4519f60eac67549a7934e30ec1da8ce2934f0e9c1e08c3e9317262c67583bb1a0d267622a84e493170efc1e28ce4930b0c3418982ca92db25b41d783bb19c525b667b83a919c9254e37286e303ca0da42d885888e83164c22c83e106e91c3e67e8ced0756311a2c7c5910b1e33ca320c5ad1fb1159e1749008894b14bc7678488857f0c3c15f44918202475c8b9448b88761874334430b81861d020f8c33d0a56447204fc0650072122a014c09f0b46167c2d286c50d821b0c0f8830b00522b4c24883c1226d124677092971b6100a60f8809f12a600a42cf86c10d86124435e84a50ff63e9c3748faa894b1be45d58391173112460f889530052168c2cf85a50d8a1b0437c84a50ace3b446af82c71d261af45d587fb09223dea2b3c6e91e3912960f8809f0d820e9c25286e90ace3ca2252c09f074e167c36084a50ace3ed2252c09f074e07c44a986f90dee269c2cf84591e4a00a42d185e30d821b0c3fd84a5206a262c5d1430b8d821b142d2859f0b46254c0f886c3139e027c56583c106160e9c2e4864121763d7a320c6e9081e3d8a185d0f31a8d07c604f85a30d8a1b0c4c2870f134e027c4a980290b46167c2d286c50d821b0c4b689bf03e22b141858b3505b6267435e8ba9097a2e847458d4b051a35ca0f8c5a50b46027c36186c10d8a167c0148953134e1c3c4b689bf03e226c459a81ef1d5a0e9c35e864083e3168c2d286c11a96270c0f849bf843a0f0475649b18d8a1b042d29255056600e450f90a692db3acc9218f391e7a195c1468f2d166a0c2c0728ac5046e376a387c9a70e1e25b457c4985a27e3c0478383a7081e3c0a4b6c953134e027c2d1859f0b4a1b14361824f130a25b4072913e92db1b144d3896c930b25b478586571e0925b616b896d16e11c3e04f85a30b4a1b0c4c289b103e3027c4a985a30b3e16942c586c50d821b0c0f88f391e323c2c01583a71ade3c942b3c6bd0ff507c60f881ef0c0608dc38789bf0cae3cd42b38f128e1f44fc10e8d651ae6159e1be870f0acd26fe4df80e51ba926fe1be87850fde159c0728de093633acc75683a707823abc2078d4a930b168c2d286c10d8626147568eb308b23aea4c2c6c30d821b142d1809f137e084410e85a513620acc55d92431dde05fe0bf89849577270c01c8abb1dd205fc4c14abb877211640748f349387359422c8d72937f3c1c78784591e0126c636186c10d8a16942d189c316e2269e04f89530052168c2cf85e30b4a1b1436086c322460e5c68289d90f1a1bb429589a7136226fc37e8abb13870b5c4e14abb969a0dcc3018f18937f26fc37e8b5a937f0b5c0f78ec70c061bf45f149b193621bf457149b193621bf456c49b193620b5c37e8ab493630dcc217843f1e9d269e4d38aad157a2b0455d84c706e63e3c7a8828d1d99269e4d38b2d170a282c0f79176934f269c3018b29171207bc219843f1d61269e4d3837316522e240f784c71dbd269e7c68ed1098e483a04fc9530052167c2d286c1134e26c45bf9123072e34144ec86ef0f1a281c5938b7715722dcc08281ef0136180c71c809f1b9926c636186c10d8a16942cf85a312a6269c4d882d70dfa2b444df81ef17b62764376852b159d2b46360859f12a6269c37e8bdb1a0a1bb42958bca938707bc4dfcec91d7e116476149b197b60e5c5a349a792a600a437c8b8092db09dc0fc49538bc62f644df89b10d861b0436285a50bc6167c2d1802912da254c4d3929315a61af456882dd15d6270c2608aef137a27240748acc95df1b0c360859f0b461b142d285e3005225b44a989a7136226fc6e78ad29387302c83c89c295d70acc25e817f13852b4656884bd174d2b4e5e98ed1043a363a4d3c0290d861b0436285a50bc6167c2d1896d12a62b4c5d984550df640d494589a695a716942f189b115a641e460b4ad38d861b0436285a50bc6167c2d1802912da254c4d889bf15a20b744e84ad1a4aa2e7c83c914f133601f435e8ba7098a36c40428a1f80ca019c8ae49bf937e178c5ec49bf8d821b142d18ad315a126c62f18b6f0bc62f6436186c10d8a16942f1859f0b4600a44b6895313622bac4df8a1f15ea2d0c1468edf0d7a0f045d38aef1aa12d0e4e78ec707720f040f78f691b022b0c072824e95eb1b142d2859f0b461b0c36085e3005225b43748952943f287c14686e91da12bbe24384c502fe266a4dfc487137e0b6c4cd86bd15ea2bbc7cb817f17a52bd62438fcd02fe3b82577c487078205fc6a98dba937f3bd44e789bf1eae2e2c1e0852f23063614072840c95d71b0436285a305ae2b4416b8ad38d861b04362859f0b4a) (ReplayFast.packedGroup 6 0x17dc20f8cb30cce0f845df41358fc604d202cc17d08b632ec02c817d800232da02dd06d08f901668368c9f04360162000c05b000232ea02dccb3000207d402686e50dc607940be805b0b4a171c2c48209198e0f8446742098dca1b8432d862680b732cc02d83e107c60824689824918b50826659805b07c60824161c24918a908260be8cb300b60f8c1bd85b907c20824322804d18c2104c2ea4209800207d41ba8d1306f6019202dccc3000207d402d8375009a082466340658dca0c5c18686390c7e174c132405b82fa32cc0268645058601941248c5b00b631441bdc26318aa327c10d80d7186d016e2c885b90f26016a161ccb30c8a013466185b90b2231a20bec17d1995082632a8bbe82fb00040fa8cb302fa1044161804d04120dd4689864f17890dd637286e123d90b0e1618cb304920dd41f18c5486eb104400081f5009a2eda161c00103ea32cc331817d8822013437286e303ca16940be85a508221b9437085e10c4e331c104c3e10c962f7a0bec8d70b11016e02d841320750196000866c80bf038c128403381c63172000ccb300ca000425c80e90dc61b8489280330b5e3a94152917b0d5500ce00084b9009a13e42838481199e11645e7400181d2000403291248003000466986c7197d000610484a10c8a1704032804d09f2141c65f86cd000233b4679858f0bbe19bc3f187e10fda410402f8c950b6a30ec1cc803308aa1224342850b0b561ba46774033891a05f471940018d9a19142e08065009a0b0c2da817d0b3216440008455143e0dd4626837b0fc24104019437b8c8a01342ef40338b8200ca1bac4550b2219142e0845d0bbe1f848208c2f00670e642468e32800316642c880650c8a0b0c0be85b50d9a17041b1804d09f2141c000850b09120dd46268c2f099e00ca1bad0890e1e1d4c3c04001809a16ac15c8001189a086c65540018b2219bc2ef87e30f061fb44e7837b06ea1a140008c488b33019432282c302fa16d436685c1009a13e42838d15188e166433785c50f021e1482087ef07321234383870f0912142c2d58d130dd21a12387c43d09c91c1e22a845d143e321a2e2c599009a00cc8448c8708aa287a161c6ad071e01342808507096e0b0c64b849517a10b0e280804d0d5a141c1c784b70b8216442ef87e30fc21e0c820805f058615840c6899d139d0b0e0748c30841301948e082091966128432285c100ca01342c885c50c8a1704032804d0432177c3f0904100be0b0c89245c58bbe1f84820912500be16d464942c38b6a0b0c64644a180ca330c25085c5199517566378cef00b6164438345c58dca18fc31c85d3193e0c5c186821b186e037c13245b580764192285c0451bf91286104804d0c9a2f62161c03b00ce3712104ccc300cb038403241df978e18cc5ec406581ce31542d280e5061a0c5c135804d0dca1b8c18281e503be09443d5800d000a162443d806483bf1694072804d0cc20b0c81780658b6a332c64f8c61010e09642e2405981d230da026c06500b2407c250804d196d03962e38eda80b30164032804d03be127c4d386c30a02141c0fa856101ca139425b86cf0a1641ec104450b80b2019402681df093e269c18286cf0d920c4c15891cd0411039602c8065009a077c24f89a70d921b3c182831302ee060c15891cd01ca40bc4df41f58a1613e420382490809077e0ef8059008a169410080b100ca01340fa81df00b237fc104c0e5205e26c410484a1986e0eac6594209987e085c66b41f583be01646ff8ea512a641142e486d481cb142c27c80e50f92101c330840c83bf0164032804d09f2141c09d87e516ea269a09dc30509f20c4c28386a3090a1b3c15840e5862e0c140fa405981ca0194026870f188e33f41d880591a1103960268065209a03941db83a9041230ea072c04d00ca413461f8cf707860164671406581ca0134074806500ce0c3418985d5027625b40ef8cfd0d860b4a0efc0e5009a03a42ea896d00ca019c00a86e50dc6079425085a503be16222eac0e901ca01344a9806700ca32dc0efc1df0b7f0c341898cc30b920b4a0efc3af1975039601d804d01ca15cc101808506d203a41828313027625b40ef86c919fa128667683a51a11039601d8085062e142c18283130baa03943aa85bf09421f923aac03b010a013428583170baa03940c5813a81cb039406f808e8bab00ec189850703ca00842ea80e90b7f00ec042804d09f2141c09d87e50802127a09dc13b0b7e33ec1d28d068b7f0ee41d38cf68277338c67283ad19d501360268c37007601a4042836b062e142c0f285bf01ca037c04780210eaa04ec4684755862e0c140fe82030b5609422ead065214a03e22dfc04d186e116c01d8069010a16fc0c5898a8b7f013461b803b00d202141b586e50a160c64182850109f20c4c28381e50b621f9425a85fb0baa045c250848520662612250d06903bd0136026845b958a330a026c04d0436116c8368ca088b707942d885fb193d0826620805987fe1f22026c36b0dca142c18c8501061a13e418981e5009a17ec2ea805900e60b4a02cc059078601341df83bb186e07941b583170a160c4c283803b040232fc83290a501f2008488b808f01be32ea0efd0a5031e0ac2026c059077e0f0c2d785ab0ade16441b0830d06260adc50c804d00e601d40348c33188a31246268c2d0b76)))) (q (q (q (ReplayFast.packedGroup 6 0x22ba495c36b06d224ac8a083a912730edc6c4492b86d60da47ba82491f35249e1ac81da8f1345cc08090ca86df007c006836906de14c434d8788923f0dac1b483d306e633843b8491b8f421f42487c0dd03de015a486c391083123c6261874524cd239e41a9267123d235e19188c18992155c3d491729103145c28a88c50ea622ca43ec74507e5211e2ab87a908a11d163a2855690630da41b7852f091120be1a6928890571f8c4738427119d0cce19982e906bd1f8e216842311ad05a607f81688b0b161445947e18a32145442347bd8a66135424047938d461384632478f8c32448a3c4c77f024212223c2c3410c361bba3c0c34121e11d560f78eaa8ea710ec283c5350a0d1d468df8463a1f6118a3a0c4cb00fa05b22dcc5b924be35fa392d2670266463a387c22704bb030c12e470786da0da429b843b0d5702bc2034689884a4482342c0af11a904a600f800d06d20dbc09481210d3614c48ec4655866647fa327c1d50109124e2a381950886124c93346278a6e02bc0d845fb8a72039c2efc3430361175629c80e703610b7e19982de8b8b14d48c845bf8d3a0cf415845bb867a44522dcd263076e0f0c7a645b78dc2065c29c8fe485bf09dc16f82b08b6b0d3c16445998c0a314a2c8c41f2455163e08092908b0b108c45a450b822e22ba283c36d06d244ca281c50319be158a280c11711c913e627c88f10c0a220227cc5ff0c0221f2257c549095d133e7928eaf046e375a168c3512095045e08b82d089433c8c1df8f1085a30b44250836b074e0ee478f44a186d60da41688f11075a3c4a23ec0dd1c2d116e45983731171045e0748116886b10d479042d1822e0dac1b48f2101d20b4221acf3707523c52168cf2d074a3c5208bc2d1022e0dac1b483ff9e2a0eac790439992721bf446542d1822e0f041da836906d63c4210cd245076a0f2c1e08f7882770e9c1d98d8c822f0864498836b022e24942608d970722240a08bc36b0276045c1cc8d9705a2197c6d780e11206105c692439986d6133493c883a86eb0e4445a4313866a402208bc11706250b461b58369248d05be21a8938827704ec1b4836b0ae615ec1ba413b827608640b7869b1232131c498416f87320dac1b4813b05a20e9c1df8d990d8208641b783ff1262131c26684351236243c41884b302de400221ac6f712810ffe2c0857b0ae6161426284c1105e249c49581d511810e6608b8219087d04ee1b4836b0af615cc09d8375a49217946d5413b8ae60dac16883a71b3a16041b4836f06ea04ec24085310c4e366c374894086eb0b4422c8219121e243437e88b905a2116410c890d099a075441542d186d215cc2bd8d8b06d6361c1d985e51b1908661b4836b134e0b4408b8375074e0ed461c821886f70efc6cc437585a2045c1b4836b134e0dd461e821886eb0b4408b836906d6269c3c4821885a30da41b589a705a20c4c10cc36d06de0862189c36b06d20c4c6c58d97074a367a189c36b06d20c4c1d883bd1eed0c4e1b583691f020eac7cc42d186d60da43c48c42858714a48a442198abe156c2874117822e0dac1b4821884930f0c8b142198432361c1d68d8884330ee41d38d94822f0f0408b41e183c2078c38541f58666159a09dc52f0d1104de39e87b108c1045e1b58369078e0ed47ba40658ade15dc3154063a2a2496a02cc48322021212026cf2f043e3c12024c7bb224614ac0ed40338a56476a000c03300021f241ff8cba806700044a987e50f92012418b8305062600cc02685dd00b2045c8348479203e0ac40c7808500c6019c03490ef00ca1b1c2ed41178002045c02c804d0bba07d43f2411780b200cc00085b109f2141c819813680b3127c000404d806600044a987e50092127c0268059022e027c04280670b7d016618283130d460ac2026c001093e1f942d8850b0276330a019c04d0066116c65b4033809a32dc0f280010b6217ec2ee8032809b1b9400083690dc616c4026904f12a6173420f866b1986332c55d8218809b30dc026800112a61f9402c85c70ca2332a026c00112a601341248cc3193e171c66584110ea210d43c742498bba0004019c0330fc908662088c048413104c2088c7283eb1a8c36d417d8a1642a209bc50b0909016603c8033862e0c641869253224900060be906d000205f456292511985000602c841f03ea00040268317060a079401985a5158a338c61f9067026e33fc12883e10412340c5db80d70269082637286e30b8e233c2c4413780022b146718059083e07d4026824918b20f8c5e04033806605f209ac41518cd00ce09a8cc3186e0b0c1ba803305860b4410483750dca345c2e8859100b204dc3c187e30e4a01a402685df0b760864654437586d61b9437181e50b5616242e88cca85a30dac37286e303ca33bc67885ab0ba21622161ccb3009a16dc02c864f0b22177c3f18783026e0b0c019420980d200ec6e24135841230dc6618cb300760c34189813500d20b440429065031e0b3209ac13500d208660f285fb0b5e17647fe87bd0a02141c15c8ac8826b01641f08655007617dc1b5841f03ea013437286e309f2141c0f28ccb0ba216242d7813519560864652848108b219b45f24219995601a427c8507214a31dc2448edc826b01a42dd8219199e32bc09a8cbf031e021209ac7410f0604d2104c04d00b2107c0fa864b0c5e) (ReplayFast.packedGroup 6 0x3b6220ac4151c3a104c7d444158822105470a44f985c6409222dc03d070d0e6639482cc819301541da80c8841f019c2b7820e86df000464f8c9b042630da1b6cbfd163e18cc610436b888e134c24041a38202068a01fc00d06a608a413b8fe101a60674940803f004248948e843318662026c8944369861e0c0415642c38ffa3ac211ec1ef047909e600680a304f105be00685ab009500be006802f004504d600487e8822f19843774053819e076a027cae9099225ba00ac2e11b85003600688e5022e138402789311232144c00a88f9026a26c40068117098e10b426d8557124a1f2c0298902826b0714006405388860dac1b483730722337448f404f801a138c280401f8f621e7a00ac16f07321d4c479400d801a00540e581bf06de24c200dc0cf06ae400a00ac00d002a13542804015801a05bc28084dd1262076c2a7804e801b240c29b8015003610ec498853f11d6107c28585570f9a04d439d800d003e4234411401f803614dc00a800d087624c4475841f0a162b22006c1350036007c006834320ea049c2ea401b802a24c40b788f3002a24c429b853f02de1d4c16185370ea6006c2798015126223ac00f800d2322142c41d891911f2049c455842305b2040c5648e55130a399a00dc015126214fc29b801b0a22014c09a875306da142c42c88f909f2108c9478fd486db14dc09a8753002a24c429f816f0587161422d4135802a05bc479893080a70054498816f009f16dc479401b8a6e006c2c0857300a6065c2db87071fca013c06c88430585014e00a893102de076c0cc8fe50dc223ca00ac537003616042b9836d06d214042ae85610ab200547f286e11206013c06c86691102101c316404f803604d200ac5010ac200540278053120514de00f800d0a6e14040e9855d0ac21564091857b09f221622bdc36b0af6198c7f28c7d0b1e3202331c36b190a31fc2c7c411120515ee00d8c8919163f9229bc16f073224c2283c35721ad0dbe0b7836f11e513e641d8101123105be0b78185866a47fa0b7c1d1030a107c0ec893106b205bc21d87e1158a239408b84b90aae1f3439d8822880b0cb48b9416f83b224c4900816e80573c2c0158d6e831f1f742c78211228d0616472818f09f2076449881850a6a05ba0c2c18f09f214dc28381170b0215cc1b68369080a18a419b81848a0f141c4954537831e13e4071836d06d2101c35584088a0f07644988427086623f227cc18f03b224c400d8573003e0054006928511ca045c27c81d50cd620ec36486cf04020214946807d024220c429b84270a0d14de1b5836924d5141e47d884911fe34dc44c44f98a6e063e0ec89311056006c2bd8573031e13e433485e489f316042b992010c59063e2c08573031e141c315418f9e6213e400d85f70cc6219c49581170ae6005400682011d6202140c7804c89f317dc00d86690bee13e48ad86c90a01219e43c88cf0c06237a41ac2371e61208e42c88f9155e2222283c01b0cd50dd618b89be84130ebc1e48d86826b04d41048d0f082e31aa09ac01b06d6340c09a8cf680a7006c1b58bc91566014c68542c38c5a19a2094d2711d61006e094893103a604a449881d706ea45b400d8129126210dc161861d0a0e216464788770a02208c43688c5106a244c43391730e721d3426b88e690db0da41b68529080e024428082a30e721d34465883b10da499c26b892490471374280401b80360dd60948a1e8037006c4598375116a10844574375825224c48b6843d0a020dac1b484d709ba0dd200dc1291262140443b88230036135c26e88f9124a246441d886d1282240c36e8492910314042ae80d9108521de09481cb1261210e00a80231fca0c1418b80010495006e09489310a0215642ae916d002a003400d86e122063f9405c8022904704a40eb8930903f1b0c336458f9dce0854784426d8886040413687708a1712e408b88d90992208a22dc7e1003e00341b488f3103e22cc28584b90b1e0d0c83a8061112a22e4093810308b6396a2c7c81f10860dbc42388b9112a163c846809b10ed1f8e0828e5a8fc31f840e8888086eb116c1ba8f7488b7116c4574129939e220c8b688f915961f8c3368015001a239408b86c9025223cc4a081d51076021403e8932825323e4006801b22460e5c682878510b202e445581291232222404d8ad0959745b444188f9139e196c5654ad3993a499a568c1051b7d2b3e7978f1307523c7a565c015001a239408b842d1b8a24aa562c53f1205273e8b6865d083e220c4e788f322461f841cb8d0511ca045c25c8ac509b62b264818859107622ac29f8846958b2394479812906d60da447c890310b22464455892506e604141c88e58957713242c749cf8b0215ec32189cf066e0d448f049cfa2da197444185810af6190c0e889cf1282240c47c88590b322222441d16d087645b4283894122da141c47981d522da239408b8883002a003441d808500fa24ac32d86c91267368c3748da691e7250437d88ca9107239421389028a6f0db41b485368d5716042b986ab0c5513e627c89331106180c4794a1f83b224c24e7c229066a039c12849bf800209323cac32d0f2926c62a0886c934f180c62946ab8a6a18a229bc5370d5526760af8e289317146442349858d9a1f4a248c323092125b683a81da92a74a3c8df48bd84ee46721bac8bd06ea)) (q (ReplayFast.packedGroup 6 0x186c9254865916e131c4564815902a231a431c349111d114e22990cc90c30d4c169485d8cba09a2006c1f100191a0617391c48cfb0c8c29181a48adb1a0433e856c803b21740eb801d001a236417e81e703d61af4165485fa1b2158a42ec2e30019209e2218750803b075c00681e7002600740f582e311b20bf416481cb029d0a26413800b003a07940e581c5105220b443f88a1109e048444680ff03260d241138e2f18f6393c1ad82892085216e29a91de909b1524269856290970d4c133483f84b23bb2414c1e703d20d5c41b4827863e0c8443948158dfa24d23f5c6fb127914b619d852c8bbf177c40a88288c9f38bc6de82371c95177e41387eb11350d7e29c85de86bb0d3c172835d060a0d7a1aec35d0016004c327435d86ba20fa419c1e703ca08dc419484583ce07946e88d190426371a41fc1e703d207ac0f28975063520de06782649067352c7558587842e3a821aec35d03aa07242c348259d56358c1098ee69043002c0098084902b206c08288148fd703fc4254483890624f22dac1e703d61faa2c3c1e7002600740f5834f1186079c0f585b48a070d2c43444838df224d2006c00d03ae074c41b885501fe229a209c43d0ac500360eb883703ae074c0ec81cb0a06007400581210826212c26e800d104a213426288448827075c0e981d90396140c00e800b0242104c41088c7039621a40e581d700260074419891109ba003448e814f026638a426288e0801b149c2c1857d0aea161c2a484470ac6120c21c800c90670d2c29292890df220cc21e8934906720cc490483d8a4e13742b148338a92135c2b1852712292086209889b1126216c452852709ba3f7439c874d24ce22742a486f90ac610f44514503906e21544538413237e1cf425585030d0620cc3a088e08a07231c8df873b0eee0ca416c8ff705e60d6a209c57d0aea002c009801d082612e427184dd09ae049c1c58ffd0a06208441e881b03a6158440a8105010a18aa41ec4130972138c26e84d70a062084009857d1ffa15d4005838b003a049c41e807903a61584413862a907b12e441080130afa3ff42ba800b0716161c00e8453024e14ac37081e503a615642b081d90396053c413862b01c6037402b80230a1e0f4441281930a3e20f444e889310b6110c8bc854502661ce463a8770907b147c19491bf0f121cf416c828d0f6244d445d4825907e213442088251079209e0808103107d208644b882111b6040c0ec81cb115a217c412c2d90e49205e099886c8c5718ac40b8e61077a396240bc3ab0762396a315cd2f1a5a0e9469845038826137426b84e30a06072c4314503920a226c41484b90a8a04cc0e981d9109622dc07f88828827074c453800b003a075c090881710ba104c43089148827104c41b84cb097e0ca48b987390e9a18ac07088d307e6140c445462b8a56158c2a489208a070d4c8a944138a06147c082852b0afa004c0ec91bf103a1ce439e834b0e9a1ec431585631cce14ec2a481b9104e3ff42098e628c5718ac21c867b104a479441045038a56004c28186e10b0600640ec88650a92158c31584390cf60f647ed875090cb04140f38e3f03ca38dc19481b3002600740a78e29026622ec16c88e690bb007400581d70242218440b88a710ba212a430c52b10c9217640a81d910820b64295857d0aea002c00984550206217472b88610ac618ac21c80e90d960e344229017043234ca430c53b0a9221b4099884c90bb132c4224817902e072c41e4817803a002c0eb8121114e072c42e83290a56205c07f886110c6219634d84850c5642ca430c52b0026140c40b86e10b06006428f91730e7a1ec443285490ac610e41ec886110be143c265837308821182432c81703ce079443284bf1c6e38fc473c2130f1121760e5881705b2076442e48e5827e4282315c52b0b0615d4376910b087a10e431548df8d36461a46cc00b003a07ac0f282af055a1a8c09148cf8a82151c60048c3a4060b2a419c833114a0b6446148cb884a1072462c31f05ae0d6a45cc8b91a823a1c0af8e26917322e469881591ca922e60aa81531af522d6135804b04c922ce09d8d8681a309ac8cf80d0915f475c7ee48ab8f26407c83c489984ee417244ac5410a32133442348898dba14743b7485990b21ce2277c51b09dd220e16c886c848f44d4123859a90f308a443c48818452400c43cc2651fda05bc12548778a72448c3e987f9243121b61a58867a31e06da231c10108c521663a683f2909343ac1f947518a3e04143a8449b8266126a123c7b10e91091612282470635210e35e813f22c920ee19e869d235920c62bb82e304ee15e42b786aa8ff30d043fc89d90f76183c29b482b80de4062411c5ed0ba214da3fec53f152517be221853d093104f62a490bc827304e409e8278853f150414f8556811717bc04583d8801b003477947e9801a32c2086c00d02191a7e006869e8fc300348cc412b801a04aa3eec00d2335034600680d08e4f00343934753801a33d2394c00d210d022600680888e3b003438e404b801a012a383c00d22311aae0068c6289d300342744663801a317a316c00d2299175600690048b6f00348ab458f801a45122c4c00d22bd0bbe00682ee8b0b00348034581801a445a2bdc00d20a915ce006904e8a6f00342c44021801a0082285d0170aee0f62280d01d000a) (ReplayFast.packedGroup 6 0x2d437e892e90d30f6c05a836106ce0d94891913d0fa617dc434867b122e117c3d987a107d224bc21688e290d302d4434890b0a3623ba434c5130a2a23a242ac6fb127d214601e910e896b01a492c84b48b770b8c2dd48458f5e119205ac0b503b22322209c5270825210621c856290770f5400c40c79fba149406344698a92236a05ac1d7016a20e447b843903a6072c47184690996131441d446990d6215c41684691077245c4268922906719a440dc69105dd1f061cd90190ade00141c444df87120daa1b1c073202d02d626f83db016a0d8c2968855087a24da296c5270ac613f434d8d05159a4314242436383ae072c1b0836706ca14b4471886b127e20e448081950696206c0e986dd08420d8c27887c110ae22443a187a1155e1b7c15183e91082221a296c5230a42074c42841cf800a286205ac1cb122e21ac05a885710d2238c2658844816b245c47180b50996073a05ac195122e146c47184df06c20d9c1b280b5127e1b74480881b08421dc43cd87ad07d6117c23080910d0603ec29688a8816b06541b0836706ca0d0c3e9867b016a117c67487ad10361dc226fc4b909ae248c26f8857106621ac23481ce906720cc26fc4d7124612e443a84df107211a441d48758972245c434c82d108921961a4884a90c70e1c1c2800524b1073e0e78838803f0fa400f845e90ab074c42a44698a8a11a481b926690ab20ec1ed86f911ee0d2c49f885703e222a4422884f8a46212e19182d91fd61b7a1b1c0c306c521160eb8838908302447ef88a89077072c43548338386215a418c52b0ac520b61b083671053147c080813722f1208e13b909a9043071c41c481d8f420fc21b1c36306ca151c80881b89037151c48047f985ae3d92234c36706c604cc24c446588ca139c23447eb835647ec09347e18b9a0062020c22905fe09f41268fed0082004a209c4d708251ca6114868e8e3b183400c4707867e02b47f646b380de409a355d25522b91a7e1fe8d4c8ce318747fc46638c3619a2327ca8702662f42316cbd70dee2f6a2f7c1cb150d177e06782688bab17542ef8949020a268a2efc0ff0206286a2eac9fb1302040459e45b78cde1aca005c00b115916d600588808337002c0cd4139801604e22c7c00b1045162600587f88b0b002c43b4583801620c201fc00b007d09e600582788b03002c4e1410d801604322bec00b0d3d15d600587e08257002c0954537801617ba281c00b0e5113a6005871c8907002c383435d80161aaa177c00b09d10a2600586628403002c31641eb801617520f4c00b0b6d079e005858e83cb002c2c4411780160bba06bc00b0b0900860058580803b002c3384019801614da009c00b0041003612282008017002c1ae8482801700640058013010a062c00e886906ba035c00688bf022e004c00c800b010a079c432887503d622c444981ef03ca3aca0f3c57500161a6c94384e12415045e414801881af004c0058019022e021400e886903d620ec006835d0a06035c14482d7114d035e0058019003a160c2be857503ce07a49438619201610ec1c5866905fa102432180d704c90a260c58f0701d2073442781818aaa3c1208bc0190312208400cc5b5003a21a41ae800d022e22fc40e801906ba00740f5883b11b20b6c4494117803a21a42da800d06ba079c0f290ff022e0b5436586cf00321f4c3f5882d11ba132c484877f0512076a08bc01d03d620ec46c82dd05ae206a00cc1e503ce43fc00e88690b6a221400580190d961b3c3e987eb0aaa04a421d8661022e02e468283970302177c32747eb83ce079491745b5803a21a444281cd0b6a21140f5801d10d222c417381e503ce43fc00e886906ba07a4419802b0c32196c420884b10a916d600581e503ce43fc00e88690b0615f400c80b90a6a186421d86ed0cd21b0436585b50c8500761ae801d0fd520a60058013214d20560ab81611a71140e46385031052218a00ec1d30039120e40a800d090522c6175883a902b2054496485590c623d442a8885114e21fe16b8790909f213c43f879111d90f7604d83dd155d210643a8841013622c246fc54909ae182a3f5c7eb1259236e22384d309611fae3f588c691b3079c0f28824808b1f24022848691a719ac2f6866c8827152420948c380ea1ffa45dc6a30da922de35b827f059922b6298869b1a0a184c30386f10da20bfc2f090570a6d13c629083d309e122962d0859f0dd90a961528dca914700ec4c1417da06605f20cdc19b0b024a023f2c7e5081101360268eb091030d4c114826504161b841a088810b02066c8e7488186821b841a98229250240ac44048a19cae054c6be483586a60c3c13f88b48fbb20d46ec45ef85c61f72198c4bb0bdd091600082448347147c0d143078a460cc209dc3b5027509261dd8248857f0c1c15f47ff80021ffa426c52710991d4e17388e487f314c446f413d89a604f21b5c52706d50dd6184875281170fe404542a1860a0dd20d6c001193506060c082a1035a049244ec32723e10a1619682848d570d4c355489b86763b523eec3530fb9094e6a68252912f063493b472985c61ca2200c4e108010a6e000829a85170bac1454753862e1d4a447c27f0cf1223619d8626911741e43e487928c4b0d0431290ec90d30d044344883816241ba439c6e123dd21b616880d90495120e24188c690d3))) (q (q (ReplayFast.packedGroup 6 0x1cec3ce8aaf155a0e5c3bf85f7157a441c1b98ab8811f22a4846898f1732145429f8847166d00c650a899f0a2a2e6429f8031158e314c3ca809b0bee2aec6828b9e80630d0431f899f00c248cc0fb834100c214fc0c985150aae211c3e587cd0e761e7446485150dce459c34e9191072e188427a84f70bee441c58880310122023a0fbc6331765023e35c87a507a614fc11985150a9a154420e841901760e3c25b8143087e023c6868fc51f8e07dc3b8866f1d62115c346492b82022cb2005c00b1a09249657b85ff15f1248e086835e8b1f41642c748f5991e069a020c22900810da601d803906d2439a259cad705760ae42594215842a3ac21c6c03d071918f68dc8a33147a14fc47a441d8a7e107218dc5ed0b8e18f210aceed042a3cba020c20b008200bc18d404184fe0834020429b8536092a490c1591d35247e2cf91c2923b13cc83946bf889a1afc447491b9442131c51e49199d663bbc10a8f36922f15c41014915a47a3c12489cf2d1e260f046b4462d8aa218b45ec49099212305a488cdfb0959242e723921d02ca058c69445658ade1592484c6f7183124167338d9f02a63a6a481c2510b56092a308c56d0c212406105814d214123fe42c91be91fb1464263895291f70f2c1df8d8891f3131c5ed48f7899a0a7a47ac4c90206155c14987190fad23ce47986fd0df630aa479cbb30dee2ed2477cba3142a2ed438f899e91d72e7c264899a8b7f1a7447585be91db19ac33485e1090523ae8d7903891d31a842f186da91cf08b400c46218c420e5a129c3850b5a094a472c447095a01cc835441b8a7e0f4c211841a91c72d848b9898c91c3111c26a915891bb145c28c8a1291b714642898a0a91971354903885789aa1ae442b48c997462cdc8df8a14917f2dc460c91bf149522c624f824e9153186c68247f7807a1fda449cb47144204145e74887a0da3bea440c07902d917ce2f991ea90ef05340a2801290d7210c836875290470b8c41147e9867e065c18d8ea90452190a311c4f5178518463118611003115ee0fc87e8853b000414e4201a282092449c8f74811f0524100857b011d218626684c9179d215e223857d11260dfc6ef413f889a19e200ac13f002920e630d8fec903b144c40e482186a621ca40ec51517cd1006223852f08011fbe55286f7154d049e0088005024d1fae0cb82290fd603cc43947c5938e132460647c3841a21823d6cd0523761834144478786820182394c3410c361ca43c243ed8a2a131c1b9855712360fb238ac27d00251886310860f00311c465d586fd18411c061b983ea8d5f1abc38a468b8d161fbc380456d8dc640aa05ac711016a15b2076c0b501d9000e05a80028e2302d43884705816a1c1238ac0b50f891c3605a87868e0302d43e146af816a1c32343c0b50d5d08ae115857485431be461040d381fe04045ac40d18a3a1a0c8f940b786ae066430e83390452315c4d282b5054202dc17780d301a115ae08090848ad3149436f446786922c7a1b3c6fb17550d9661186f718410106241804086c317dc1ee42df8a8e18cc06183f30e2a232a022c1fd219e01120e3c341035e0e146a685ad0ddd031e20f8556816b23241b081c7122e24fc0ea883906ca1b7442b80b510d6150406380fb01fe22a435182de86cb072446441c786c2232442b80b50a32064c1b38365127e1b740e387ad0f6a1dc43a185410e3e20820e3c361127e1b744648857038e031c08081d51071071e05a88570a82154c4358877038e040441c43619192215c05a8519066e47f4443873d0e761ec43e6891706c215a447b853523221bc4454867b08cd15a68fe8917016a10c446d81d511010d8646491fd110e245c39e87b10dce207442b80b50a3215ac1b083670ad224dc38088b110221fb445f88a90d0e2364440845e917f245c45f80b4910f23248fe89171192215c05a851906c20d948df88a9072e0ba48c8869d0bee14d447b8aaf110e186c4ec860f126e10c41f4879f0f3a1ec43e688db097212ec36a88931245236e42b80b50a32155c43b854102022086410886a9193207446448ad884e155a42ac57d0da6178c8e58018905b09fc438481d816a1bf437d882d103a22b442a89371072236445488bf917e131c47148d989b6459c1cb869d05d6079c463c6b90da9215642a80b4903b02d442a80b50dfa24dc40e88b0917f02d442b91bf020a1cf43d88876916302d442b8367122e248c25d88c7110e22c447b85350c32464445f86ec918f215c1b38785211a22fe33d8751115122c642b80b50a320d841b2809b155e1cfc39e87a10f620fc443b85f7020a0e5c454481d816a1bf437d88570a320d841b2893f126e14c468292870f0217dc47b888701362074557482d905a215c05a851906c20d9449f89370a6234143bf92870f0217dc45488f7110e114404d881d903a1cfa416c82d122d22b648b893f126e229e68284d50017002c309860711271ae435a8018905b02d442b84c9105922462fb8d04818f215c0c9836706ca031a442c43b1d95119e42b836106ce041423348758a9a08040de4869845a08ac866485790ae02d605a892e90af215c43a8869122e13240e6883890eb21d489e893e910320e4264891690ef0d841b3851308c121a605a892f10ae21a449f887583a21bec464486990d2448c47b8619126e21d40e888c890eb) (ReplayFast.packedGroup 6 0x28661a982692296082c06b48f7836a0dda475ca7f0dfa2a92440ca7f0df62a9a411c8810862208a440c51511d622042ab475d85c6370a01fc2e3007d1cb63968a148c7b2abc563917915d106d60e8863d036a4804553463d801606d431e9201149518f69008351066614545b8818515f223dc17982db03de46e2195c9a30aad0a563b08757113a0a52183c65516e106d60058351036a1bdc1998b6f149203fc172831315ee1d741838c170cf646920dac00b03ea06d44ef8a05065606144f681f5140a145417288f705e628cc21182db03de18f426a91a5219e28842668ec2836b06d40c28a59130b18146298a92836b07d428a818505d21ce439d874d0f9a15040fa83510a2a1af417291ff05fe0c0416582cd041a04b40da80bb04d618d442a89850846284e4308556930b2b7c5ab875d17f10ba636f8aaf156d002e174800b161d25de59286f71645002e174897d001625dc584842d099a26140e48a6093f72abc216928e930b15044c5865515fd0ba6174800b03a226124e7c60321bd270e3028c2a937f14fc56f42e98016480417449b1885a26aa4c7c74d09e1258e1f185568ed72fcc37b8bf485d30ba400589b317ea07445158981069a15041a786bd05ca47fc32a82ff13622d4211fcaaf013608fa29dc32f0c0a1b74557809b0e721cfc6ae876b0eb2436a174c00b137e0ba40e4895885d326fc00581851386089c29d82e903a2072455389df0c761814197809b0e7e35743ac867b048207b4946453b8a760724553453b938607440e48a8712c629c44ef842d0eba262c54b853b131d270e0e48a58937f002c4df89d3138625bc302832f03a22554557809b0e7e1d6489349c3830a002a4dfc34d137e23de2a0834f0d7a0b948ff81d105fe0b3409681b711ee1d1c39d8aaf144126fe4df818515f126fe1a68541069e061435e82e523fe19540e882ff156e27b44d8c2cd01fe04b484249a38846301a47bc42d11ed263e26a834f0d7a0b948ff86d911ca0bfc43d82ca930b3a9c8fe923093030724547497783a227da4b1c959099a2a1a4a9c617195920fe799883f1c091aa62e98d0083f71aa408f81fa929717fc3018a56929325dc4b881051285218643089ab098e27024a0c42d08622f6249fc9ab06e6270249eca3307e6277a49cc9d10992305a31dca59155e277a2c7c94b155e258a278c9b912fa0fcc4ac40ed8dba13c2006c5ab0019017602e80ec855318ec2c7429d85520a72461c8f3206920e61a088388e534234394482d8d6e20b2437c86f1185160e1a9858281db170c0764937898641fa2c2c1e90b0900fe19c803e91e31514478493586920d2c530492f86920d2c52f400b925e002c499cbc11263109c5f0492f801624b621688e388462f1a46bc8911706109c5b9489188462e62440c42308622e5a21fc43f1716108c5cb443f885610c45c1400b887e220437d8b2511021bf421f800b14c22c3c4be8b230a8214544538b1b0992155c3e6873b0f3a1ebc8bc89f70fa6448c33d85f709de2c22440cb07087f002c21f86fb11022fd455389d3180e150428a86fb07e61d343e5841d0aad220637e888111ae238c37e889111ae229c43048e391022244453881d0a82155c3e587cd0fae1d3439d877d07e60d245fc9179146641d44238b5691af1bf444888a71382207446b84c71355235e2a085570f961d341f989b8912327445f988910d361e1c68287d315ee17dc1ee8a48912314542a08349182e1a3426485390aae46443eb8b6f0efa211a440ca8f12b22a9428a88a7152e132444087fd0aad22061a487cd0fae1cec3be917913be41d4538884785b20c7c1ad443f8016267c21f914314fe2e3404785570f961d341f98b98887f10fc4cf8b8f173214542a083f305be1d345d987cb114e208e91985568e5b2abc563443f801629fa142c0fb1101000e396800283ef14540fb404f955e1b7c556400b80161bec0278bf5180e145429f86fb13a6107414281bf14950a1637d8847050910762668bda850b208c5b8404f80161bf40278b0f12fa2c5c59185150a7e229c58d84c90aae1f3439d9179037e27da027c00b0dfa013c4d98be117e614fc4538be7103a13242ab87cd0e7645e40df8a2a809f002c0df85150dfa22440278349146626e456f83dd109617dc1cb8b56809f14541a4853f050a1074453804f246e27b42ab83210fae1df41ad82d910462812027c53f0a2a0d240278c53013617dc4258abb072e2d82027c04f087e2ba220ec53f0a2a292457b841d0d190a1628a834912aa25bc4e88c53044e026c45385f70f2227041cb898d024a0414142876d01c2320a448c6fd0d1613b429f8553146630143c38785211a2fe433d875116ad1a2e28a87870d161a343c2908d0cf621842ab87cd0e761ebc44883230dcd224651e8a051442040c8f246e78dbe238a346ca4911ae305a345c78712aa27444e0908d096f263447e89aa887f155c3d49178801706fc0058b98806319bc345400b801600c45c78bb5142a166456340318016267c5c78031011f13345c04031806213545da8a150a7e2e342ab87cd0f3a1cec4238b370d460a8c7ee809101f6121c1b891070bee407c1274031971a14fc2ab87cd0e7623ba005c1bf171e2c1c4cf8031142a023c0058b9883ef026c55d400b83ee12e4005898e883b224462941f78a7e14542ab88470f9a)) (q (ReplayFast.packedGroup 6 0x1f34176873b068201840c28ba322e62852115c1850e21069e2a888c303a2002c1b2926d098615444618515045609b421185570f9a1cec1838aaf034e2bda183ca490dee292a136cc050dee301a115c551030a230a0d3c6f7060d05ae32a81da8133108c43e404f809e06fc027822b0016074404c9075108a41d44f8888106761c8c1718ba3176a224409984c324da14542ab829f0f961f341a3834d0f6e200c5838fe3142e1ab433d8df3204a4454105905a8133002c115804f03a22eac28a809922461f4c89e8a1f0bee19ec0b58b3717462c1c081834d048d05ae53b8a4d14c6296c19391f7044e1ecc3ac8a548133002c02781d11756220459b926d0a2a0b6c44881330986155c3e784ab02d5013e115800b013207240d380b504da002c11580990392090c0278a1485e344ac857866c809f130c28a8981009d09b6005822b013207245068abf155e1cec3e68243126614542ab84cd16f1069e1218515108a28544f8809b065a130c0d3873b0f9a1dba060c19304d902fe16d8e30813308ac04c8376816b0cf434e839705c609dc8c54099a402002c93682f10caa026452c8aa7130a277a04cc4c30a2a47fc1a7831d060202642118adf146604cc17487390e7e1d343ac859b05ea2d5c603809b0c0a357412080ff051a22ba04cc133032a130c28a8557053e1f2c3e682f505ee0d343a687a50e761e74401847515c20ba405d8a4b140a27b44298a3304d6181450b83d3017e03043178b110ee217ac20c8099088a0e4c05a42f198462bb45208605155908ae1788515001608ac8318787211a07241219235112223be2ab87cd0e762322115c2f1037e08aa231c68323ed08ae00582f1039227c41218a15146a2cdc28a8463045505ae0b5807d1701118e50a84c30cf61a8c5d188ef0886118a14ec6a304570ce40cc835505c609dc88a91af055e3aa40fc829d051208aa51ac4c31122262a4f8c36717510bc60058a3505e2130c3c28729211a19ec3c085310c36448c28a818510c2285459b882f160d218653189d5104e29da178c61b22461e04298908d024a1ca493685150aa2034c0e384e510c239bc72e8ac507c20bc44f84ac58a2a39bc72e83e10aad2aee0808b60860f130c5258c0708460c1a51ac00b146a2aec0e88881173204cc261851508460a7c1a68a1b160d2aee0e88baa946b49b451a84c31576061450a8b990846262c01f8b369577130c28a818511022c1c5cc8133069a108c14f4a35830a2eaa183c98b060d28be1ac837693af108c4eb49ff9dca3052069c0d313fe040c51a42f18f961f343a6873b05e1275e2188bfa85e328bc1f989d68347064c2219173034604041784a2f945e1b7c5a94ab9845e06d2559c321063e2ada556cc5317f929b62118bfc88eb2bfc22889f6845708ac23a4a5f863e07bc8db8a5785f20a4a2ddc74f05c617c48078cd887bf1a742dd42f188c20bc41ef4937820624da439c4c323b908f619382db03de08f411d809105f221ca4f8cafb131627c24ebc9d70dbe29b2499c4231725240615a82ee828b184c3038288818f1b6416682cb0bc23402005c0c7001626ca01fc503063200fa005c0c70016295c49986fb0dfa2fd450f8bf282331af41a9819706760b8c2c1827722ce1d7448090830032051429b917f0232004c157822f0539286611783010a6606c450c80cd01ad295e063800b12661bec37e8a2b17ea2fcc4538be722f21ce43a68a570fd62a3a52bc51906963f4c09686bd0eba212c5a84933818e24cc5c749818e761f3446b85568ed748043b54933818e24cc06389b30016031c0e881f516a228ac4c08895178129560f7823a9427274437e899e9363314c4dc4845958e1bec57c40c78016031c3f5c0cf0ed917ce2f987eb07b107a629f8b98818f07a406389588bf707bc75b41e98a82031c00581e91ffe274437e8431133e0d440e891fd0666255425bc4b7138107a62a08515001626c452a899f0df6274c45389c1142625543e981e90cf618dc2f0866b127e218442285fa9427002c394896f114e26c428a8aaf0e761f345094a55801626c42a0851503a2255452a896f01362abc39f873b0f421f342ab8a5723fa218252bc96f13a6181458889b894ab0b9418948458aae03ec42287cc90e3178c1ba444d889a21c247bcac70dfa2bda411ca150df6292a277ca550c0a2a8a0dac35320a5031e47b81b50a2a154427780c711d6230c2a0834300c2208c37e89391282155a411c5151045031e27788f7036a002c52b800b0a2a150452f86fb155a44f40f486370bc219ac43080c6955b145420e832a94bf150428a808f0edf22442ab44ef91ee06d42a887cd0fae1df43b788eb118614e48c884ef06961bf44238b6e89df154446191230bee1f4c33d834300c21ebc3ce894109dd1dbe47b81b500161dbc52bca1f11011dbe3eb877d00161dbc1a586fb1436287c57c83210f7b0b741ad476f80162e642118a1f14361f341e98541032a200c3ce8515176a2b1c36e8605142e1dbc883867b08820dc422b87bd1745287e0f486370bc2083413480e10cd5286e1a98197067e08a40568fed120615b424182ef1fe921ce8f4835e8fd708c4133410f8236043c38ac0cb019a004a059c0b306861b841a98197015a3f843f5835e81670d4c0cb82290b6a21cc05980cb019a1c52020c001008113be5d184ef1701) (ReplayFast.packedGroup 6 0x270426e8acc8c7b255455787390e9a072c4ac834b087a14ac4dc8547037202ec31e887f131918f619e86f10f761a9434b82ef03ce19ac2e682688b1f26cc4e6858f12fa25bc1978605044e18f40e9823f128d18f630283dd03a625522c7c9cd039627344e981d30b1e26ca31dd1bf05ae3faa2c7c95903e2163c4b9895b128625c42ffc34b10fd163e0f8898d0bfe0c7c1a682d706b61dd43bb874d0e760fcc2c745ff92ba251c55787390e9a0fcc4c945d9813645f455745539436076a1cacfe705310d1e291860301362abc8698688855327340ec82a913a226cc0e9896f0c0625542918aaf01361cfc3d0868913710cae291924c85530d1c1ca82a9133625ec1a481f122161a6c4c489bd05ae0c7c1ad87770e7646fc19544ed839625621cac347068214ac3dd85f7004a1bc433d81d304520aa44cd895103e201844c489bd05ae3fdc138882085530aa44d943939f063edc1e08da08553074c15483468637497410c88b2855314ac1a080610f761bc42d3838509da14ac2c483950a5616241a087bb0de226ac217855301ba0aa418d85cd107e25f2154c52b068216244d5806103e204943dd83930552176441f89491c8917ae4a38995020a25fa2a9c91313ca1b2410085d912290e562b080e901c218fc4d585530b9a172c4be83951c0e3c6c1d38f268aa7018c2ec897d072a381c7a083bf1e3513b62958589068201843dd86f10b4e08a48b88445135610bc27680dd0b690e4e1c98f1f07523cba276c91309ae1b2410084758ba2427c13480cd2031111607085b4887f1744218d06d04d10e5631989b887273c4c32886591e36171c78b4347868e272c4d68521139217fc17b818512d20e4c04d8aaf0e7e1e8434489b4872707444a7434783b20bda195c1d312a10bde4cf89d105db1be44e9426d826609b2174cb49084e2ce2142c2db04db0bb436f4245848a27f40818a22848b03fc0808b4a84570e4c1ca86ae8183013c0608bf304561bf45c7422b809e03043b541c1a3561a9c2f882af048a403a060c04f0182070428b8bf5227a20720e0c04f04da030429c878115b60d0c3dd85f70de219ec0058be9045607048c8913d171e2d445f382d9020647dc3d987b50eb21c6452f422b818209b429c83430de219ec005804f17d22a3c1158b8f24ce464489e874716a20d1c5f3426d809e2fd437d8b8f04570744060c04f0182146451540c18182013c00586fb17d228ac5fa822b03ee2d42115c2d908a21cf43d8822b15b607bc8dc82f3109508ae3c288a90cf647dc5f340c18182013c0e48b8e83ef423405a40c18182013c32a8b8e8183013c547804f018207dc9008b8e83ef28ac09984c317ea2d4407f82db115d03060058be9009f002c02780c10dfa0d642a887111186130c0fb8539068646440308b6f182e0b640818725037e23aa0fbc53d06b2154446186fd0a2a29240fb8b6f0efe250434641f7898614f44a0898a818303040df826c818324b4005804f018207dc261853d06b214542ab87cd0e761e74115832b050a1dfc1cb863d147a17dc2189106850b013c00580c104da07dc26185150a7a155c3e6873b04561f5c3be82f706560ba450282d906ae130c28a853d0aae1f3c25587cd0f5e1e740678285147a110c081846108630dcc51042858a2a14c4682869b00c217dc30983011622441c13588b501220dc432e844901d60a1424442f7816a14541748a0508ea0bdc4f6432b94662abc56f422b8016013c06081f70a7a08aa0fbca6d14820cac5768bfd0a7e314c0fb85f71a0a3032195ca410dfa1e1434588a9211a19ec2768553181a1d445b2426d8182013c28a800b24da09b429c91230fa61e042fb867b20ea44f4195843108462a4c33d92670e8e1ebc5ab91f717f110c6261855711e21f345388347152d0cae89e907524da14545768b65181a0b642648103143e2c7c0d187770ef61ebc88f877312c6119217bc2d9034509b6496800b24da0304027851504da0bdc26188f10aae1ea431d42f7a4da290454e8aed03ee2abc60687390efe1d345b28fd3112a193a136c00b24da0304027822b8dfa1a2a0d3cfd703470c841a4835a8183013c00580c10df6308c0d181bf154d068e37d8515134623c2060c04f00161bec1ac85151846208c29e84c3145e030442281a3155d05a616c816881830d6441184c30a7a1bec28a80c1183245e40d1c73b0f9a0caa060c6fb1346130c29e86fb13160a745b8404f809e06fc060404f8456013c00582f70346069c218851504da090c947872c834f068c115804f0a2a002c5088ba7158614f426181a683470bdc115804f001610fc2188a150682145413682430e22155c03087cb0f9a068c5d1443f8456013c5d941a7955e1cec3e681a685ef08ac02788f28457072406041a7887e155a060c04f0016069c060853906861f4c33d822b03a22ecc030919108620bda1a3c7af23ed0bde5d18937166d08ae0e887108183002c02781a704da49b428a822b068e11142188aa51766292457b8aaf0e721cf43a687b10b360bdc06091fd182d111628a85570f9a1cec900872c868f49b43888aed066e01846068a4113ae07da115c00b009e069c136822b086206145d942ed81fe475a136c4c309921c448fe8c0c845749b428a822b04da23ac8fe89df152e155c3e587cd03471cec3d781a284db14540998557053e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b412780a1015203642ba81bc847f289451b8a1d09960dcc72e86cd1ca108f626583730de61cf20f0c23d176202945f78b6b16422a841a481bf03c108f65908c2718020b7c5f741e1909e2912052c0a5139a07545d840a5811206bc1ac80890c7642343948b6b0d1a2fba044c0b5011202940ea823f158208f43c79287046a078211fcb6b047e02240a280a4847f02940e2823e84830b5c3aa423f811208f43c780a503aa304c5d8921b0c7a291211ec0a503aa05445d884ed17dd08ae065914a83e71d1c14391f482d30cb411f40a5a40208ac5608b3103de266416d8327011205a40f98a0f01fe08d45c48aaf0c9e148c39f873d23721d6425582f9048217dc68280a5173908ae1158af2846b14d430c843b0f1a20cc376422b96d6273416c808902d207cc4e68235019e08f409291e303de08ac71782052256418485787bf1c86392c6de8e491a520f9c1e18bbc847b0d4c68280610c0e184c41a83010512472445a423583b607ce0448a1f02d305a45d841e39c621b3471b416995e6078c4e682dd01122dac115816903e508ae29a861908764a1c376866d024a478c3658e4083e7068c59041698eee1d843ab81ef02d234142fb8a5f236e03fc11389f282d31de425587770e7605a48f18a370e8228720f1c0890f1e06fc07c82dd0fa619ec89e921b15662bcc5b58c1306b607bc081839483c32ad455489e715c60d240894131a20a2c82044c13103920222098c13103aa02260448bb083433c248578eaa826304c40449201158105a62028aaf17c504c6900896d03b60224598832713320d0c3e980610cf62e7408182db03de0a643b38737014b1d045bd409d80220014916409789ce1262044c089184d024e2fb8a5e81132bcc0448bef0a6a464404e9091026208d40448bef047a14d45228b6b05b203fc049858505ea0bcc0f791b90526147c3b28c130eb2078c68240938a6a2dac07f82d90eee1d8404982f32259024e5b580ff0eee1cec0d08093012e024436f84eb0ef212ac16c8193019e1db460e80a503c20be413a8273180205a4067876d06aa06f427f81f3052a17dc2fc85fd045611d4267423d811202740988bef0a6a2c841a485850eee1cec522823d22f21dfc609423d8262022404e8bef0a6a2dac16c8b21069216143bb873b044e29140c99179109613ac6098d050bee0a520b4c12d02d213145eb42358262054404e892683e70814895840c83c717dc8db413182622a840e289cc82630d6431d8535232204c41ac863b139a2dac0cf812f1825067e1a5811282630274522412f85ce1e343d640a58ec21cec0d281a105260a5c2758237046a227204ecaf3047a022413e81bf154214e41a181bf243616143bb87750e9a189c05788cf037206dc05d812d026204bc2dd8b21014a03ec0cf91230fa617dc33d809d16d609dc49182a720b9027616c876106421c6414c911f03c607cc04387050e4202722ddc30b18011616423919116d509f60448bee847b07344e641c184e21c62044cc2701122bca053c7570ec208f2044c0a706aa0664044835907b618ec0a886e104fa033c2c2833d04ee1d3c34e82e30b76070437a85bf09e606f22c2c603064229145b58523047e0bd4425427d948a1e5459040a78112029c19e82770d3a0b8c15781ed22ee2912053d21b06b20f6c31d8a45109e2daa044c1bf243614e41ac83db0c76448c3e9911b2322019433d85a70d2216142f88089014e2a82044c343032e0c8437083530e4e09c413e808906be03ec5b5871985b23fa442340a786b20f6c31d8b6b108e1dd43a6903f1641022605380888e03425c169468d89da03e43c3868d0e02071455047019642304c47f8c008de71ec423244ed8c7603e40e682e7028a02d4379870116b62ad404d832b0e7e1e845aa84ed16811c0657981cd05ce051405a86f3038a486c43f46f393ce28dc50081ef05ae3aac85887c9219e3904780845d1e1d1a961e98542828b0b9c68281452375069e0d383f28c771a945f74113864618ea084c1090226004a352c6a517611a9e27084868d4b1bcc5d880f9038a1a346138aa12436233c60082df068e2c8457985b5007e02ec5b581b90e9a1dd4462468d839a2912310c4db22ce1a7417588c70c41193e560809b141d150e2a191308b1f0b5c4c644ed8a360f4c210870087e3150c1e98421121903e607c81d913990bee17d83f28553089c1a6853a81f3273415483f109da267c4d9858f087a074c0e589b901f22562220c527090903e62a3834b032a0f4c4aa83250a421b742bf8353007e263416b864f0c6a0bbc144827f2392270409291bf0d06041439c873d0e8642143b88763101a04b422082990dd60b4c07c81ed0bee082c345c021049d193e4c689550afe23b44d586b704fe10848e489c1127e04941c287e289db13b44d9457f8bc6185c33644ed933e273415483f109da163c1a581b3087a25f432782d505ae263413b81f90d1615fc476862f137226ac1e9854708422122345c2890d16137445d468b935614b449f89b908423c4a327c32506b6263c3ba458fa206274a1f8c9cd0552163c1f889b28c7b0c8431d43f1933e0fc44b7447588ea0e6a296cd4d206219b21f8c1d307e1115e26e852c87e3072c21e895512b2064c2918aaf01361cfc3a187a1101a18f44e98605142e26e433d83d30a8e0fc4076837108ae) (ReplayFast.packedGroup 6 0x459c0a1841d015618dc07581e50de90dee2e281c911e50c6e4cf86fb13a508665cc86fb180d07ee2c186a10d2a14dc1ba81e505de37e209dc7c908f20aca088d25d0636086409d837a8027033c13b811123460f5c009411f8a5e0e0408f81fb0ec21d9c244844911691d9e1c0811f232646a23a9c3b11f491d16187830119b21d4c8c587c90e891d9627a910c82931b241594143819e0d5c8c28149028621d41ebc27907ad1d861878301235d1d5691d89288ea746bc8d8474f97ee04045184745923a06f200dc357033208a462b83391202006a390c03b1c750ad60678357033208a419c801b01620ad443c40fd84520ce407e43d7845e0f5a319c4c11355101632a84048b7f26746a144058b7e18cc39086fb080a274a391c72303b51c864cf86338b7e04742fc83950aa203043a287210aa2076c1a486330df6030444680fb0182426460c849b8a26126a3a2c7450e9e03023a2c55103b618cc1a680c1111a03ec84c8ba32472126e2cd874909561d1c3d7849b0d5a12342a88873226a0b5433d872d89ca1b52319c753018116fe47983950aa225b22a6c54107e6109c3a24511952618cc552411d8caa047220ec6690cd610362f081e486c31ff44568a92823b17e41ca872d023a1034288854d06c2107419e869d211a1bbc2fb8aed07ba29021b0c1cd009e1d544a685bf067a1a7484686ef06c2259a3aad0750b7f1bec4e2454d823a10345f4451194f22e1c2a089f107db0cf434e908d20ea1dfc3778abf141a2e6c2fb83ed16f1103608e86810015047608e85c5081a107637d8c22881b17144f84401884e2de208ec7550e5a17e408e840d0df642642df8c0710462be428884010839103608e909911ba2e642df8a1507e6323c3a3873b034a03ec2068ba322e61a044cf411d823a1534288c6fb213215046038c1907e6144c3a687cb0a2223e42ab454d823a2e8c2a684c9039a267a2a6d099023a2e641f9874d0f9648e42a0854d0aad1d5639683950ea7426444045178a2e14644ee474f8aa21c82396c71111e617f4396800a8e832e5c2138b7c8e6f0fcc5cb47218d0a076a2fccaff09db13b40ea85f889db13b437d8b0689db1c843a0908d09d91c86390877f0e811c861ca872114c21cdc3a0c53916091cde2a0833d0d3a1bc41cb85350bee1cdc4fb44ed89da2c1a39bcaab16362c3c58483ed813610b41f6472d89b61a7419e82eb04ee210c35e8753235e0abc43786d68e4307342fccaff0caa25f406085c50a722c1a252c43b0bf10e560e484a5072a2cda38cc3911f311c160c787bf24511bd607491a6894b071425246f39412109c50345fd91e614d42fe46e7897613045bb44a5872a12940e481bf14291a5e3198b98894b0e5425281c9232214d4060899e894b07244cf8697039223cc06085bf108a323c25244ad8cf612b2252c1c911e610ec252854d884e2e02256c2e30da512965da853f0a3212941b384ad11822e8a256c54d033212b437283d5204112965da853f0a32130c2ab87cd0fa21cec3cc871f24f606945d1809101f61a8c5c08391094a0dc403e83cc8d2f07245cc451f898612ec4e043958a3e0e5457f451f838a147a31dc6fd16dd147e1ca851f0d2e030431d46978a3e0e5437e86fb16de2814346c78f16e118ee0df89448a3f0e5428f80c11319147e191851906920e5437e86fb16de26345b892870dce1cec28f45f9816218749208882872b0e542fc81c5018225f224cc339093117e61ca85f88bfb464447945f98b8a14e637d8b24822305040884395872a14e22fac0c114250e560e283590bea0e5450945f5867a402c06084048a730d6429c86fb11e616fc0e285f18182274a2dfc3390b77187421d90ef091619b411685e10c8516166038633185512b62a686a309aa232c22388570da2052480e84ac8a730d6442281c506b214e40df88228a731bec20e8c068a3f1ddc3de441d8a7e146437d89d3083a0b740d1877b0ee6155c288c42717b513de25d928e89db1bf459144eb8d6e472a273c6fb16e1126635190f4881b1a8c8ca4405a0ea42342e2839712fa25bc4aa836113650e562e280c085f310ec058861d0fca220a153c34b15a50a5e1ba8266852b10ec90b41a183423aac2ee87bf214648a2149c2f323710a1e27082e7032109f6204902906fe20ea10dc273043509d617f8e2c84e709cc47d839284e70ee41e283c71b1908fe035902300f508f66d08d4f0766365210dd27d1b3d07b626584c5181107860238388822f36b47e4821b1dfd022652981ef14dd014e04481af00a503c6078905081b7487c40a8e2102b634a2059c399059102968b482290c3620e43c287810d2e13dc17785f50cca19a408b85cd01b609a2029c0530112029437085b51fc203340cd40a580a609dc052815101120d0434e82e307be46bc0fc8787072e1f4c2df81230c1e004414486d310f60b3a029d20100a50286002812080a702cc0508089014a054402985b48167028404480a502a202ca050c0a502a202240f088a920c61e1409281c701422cc45c48b9d16f6478c26583731cba1b3416d8e508143078404487850cf6418c45480a5014228045a68b5b168245e4080823c814302240f088a9038e02940a89063024a1e1416c91e3047e02244549063014a478c16c831f0c361e143c0851109e619ec0a881db06aa1b7c39e87630532)) (q (ReplayFast.packedGroup 6 0x28f422184bb0a7a28ac5108513085a0dcc2ab87cd0f5e118422f8291051e3ac473a8f4f031a3e0205ac3df012e02bc19592870182251c4c888a912ba34142fb8c530169128e2f582471255126628c89fa87bf0cac0a280ae865702bc19585350c321bb40d7843b012e08d43c681ff07be19ec46d86e70932110c3a88b270bf20e54595854d10c112665968abd16ee2e44213928287bf0f7c4fc432b812e236c29e86e711ae23ba0c8c7290acd02be057801303220a6e2738b36832314f404b8823015e0c6c261898b05360dea057c19107b6064404b8823015e1bec29e810d097612640e28881094a2fd4251832b0122086494080990a0614e224cc10d097602bc37d884509322fd405781c511020dec21d8097104614642468219084e15341c885c50a71126604b882309462aba0c8c0af0df62dc424c84e10b360be40e28bf511020dec1a580971046146429e84c1085a155c14f87cd025a1cec7ea82e701f6064407487f88b3702bc37d8b71108a1a141f88bf4893302bc37d8b71012e208c28c810d117e12ec22181050e7a1ec4230849905f22fd41b9837a8933043404b8823015e1bec5b88845093207144404499869618f2057c59b015e0f6e3c9907909321f22057c10d09760dec2cd80af0876025c41181c51102146424682190a9a0e4421383db0b8b11d478f459b815e2cdc17c884507e30dec15a829b884e0862022c045053502be04b8823038a220428c853d171e0fc4455810d0976128c557884506f610b42ab8219007e02ba251c73b0f9a025c41185190a7a12ec2cd43f18b8a025c41181c511022cdc389810d09c21a1428c853d0e8208a410c84230aae1f2c3d284a301c20dec1f8862f06a609aa251c219091a128c1bd4741960e026410c47138976110c3a8868317691a1604b88230a3214f44228aaf0e761f342cd85c589820dea2cdc557085a0dea15ac43b052a4a0a123c0ff0206282a07ec1e51d9502be3e587cd0e9a1cec1f9868513dd025e0e882b5012e1f4c33d8343015e14f40e684050bea284c03081bf0c4e130c47580fb01fa04cc433824717460b6434642478a26091a15ac0970f1e02bc29e848d0182166c0e6897d136644f415a80991371166e04b878f018207340df8958812f02bc0e681d10636130c1bd81bf110203f4099859b0e921c4c10c853d084e0e4404b829e86bf109c1bd40998a2a026205ac993009e2e0a057c0af03a202d40e6831a816b287c05781d1039a284a057c741015e074405a8b36824f17f459b40af8e8203040e88283015e23cc21d82f9108a0a540f785c51d6102be14180c1015e05440df81d1091a0d0c3c781af0fa6448c1af88eb11ee19ec34d86990c1a03ec0958327024e416c1a98289041a0b3c16982d504e247544394741818202d43a0868d8df61a3431d4741818202bc0df81d105b21d0406084c30a7a1e3c1af88eb01f6205a3a0c2d9063e0a9c44046f38b2227b21efc6f307bd128e23a84a28d1f2e7c47e8b328cc704ec3a045678682423430d86630f0a276433690710d1e178447342e985d2108c2b3428b86720a2a39bc1c512691c662138a2084a722ac129469d8c3a220c14a80b11349128e26084a28bb30d4c897432d865a176222bd28708ad09ce25c827283db13340f6429585f20a52231c51d08c503f61a5869c815302a407e444d8d6a1132276c5f915f902d60a880b4880b0a0c20240138506004a08ec28302390f6e14184ec809f0f6c02740c182a2030237ac7dd1d611bbe0f78b608a231444530423994ae08e236dc2d714bd1a9e3008bf48d3b0d3458346858bf246fc58045c59702109c5cc459183de28122b3c42d1675128e213871889371cdc58144778e762abc5f343df93c210ec14a9282822b04541c086a6867b15f436d429b83de3aca0cec92515b50426175833d0dc204241ef413b88562e6200ac6bd0029042613b91750212067455c40a588ee04ea009c405002602d40fa8a13014a0c6a05ac0130506101405a80c1067208a487785fc816b004c141840501820ce41148351232e02c4940829a8027004c0608283080a07d405a43d185de09dc171858306ba07941bbc3751bf10ad628f87c480271714141840503ea0c6c15a8283080a426400984cd03ea0dea086cba30df63062009c2b52132004c141840503ea0ddc342888d01f6220408c810d0df60d2c60c849b0945043614184050aa2004c0fa8685111a03ec84c8881023215040ca8ba313e248e4221810d0ace1ee4389888905c607ec3d787cf07a21cb4230855709d20dc42c844a3a132308a086c33b032e2e8c171811903f60d4c1578bab045e04cc08684a304161ab427c45678b8a2ed215ac2b511e60f5e0e883778506101400981f506ed0ad61418405067a1a7415a85c50dde1f4c2fb80c107ae26bc4b5895118a626da1ebc0c10dfa26444ae8947134e264a15ac33d0acd050e13c8408823f3f4431c40b79e06359c1118f2280270a0c202801303ea047c05b872901820c6a08fc0130506101415a8283080a07d42fa401385c6050c3bf8283080a072418d80c1019e1a8c1ab811f00250dee5c086fb17b5050e0e48143018202d605a831a82870a0c202837b028606fc21d80cf0aa20b8c1eb83570e8a09ac31a872d09d20a24014866c855f09dc0da8001055d0f5e350869505de10720a1c43b019e) (ReplayFast.packedGroup 6 0x229c28c819116ae21648b9410d821201141a480930226002c08688a72016216c0a5813b108e1dd43bb874d0e76114449e413b92aa25640cf89c0821b0d2418d813b10450426022834900560474049811300161e3c346831b108e1dd43a681bf02122202022cb070126044c0058551008a0434805885b03b6052e17f86bd0296426c13a86cd09650436022882302260c6c015811d0536114439e84ab0126002c17c884501fe0ad416d855502da01f41bd40458226024c005878f0056047417c884505360ad42aa810d09aa0112086c02b023a024c089800b05f21e3c422829b03de0c6c16d81bf110204340818bb5064e1a0c14c875f0e9a0422089c681012504261f98218812700ac08e808701261e3c80582f9250e216c18e867b0212271c069811308ce2d94520813b8a32212a089cb2f141a2afc22882db03de430a084c02b023a024c21d8087052a4a1c17c878f02121cdc5b28a4102263032084c02b165e2afc5c981ef08023ac2049c02b010e047406089c7012e1cdc5b28be9012649b40e68a4110fe2bb43c38567181a107c47e8bd0812f00ac5d54093805603040e289c6810f0d9c611404f932e013c5c3402b810e00ac04983510666025c05ad2010591025e0848087012607240ea83510056025c29e80b523fa3ffc18384c3131610cc31640b5866602d490083290a32147c37b853d1ffe1fbc48488bf13164a2413682030e7e195c17a828d030a1d6411d8af88213021c0498351066600ac5b780970056024c0e481d5021247f47ff8307053e1fba084c0b5240224241018683185502d690083068127021c01588f301261bf405a8127166e04242fa40b5812e024c37e8a15005614f405a81f7142502d601588f3016a1e1c049812f012e1bf401588f7142a2e3c1a38b98816b025c04986fd050604ec0f14093805623cc04b8a490552004c2fa8a13066206bc22880ff11ee1cfc39e87590ec6024c68285f7016a0b6452f4093812e00ac52482a900260cc450984510e7a1d8c39f875911e617d40d788f701fe130c29a80b505b2305c413867b01261bb2154c02b11e6021c1548109066318ec59942a9805623cc154812f00560aa447987871a0a17dc47b809714922fcc195cc5318090aa604b802b14920ca414181c511d62ecc1a58c17237e1cec3bb89a906b502663478b7c810f021c9008098817f04944aa8a3d0de6040c05f40998132101401582a905932dbc37b8b70855300ac04b83070a3202647ff8977010e20bc0e487ee853f130c0998519050902660ea8087812e14f4043840501321bf450a899f166e07de261813b1315026604384050056025c04c8a490a322c8c50988650c75026604384050056025c29e899b1666284426186631315021e043802b03ee1bf45918099012e00ac37e8a490f0e341447b85f707ba04bc5f94099805607dc37e8c05012e2924591853d182e12ec0e288eb07e602643a38bf30e7617f48df863a840712ec41341f7816a00ac0438b07038a23ac0f9cb9905be0c2c5c781af11ed078e50a85190a7a2e8c27b88c8838f0bfc93a40b580562eca043c02b11e500b619a85ba805700b40ea83d7005a48040168185005a075404b853d005610ec06089b312aa25bc4d584c1093100ae05a8087005a00ac0e481e316ae071c5ab848d08ea46845a341e38a321b7c26181e302660a120f1c73b0f9a0d8454341c7884e2d1a05ac097010e0f7c0604087805a075404b895512de26e44c6808703de0a54057c9b91d62109c4d54087936617c42cc896e8057025c01682e5015e02d428c8087069e47fc17f84c3005604cc14285f9069a0a7c5a381a1884e2d5a05ac6f303420b6c502402b81820a5428b89df14e21b7c16d80ff050a1cf409684ab059a0b241cc816d09d2019c03e866d00562a1436086c3253902be01681d5069e0b9404b8955010e25644c680af23fe0bfc29e82950c6625544ac898d015e274c4b7897d03de068475980b5025a0b340a2c4e9103d02d61a686dd032606dc0f99084815f26cc0c985f112de0aa44be4087839200b605781f7015e025c01692871152341406085f7010e26cc4aa89b112dd021e05781450059018e2f0866a805b02d405780970a7a00b428f8063010e107c21d80c1096d06464e08b6110ca2c6a043c51f00c6146429e80870a6a186411a86ed0cf60cc40c8882716ae17e41ca854d14e106464e08b6117f2109c4c54063824a281451e895505b2040c0608535035e18644f686ed0b220a540f1402d83220cac21d841f012e02bc05a802d0a3214f4028855713b20d043c2861b038e1f3433d86910e760cc49268091049e094411680190bc219942e882030106018a195c097015e02d4016832b0a6a18643c686ed0d22064433d8331079a109c5ab882717f10f3628c853d0aae1f3439d924d0122102c1ea80190bc219b2198cbcf104e2d1a195c0af012e02d40168087810e064626084bb179d021e0c8853d00a2021c2168930810f238c5e040518a32155c3e6873b1faa224c0288b5109322ada028c8fd08ee2ba2016c53d140a28f442985130976110c195841f0876155c5198a2114561f2c3e687d107a60dcc1c887a50f6e1e743d7879907d20fac20c841b0662125c230845f079a164c2f4802d0b7a021c02880ef0cfe1aba195ca0503220cac1efca33052a1bcc38c8eb08657))) (q (q (ReplayFast.packedGroup 6 0x19b20a1c1e5028511de2d185a90cd9117e7ee845e88cf15942ca44618162102424f929488bf19f4200445188020f5c1b98202889b1adc20e401f8a36007a219c545026615aa005c00b23c504c6005813080a7002c02940f9801603e2218c00b0c9d032600580c8885b002c90d442b80161e2a213c00b1aad108e00589568837002c4b44405801625e2200c00b17d90fe60058a4287e3002c5ee43ed80161bfa1f5c00b0e050f7e00589ba87bb002c5ce43d7801630421e6c00b18250e660058a98872f002c5d243958016306a1c9c00b18390dee0058a8286eb002c5444367801629ba1b2c00b14f50d86005899886bf002c5d7434380162e2219bc00b16f50cce005889e8663002c55a432d80162d32195c00b130d0c6e0058b5a860f002c59842f380162da2174c00b16d50b7e00589cc8593002c4a742b58016272a154c00b15e10a7e0058a528537002c56042998016283a146c00b14890a160058a0084e7002c5ff426d80162e52126c00b1619090e0058b12846b002c4da421b80162a4210cc00b16a908160058a9e8407002c5ea41f780162ec20f9c00b184d07a60058bee83c7002c61441c180162c820d1c00b17ad068625f8788833f396c73483a91cc101062fb8617004a01020c8c52910810606177837504d5052e00581cb175d04ee37186e5003104be192812b85ba474a093c3231fd645e208ec52b0b11045617e87d48227002c5d8810b8016075c02988c30016042c0eb8b6b17de0be414a8af305ce0902085c1d7001607141738b6b183a2a8460082d717ae042c1c88b2108ea3c0a086cb0917820b7c5e3410b8a8a0fcc1e983910842030c808410980162a82060c00b15e502fe4678c70816b086c13980b507260ef47c540b58792493a044c00b011102be15b8430814f1adc44740998df22a92049c00b1801023e0f280190bc6199a02bc0b10ce1013e4f282ce808308a41a9856d05de08a41a9856d1fe6083402084830499011608180ff147900ae11483351ff24a04308401381ba015a005c00b008a00ac02780130169014620a8f2c805700ac90080448057002c015804503a20c1c28c804f1ffe1af41a782e523fe0bfc166812d050a1334316400b808a07540098051168e068402281d5002601444c6800b099a2d1a005c02b008a0754005843b00260a5475882f900a22adc4c681d1140a3cb426a81250dde04047224051808a0754009802b00160a5417c843b00a2146435e834f05ca47fc17f82cd025a023c16d81810509023e4b781ef015d014602281d5002600ac005829505f210ec0e889550de60b6c758855505ca3b0c26a80be80570114015805106ca0cdc8fe804f00262d944e380c103a214d452080d30de2114433d873d0ec606bc5768087864e07bc16d829880a300ac02281d5138e030400982f915da2d94172829512bd013e0ea8045808a013c02880870dfa023c31d90750bfa0e5c009862114922fcc2fb832b11ed023e04386fd008a023c04c8c04811f021c022809314260b64027808f035e23dc18f86fd00a22924228873b0eee068c59187eb23a623aa04cc53f010e01140498a1305b2013c04781af11ee0c7c37e8051037e0d0c3e9862711d60184095867b01f60d2c49c86b910ce04b40d38b2306a608340e082d28127013c04780870dfa014402281cd038a29244758c050126305c1fc810b01f62c8c42c8fd4812715040868bd8811f01142fa805109b6013c04785310d36341422390c8811f021c37e804517e617d4602853f039a29244a08c1711fa2f62043c045009e023c59b9075142a014409385f50c42021a047c0450126284c04c8a150a32114439d87cd176607a45cc842b011e155a04cc1e9008a013c04985f5035e23dc5098343224601842fb8ba30a2613245d98b990856155c05387cc812701140278093039a285428c805103d20714475811302162e8c04c91bf0e762e643e6842b0211042e3c6869b1a0a01841fc811505fe0bf4180810b0e2a113445a4099808a073450a81e90506198c04c41138226126c3a3873b237e04bc5d1411383e62c1a049c045009e024c3c38ba3039a28545c78515128207a48df873b0f9a042692b8556812701140e68a15010f2e3c47b8aaf0e7e1e8404d8bb30a2a180c3448b9880a301140158710809f23cc022c045009e021c11a872901260424453800b039a23645028b6105d22d1c5ab84c70a7e0142084c093008a021c11a80c10e5200ac4e38b6517d22bb40e68397148217dc5564093808a021c3948235009e0424453800b039a136c14180930226025c4df8adf15d22b5421188fc82272f9c5f08bc10a7e043621388fc812728f451586f31442246c1b9809282130114043823501821ca4027802b138e2fa457681cd1482025e43f81ef05ea0cb2043c02b010e025c005801305f221141f8829a812f00ac4358086809f01140158097021208d40278235021a236459b410d84862cbc1f68b868213025c14d810d0025025e022802b021208d4027886b012d0426086802b021227c2086c02b10d627c2027c00b009d0426005821905060be4422835f0569024e75982051e290116015811d0126044c00582f9008a1bec08485f915562c944be88a70f1e216c16c8b1b13ee19ec7fb82f30c790426015811d0126044c00582f9008a2acc084810d072a2634538829b140a) (ReplayFast.packedGroup 6 0xd8c258431b834600cc222853084ab187424b412f8e9a1dd4097403380660b0c5104033863626ac5e881a306ce2f6c0f88b4701fe0ca41ef8bcf097e45cc413873f0e7a19ec3ac87630066442c12a8b8115aa17dc36d43df834607c45a3832923fa2e0416c82a70bdd0d9e0d1836703b22e021b3cbd106360d9c4d543998d4a1ce21b3c1a30df22f6421e85ef0a4a068c1a58545026610cc9449085179e2d1c07d852709ba08242f3431b83ae068a161c1d30345082627a90b283cf152442f41058a561b840b380b50222156c1cd85790aee04120b3c3851a9a0d9a082d019001e00442294089820a184c303828900a614ac0b381d7041202242f086c90d9e079c378827f05fa0b2c166807105010226029843d011219aa0cfc4e7033d013e13a804e84130414029843d0a5602242b184fd105a018c0f341678396014a082c05301121994334852b04aa1eec36586c90d820bfc17e830122d6031a044c08900a5025e16e82db060d002e00582c9065604141ef400b80160c6c14240898112059c29582090c2610c4161861903ae03e40e981d90ac6152c298910303e2115c8608385024a0c7404b83130ba9025e2ab8e211442025c250431d826a0e82161c1f1086202240eb81d308ae059c29890c1033617540928209220644ac7248e2f044234a2104c167086219b20b3c65b04aa0e6436580890a561eec17e82ff0d82031a044c0890cb61b2412a408989ba138c25c84310a62440c0f8852b086a216c3e9825500661bc407c81250c26181c18e912b2182022451085d50396059c250812d0a460a240d286d30e7a0b548c6416789c603e426e84b9220607c40e584a10a46069439e84ab012e38ac70f822102cd025e04b813315aa2de42ff8b3e812f29945398097149d022626e843510b609546a684e3086214c410081cb0412138c26e843510b609546a68431039607c4881912b0586181c30987d3024a03e42988acf09ce034c04481330512155424a85510522299c2108a6889cf139c73283a51cbd139e1d784e68113022474e8e8f07523a52273c3bb1cb113061f383e51cb512865b98bb916722a042608bba887f074c510443588621a4434c86cd220607c446985730e0910c621e805286270c4c250843487f3095402943998d32206a1bdc5e10d7618dc10685da86cf1a6412a4351871219041c343238c8e0c7e32c86571e7d0c4e1c78435074e0ecc78b42d1a37e1c5c06842c18a4a1cec10d8fdd054617dc07d809119f21022037c06f1dad0aee218834285533adc3748eba853f0c94197829a85270a4c183832305090a4e18f8329053108f611480e101ce217408a8264847715fc17788ec8437200c3ab832f0dd6406c11d41f5887e42ea0cdc23d0a26139c28a8d968197405480b408989ee0eec1d78e8c80570764015404182761c9a015c1f505d20c4c35e86bb23fe0c0426f8ffd05ca06140ea81d10392010401581f5051a032c14f80890846086c1cc80ff0b223b041c8837a8197149435e80c105be0e4c0f78292808307d417481d505b60b7a017c36705b6108a015c05303a20fe40fa82f30626075415a80ff05b6066c017802b05520b942c8402b86260d4419a822905a23fcc06c80cb0b9e3fe4481802b008242d2017c00104160aec017859105520cd411482c08b2308cc909419b83ea014c17981d5056a0b6c18985910576066c4af82a883370c4c15d820b066a08a40cd8caf05811646029859105520cd4114886c8b2307d402982f303a20fe40ea82b501fe08cc17285908adb14ac029431385ca0c4a149c29325110c4e0fa81d905d207640ea81f506260b7c2b6895f0181164615482db2426257a2c4c1d105190a0609f8281029d15b686790af0da515ae179860116dd159e7858eb7043e3cfa26fc35321f90c9e12f90be84730d4c38041a9864e08e40d444a38ace137a123c4a3048e27e22b3c36b008e3f62266cb6f01fe13322abc5571cb239941df8e628aaf155c73683a71cbd155e1d983a91cb915562aa85571f860e947ca4557875e0ea47c445559f463dfc1dd8fb28aa33ec47d083bb1ef915362a68e971eb605646cb454d8a9a3a140ad8d788a9b05740b28d3e8a8307dc1a481c08a7f17842f1813a8637040418d453d8dba078a29cc61f0e3914d616b832a8a63152426b8830824f24d419182dd054e049c1a08523109607c40308a6a8a3f0b7409345199d0e35ec0ad8f648a2f135451845158a260ebc6d54513847a139c1e283ad1b31139e1e483c70ea508f611e8d4f07960ed47cd44d5925e0c8c1ad87750eee1d3439d9179152a2c641f98bf6849313545d94209826a4192100c4e70402092410444f79d3a3a641d28e9087c73d547b483e31bcd13be24e922689cf080427383bd074a3662273cd8d07623de226ac697160d0c5618a8868899b2dbc0818a388043008448f44c98392014c32288c287ff0ffc4b28d6a87ff0ffc1e083b51e210cde33a83371e420f2c7914337876a0edc79b42038396014c10186f903920cda263cd4d1161007e22183d3003d130625f84c0898710f456144c185b2040c39242398e7e1cf43ac8763047112ee25d85bf02ca058c69344bb9a763a240b08e22823f403408f419d833a12ec30186a68977270c5f944b793c6180451444b3929629443008a8c893713bc545449993d2273c5134497886e)) (q (ReplayFast.packedGroup 6 0xca1d6c42900650eae1de803287530eec01943a7878e00ca1d2c4bd00650e661da803287230ecc019438d876200ca1c1c3af00650dee1d6803286e70eac0194367875200ca1b1c3a700650d761d2803286b30f2c0194357879200ca1a3c3c50065051e13b814682f305e418e405789860a6a016c057005905a60b485ea868339dc263433786b2042a19ac0e900250ca62d1904883e307c40294193832614ea18dc08d0be50c5673584c11b7d0c4e2d181e08143004405042f5828246f216dc13520bd0b0e01983ff20620cda15fc3b900650af6195824108350aee0a680cd041608e2152c42100650a660d08518852741ac22389108503132c0194279805e07ca123c4b30935086614c835f068609b41cb83dd0dba33241cc82a284030cfc128411d8432080425d411182aa34e2045c11d01d2022a082c71504d1022e029811d0ac20d04030808b00a6047421c81d303ae03e40f881251215022e2b683410de2014c08e855b0ada014c08e83410872041437083150222143c3dd860f01160f6412580070549044608e80e72501041608e8053048e10e40eb80f90a1200cc0e9878703e2059c3658e73020a044425380da848f014c2b0811c844b19447864219897622840ab815b1a5506860d081651241049e482812702ae05846a0419f8a2204cc1b64017802e004406a41279cce389c0ad8d30823b15b4029834113b21e1c88581af0f76072c08e926908060e3410c9170823b014c1a0856d023a279488586cb024e02d605a8032824f014c298910303a61e1c0f8910b03ae04941a0856d023a2794365819f213e03742da863f024e39147248e3d1be21f7c726412780a607c40eb83410ada04744f281d901ba16d43dd91c70396442c36581af01f214c43c381d3220613340b4824501a6246410a84bf024e1094516419f862600ca08ec05303e21e1c0e981d7024a06bc07c856d06821eec298910b13b20474881819f0d821b242e6890b238e038c85f824a833f074c0cf926908060e348b881cb0433001c002911101d5067e0cf909f11a248a20cfc151024a067c0194209885e00ca0cfc19f048a13342178ace840305540ae81591a6506f61f28ea28353011450241a19b3e05746a040018002407c24f83f52041005600a8680805f1914029802f118506661db803282db13140194131872200ca017c6450992075416f802b23fe19541728335018218fc0988f0d05b600bc276870f043105a60a88246819f03fc0808ab080e30d4c0eb801b05c609dc0fd80cf116e1adc14080710595033e2c181e507a2178c24b40979af23a140a98e5280fb1f24911401b819e1db40e281cb099207cc00d843b01f211d401980e701d206fc0e48053051a01f404b81e302960e5c13682bb1a39052e06082dd03d2181417a4097839613240f9801b0066071421d80f900a6072403e81bf051a11d407380e9019e0d5c0cc90030a0608f432f865d012e093c80f81110b7212e427282b90d9a06f427e84f3091203ec0b687330e76117c7ee8bb4828f0b8c911414180120044042401b819e0d5c0a081bd0296072c26481f302d2006c0a341818d421a540c0416f85c614dc159414789fa051c075863505c614dc8ae8277113222dc1ae85e311d219b40b790a5056505a61ab80cf039613240f981c9038a06fc0a081bd051a0a4c0a580eb00f213f416f839305d2025c0d083cd040208ec3df890f0181052e0df81cb00a60a340f18357019e072c26481c9038a05040de814b012207cc0b482df09fa0a8c39e839305d21ec407f8463079a0ba42928201047603040f781a884031a4c053419b80fa00ca0b4c0970a6a0d820a5c0e306ae033c0a081bd09fa072c26481f30036051c31a82e322ba370c84f82890bc611dc0ef414784d619ac18783010bc2178c0c0869519a21b143aa4143833600ca0a0c14b2102072c26481f306f6033c10485750e4200cc15f8141028e06fc0e2835704f2177c41b8635044a08a42be828d057a472427c80190bc60e0c2d986d10402050c2fb90a501f2067c06080ff02d20cb215ec289057a178c0c74279857e0ae416391c910aa15c40c04209839613240f980cf06ae08ac11786350c6e099415c82c710a907b623b838a829705040a381cb210200cc0df81c5019e052c075907b04f2082473b82c28297072c01981bf038a072403c809f0412002c1498053051a0c6c179814b056a0f5c16c81ed0f110c6e09682df012e07b445742c3801618aa104c357019e13240f9827704120c0428382650c6a0b8c29b82b30e420b1c0a381990ffe1b4a104c3570332420c17185372229080e1f18de307c237920efc2010065068e0888032821b0dcc0194087900e040c3b18086806700cc5c081d9034503b622390ac806700cc0768b0904062a1c3228bc703be043437c870f04ba2f6c56a82250c4900ce0d182090066104c5ec420981da068c5848bcf0692075c0e989ab0a3e2882076c209058603b45ec8bc103462f1c1a3843e81db03b40448bda8587068c0768bdb006610e429840ed8df22f6407681a311be00ca076cbc104120b0c5108aaf0e7e1e84302809b1aba1d0c18d86f917b214940d180330a92065421e883d179e2f1c2a383d3227603b218dc5ef03450bd63c882f502d1082656a81a30066152418d8bdb0df2135c5ec843d047608242bc86b523f2) (ReplayFast.packedGroup 6 0x39dc6a685b1206209140a88125055205840a9815f058214b426682091f7a054400581d902d215743768eb11f820a443748a0309222d7a160cded1f920f947db42b582a2002c2b083850ade0e1c002845b202e0b0a154c3cf1b6505860b083b306b20e9c72d90311cd1097605a90d1076d025604a8f151e5a0eac6b5425b8d7a13e212ac2e30d46469211ac3dd021a0d0a119c027248504fe36286cb0bc604fc1774217832a0bea0dccf671e9e0d9c7ac41b38a462abc86983c2805b06cc15a802d046a06e432a81d10392108c164852508360cbc1f987470e760694005832b083603e40f79205000506e60158404836703e49428278805b09e401680f8835f009432b8cb880e301c44ac81cb05bd01c607c807112de0b7c2948439016206bc4e8861d0916095420585c707aa1a7432141af8542267c038896f01f206bc176407181f20b7c0dc89d10542085c4cf834b00e225f419082f312aa10dc11389d30dba08cc0ca81b3137213c412e81a701861d1c3a5862f05aa0b5c385875b131a09c412d82c1040e0bf422682ca837301c4154897c80e30a844cf821713a60c841a582df01f21be44e881b906b60b5c038898c837303e416f82a1133e085c4e9834b05e6255437c89d10872237c4dc85470a4a08cc3ba87770e9a1cec0dc88f50176024403880eb131a485c0f7833485e7074c16f42a9861626e2150c1d905bd0a3e6b583731e290a161cc83631ac9095e17e9094842f03e40f881af0f1a07fc4c680f9035e25bc0d6c1ef000506361e481e882b7211c1ad832505e504a630281e8820f152426b927e81df050c0ef84dd071503962e9866a80eb1fc417e900280ab38641d78e0c806b36741ae8da68027015493080550026000c03a80e50b96405c002907d1aca167401a906d1aaa37ec69c8d6f03ba1b146ba80ef0d9635ca077c4590b8619bc2db87f30f061fb438690ab06f903962e59017000a41f483683b304263ba203ac05500ea37ec36284470c4611a43658485090209e421d831280eb004c02a80950b4601d41d380ef01ca010c1c5884d0d96341489b81e281df498402a407580ea0152072c09501ca21342a482572061039613c80eb1dc619a203ac39f0251004e02a85cb00ea02548478012812b02541d382bf1ac902566b483b31e2501d62e5872e80ab015403a80948193022c2b2407587320d8c6b28075004d025602a8399004e0d8c6b285a3000607746b785970d8a1b2c6ba8d73091e170433780e51ae217a43434055804e359c36283b31e22015403ac3fd0d3e198439784670f0e019202acf2b07663c442d1800303ba3c942cb86cb1e5219bc37480e51e4e16f42f486490e1a20441f64027804e35a41cc8f1e804f0dec1d38d6680270adc075400380063acc0138d4b00aa39c40ad80751d7a032475780131d5641b42c3407580263aac0138d4b00063acc10b8ea107324a7c7574013804e352c0018eb306b23ad4362800300aa39c44028ebd004e352c75983591d6a0ecc75685a300263abc2e583a71d62039439786cb10323ae475b8ebb011216f42f485930dd219bc49d86868027009c0098d4a80ab015475a80271a96000c75983991bf63aba02ac0271a96000c1ac8eb2804f000c75980271d5e0dec02a402f8a924082013c05500063acc1a3840f1d69004e00183991d65000e0018eb5002601d475680271d620e0c1ab8eaf1a96138426d84b4804f004c0018eb5004e3abc0cc802e804f326403a8ead004e0fd41fd81ad093a427c00190ff0316004a03ac01300063ad41d8802e804f004c013802f8316352a013c01300063ad40cc83b11d5e3ab401384db10c5009e27080138026000c87f80031d6a004c6a5819920da3aba009c0031d6a03a475883a907063ab48638eae800700bc75780031a9601d40138eb106ba3ab419484d3002501d60018d4b01d21b3c0018d4b005e3abc758835d1d5a41a475d90451c5e01d475582b3051e062c19540758006352c0178eaf0d9e3aac0138eb106ba3ab482287311c5e0554738405581d23ac2013c00301d2352a001c02f1d5e0dcc75690451c5e000c0af86cf1d55000e364800300ea0a84758802f1d5e0dcc75680f907fa014c15482b480070a84758802f1d5e0dcc7568e0100060ff41278eb7208a063403a86c91d5638bc75d82b3051e0cc4029843b0ad5000e0178eaf05423ac41b98ead208a38bc0bb8e7101de06347558075004e38046e3805520621c6c22a847308d63fbc75d81cd051e0ccc142832d020e0254001407580ea0a86017838d1d5d06ae0d591b2805f00bc2078d4b05423ac41d58ead0b46135c26e902707c300141c542a18ac200ba03ac5611d6100be84985cb0d9e1b0c3648eab1d7a3aec13c866f005e3ae4167807522dd00be01785bd0d621fd4167881300ea2b5c1f592730eba0b742c7424b8d921d52114ce791d0609646fa40a998460a845d5400d84ee0ce49408229015226941a9800d04950f7e472901687a311dc40543cf9b420f9468f43cb9a36087c68f43c9851a2abc06043c7857e35f21e2c51f05bd0f0e04d860507dd0f0608a9002877f02f422085cf003901762f4805c877b00f41a840598a4e01621ddc38306ce3e1a1dcc6f524420dec26743b7923208541a382bf1e2d0ed67778eeb06c63ba2019c3cf00650ece1e0803287630f0c01943af877e)))) (q (q (q (ReplayFast.packedGroup 6 0x6e02981e2802b005421e843b011210ec00a801b10d611d4019865f20623c6c788843d01c2380c20b8092806710f421d8013002a006c43582e708ea030403b869f00ae00ca03bcf011e2e03a4111842080af116c80f8e770ace000c10e8237079500ce34f901f1cee374a00dc43d00260304322843d0876014c009801b0a7a00ac00a803300ae0c8407c841f00ee100413983d708a2081428d80ad0cca17dc88387a30efa04aa056c43d00a6107c21d801b005600540198645002614f402b807707ae03e41398401040a124c1ca86bd0576114431a90b7015a0b8c0cd80a521a2073a056c645087a10ec0298013003614f401580150066015c36986d90a6e1c6c16c80e9084501de09481e901120f3407c80930a4214f488387a30f421d0c404917901a20a3417481090232124c1c94057883e015c136834306be08d41ee83650a4218141e983e9032a1e6c3d0854310120e5c0688a170d7a12b41834033887603e400a802b002610f40298645083e17740cd807700ae09b41a1835f046a0f74290860507a60fa4140879f0f2e00ca03bc43d0026066c16e8077215e029203bc35305c6358c2f0865f0026037c833826b0302336200ac0e9002a01dc05686370c6a1384173833c815b005403b80e106a608ac134826b0416083411881eb050e0b9c270857d058e1b5a03bc0e106a6197c134826b041a13ac4384015802a00ac00d843d03b50056070801506a6137c065826b0cbe03a421e80130876039c0e688d501f201dc80f80a585d206b406040778336108200ac0e7087608bc11883d9062e0c042998197003610f40d88a1901ae043c08d825f01d20054137854f08da11c42144015857621dc25480768027039c052824f030a004c21e801501fe030c43d80050159030e21e8185014a005407f80e70186004a07fc01b0e0e076a061c6650ba6190c025822d0402076a056c96105c6052a052c0e10cba02941a99002814b10ec21e80e101d2005407c819b0096042404981c101863482009c0e90025028e1168289217d004e11e843d0382028c056843b002a03e40cd80e11aaa348419f836f04b235c4009865d0cbe407c128811508420c3c2e887e8814710ec00a823d087a014c02580a302d60ba2051c185051a03e42a080ff03ed01d601f886b0215005621e843b01ce03a405280750146005400fc2eb1156094c044926e802b107c19c906d05c209dc04983e50296005400f81a2829709dc94086610b9a14fc08a8d01116e15ea00fc2e10306445433d84b909c21b2433285f7079a07a4044801f0725028e073800d00eb029407480e101ce10f40ea843b0146052c11e906d00e9052e21e81d501571a040894075878201d4330901f0345029607380e90cba197c052833912a626941289071045a15cc1759228814b10ec073865d049e407c21e81d5014610a483690b70ba208f400289170c85028e26d811281130f3408681e8809707240e2804b01f207dc14e8279011206fc146814b03c5012e00d829d03ee09e404481bf13d60a342a081c500960b5417182e906b60a543bb80030e7607f40f790130dbd012e13c83c5053a13ac470835500964984051404b8876107433684e90c2a012c27c870481470a741e28279087614bc27583550bc61784206801904fa3f4405180ab196a15d40018413014a37cc8ae90e504650a760e28279078a0a7400d81bf085e03e40fb828d0a82022417480ff81fe117c39d8777108d10be14e82f885b301c416c82e8878b07140e4801b037e0a340fb8541078a0f32214c65f084b03a40d1441b9e2a1f0479043e5a03e488a195c28905a507f619581ef0835004e6aa800321fe08446b186cf002635aa0e7c7c9215e07fc0fe81cf08410f261e483e4884735dc7a681991ea510866b28d6706ce35b2209c0c103de0ba20f9c667064607ca202c40508263eb41ae8fbc88270ea41b38f9c880b3e447bd83831f090ffe7a78f65076635ea1f5c3eb1e250ff66d18da71b4a1ba42c243fb9e323c941b18f3887df3c9c78d83631e750fb67808f0306c63c1a1b9c3731f0236241cc8f7486e70fb41d983731f310fb66ca83631b3d0f961f28f84851f0a3c79043eb9ad20dcc78f43e59f3a0dcc6d143e3a0da356a1e7c3c90c963c6c1d58d7087930f241ae838d1b1d0f267bd83ab1b350f0e1ae8f22875b2e6c5da8683165d01be335806f03bd0e7e0f084710ade0ad4007901686fb0df428b8b9686fb13544f689db034e27d21a5cd35070634ba199ce9d07563a420a4c6cf0291026604c8aa684df43a4860908104dd00d601a8fa11b4e0dcc7c3433187520ec46d3432f9f7a0eac6d9432d87520ec46d1430b86160cb41c881991b590cb66cd83591f4d0c2e6d98fc907323eb2101c2031ed10bee1798dad1b1e0ebc6d942f385e63e341ac8f9085e70ec41d98fc885db2fcc601860515b90b5e16b8d9b1b5a0d8c6c742d785ae3e341cc8f7a85af0ecc1b98fa685930eac1d38f8c840736041d58f54806b00d47be838d1b2100d61d58034837b0f8c0de82028583360c7b5838d1ec10ad62b8837f07b10aa61d6820917050a4624c89ed0c0612da0b4ca3b01fe05865af81011405033e06789ec8017054409282451a9a116c1c2856f056a002c0b0852d09990586104920902c2054c0cc86531f723e748168e9e80170ad41c285ad08b6) (ReplayFast.packedGroup 6 0x3552006c041002600fc00d80eb012200ec0268075005a09dc1458053094a012c0e6842b001a086200dc03b009a01d400d827705160bac25281f9070a00fc009806f00da007a026c01b0d0100fe016801b007e02ac020403f809a00ec1718369003609dc0fc8339002600fc040817300be13443ed857911d9017e01d82e304ee07e40518339059e1aec35b848300bd00fe01d802d010a019c03480a321de00fc044404d80760b8c1b4801b0d0202141d08067214100ee00d801300c60b8c03b803b00fa2b5c041804d011e02dc1c1838d1ad9020e35e868105c609dc00985e110f601b42688d0104aa03ac0e3889b013901f617182772142063c12d82fd0e56092c03e809f012900ee34082e301064284043922900760e8203bc06300360b8c00980770106021c0a59228810f1f24171827720ce025412586c305fa13e2041c7c915ae020c0ef87ab000a21ea041c20f1ff501de00d8013000601dc10f821d010e020c6b6808f81ca1342041c01b010e2b5c0018077043a018c009808310f601b46b48d67004e03ac1ae81490d861b2444b81ab08f23592043c00300ee084410e806305c6063c6aa80838036000c03182e304ee012c2f087fb09a2020c36486c1018e021c17e8146810f018c171810a81070acc0b886aa80ef018c00d82e300263c1403b88251ac62b5c1c68f0280ef01dc03182e300263c14020808303da3c0415f83a91e0e043c7844041805a010203bc063005a012c445872280eb00b40894063805a006c0558063005a004c14d830705e206b2031c03f005b19540c28013005a19ac2f181ff014900b60ea8063005a006c025834f030a47fc172865503a201d403b80c505b61c14361831d121501de1a791ff05ca01d435d81d10caa06140ea80130fb6134488982c7001e001405080eb023a051405c407585fe071c35482ca80c7006c1a791ff05ca1af417f81c7059605343ed401b80c6006c0ea802c8037018c16f80870026006c03a866d05ce0d4c009808f0d92029c45b81390ec901d6043801305ce073434e80770c6a0d4c02980750a7e178c04782890daa09fc34a88b7241a0c9c1a281392421021e04384750726024c09880ad054a07a2056c0131e3d0226009839704da04540988f1e810f01dc00980630c6a18dc03a85e310d6006407c836104fe459c17c9217027e0af203bc013003619a203ac013003619b2031c02b02a2010601f81f68037006c01581f68037006c0568063041a00ac0258041021201d40e680ff031901061a984e903ca09fc45b890702ee0cdc0fd86d48037018c106802b00360d4c2fb8025002602cc060808704ee04a404481e5008219ac12f81b5007e0cec1a1826d051a0a9403b40418bc6010419d8118810f00ac05680b30182018c106801b0bee004c174912b048207bc0438eb109d6079408a40b38056012c2a940ad803617dc00982e305d2033411d8a1b09d60a3416883cc810f0d8414d830707ba0344341808680c702b417180630c6e02fc32d85ed01660aec8b080cb0d9a1afc24180cda2560292065c2e3002642740a191c7134200f41db40bf815a018c2f6865b016618dc17383530026012c23a80bf09ca13ac00c847703be05e406e8238817f1b440a185a702f2006413f832a8167004c363828908ee16ac1db4063815a004c03186c50cd5018e031835304ce0c3c05682e700260b4c059866b06a61b2c35f80be816709a40668267061e012c0a780f701661b2c33c80be8167004c33540638026018a056c0ad0d7618dc2ec40ad86a602cc05680bf8bc6196c14b40ad86a602cc00980ad0cd502ce35b91e6815b0bbc2d5818e807f09e400982df012602cc0e0804b0212233c00d8325015a0b7401f82a723a60e4c3ba86bd0e9a02fc0db80bb025a1d740528721019500fe16f82dd04f2004c04980b30382012c0848a1b007e003405d811b017d02ce0258109003604bc1f9400d8096042400d828d0a4a024c192804b02b60a8c0d2809101f603ac0ed8189010602040c5817310d6406419b8277001a02cc17e8309117a0ac4128867b0bee1bac400874d07e60702006c86b066e006c14682a30122024c006888b07260f341d281311e41056e02581db01261ce43a683f3038203fe04980ad0e720b9c467874d036e04b43db886b066e0e4c6e180ff074a04c435690dc82973fec762856f0ae2190c0f94027804e35ac1c68f20825735a47968359004e4984797408f8bc6178420682ef06ee023a094c2e30d6e1a548b384eb0e59046e05680530e9a1dd40ad41198096076a08ac26d054a0d0a087c1870291042e1f68211076903fe1ed83cc81af038c13e40cba1f2258433640c386b23c8a056c04b08590226372831706320c141718537055d00ce22184bf105100561d3837b057e361a009c43d002a0a34019843b0026107c060807783d206cc1e98092802b10f4019801300ee0a7c36e843b039a06fc04480150692030408481e90126089c0d386050a420fcc10b82d505b21d1c138833b0435005621e80150381022603b843d03ed01de21e85890caa10ec21e80ad018601dc04482270066012c17484270325030e0258374815b10ec0ea80f900ee02241138033087a0d3432a82e9032615a442c83f0811301dc019843d0876107c00a8243049a0f4c0d9858880ef10f400980c080af0f4c0d94033887a)) (q (ReplayFast.packedGroup 6 0x19480b839b001e03b422391390dc2143a008c053006200a2001c01100264354008809d0026020404e8003070a0124037803b023101be0088003002637da008c03b0021014e0188f3e8023014c836807300220274001838501ce3cfc6ee8f1700de01f47788f3707ce174406f80a3022a3d040fa807104b20a045854073813a000c1c2801300ca046c037d0bb007601f2029c003013a0e1408d4011813a000c1c280490026014c2fb80650022027400990b50116422a029c05301d200ec17d40538ca60122014c64d1e8d000e0248013101600a4018856f000600463268f470d3e3c6c1d883671ae242ec79340038092004c40580290062004404e80031f9e169c029405782824622029c03b0da1000e2b7858b1e8a3cfc2de869f0b56169c78b80031e86077433780530c621a1c246813107363c8a029cbe1021a2fe2018c6490ca63d02014c0e7013a004c2cf85a1123e0fe40ce806d0b3e00447a585a107f2004c073891f0b4a168c405858b009202740c681450052043478c402995d217ec0018f471e9207742de86310061004604e8011005200ec0294029802200a408d40118ade42ec3e390170746012c00880050146048c06d807080a7116c1614049813a004c037804900a6202c1c2405381260384047804900de039c04e801300ae16b42378389000e001439a802308f64554339830d062e014c31f40578026028c038804b00760274024901f00e601bc5f980e7083e0fe402b880b0195015e1278af7244205b45fd8a3f00ae307a024c03b00de004c02490d50849012603780130c7e004c03780a300e20274025805f218242e48368ee3071e01cc0c8862f00da039c20f825700923fb405e90d505f502f65f9829105da091c1e9854708321e9c39d91790cfa27fc07d80bc80e701bc04e801300e5046e01d842480e70194806406f81d200ec037807d01d200ec08d806f013a01cc0ad809d00de046c01d80e900e6030e0c783990185063e6b383911ad901ce80b800f000a0e241c382b500e5046e01d8013013a01942bb856f00de01b4073811b20da175c04780e90126068c18583850712407c0628007000a093c1ec8023031e02a41768131099e2bda0c7c6e108f61bb208dc0e900de028c038809d0aee15bc073808f00be01f41c281e10712001c00283d90046046c065836f08f5046e09a80da80df01b4009806f0b9617242e6803b011e03a4051805f0096038403882690236381c0b68269033635c4124836d14920b7414984d482372c5408d819b1a4a36bc20b8d9682370a040b68b19018a2c72037c01300da039c04e806f010217942d1891f005216841fc81910076023c07480a300be012c08d807105aa063c930829306f906460368013176503f622380fc80df01bc009809d01ce02042f285a3123e16841fc803b01d2063e0ce82d680e702940c78cc3198235b479b839900e63c8a0c7c0a506e2063c61b8d6b186a0e446b38073a02e1f0403980b3095241aa0c7c0a506b2066465e8cbf08363c8405984a907bd06365cc86f9180d062e60f8aa30e4a2ed20c4d0b70cd5061e1e783ea82d705ac0c383a906ba3ec20c3cf7d07063e4a0c2cf131e2e0e0c788414d829a39a20c1c3831d2106066a08d3d075235120bbcdb7066236420b9cf1f06ce3c4a0b5cfc107763e820b3c4cd041209120adcf371ad60664790407d80fa3c5c79b83b31ad9053673083671cb504f607c81bb024d04b60b68415025901fe03f80750f8101fe818838508b60e1c2b7807f028504b60b681311f31043e09e810e822704b4089414b8112101c27f8098827f05cc02f831c802b0dcc00a8373027e362c1ae8d96827f0dcc1c683ab1eed04f609f8347027904fe09f837b057e3de209fc13f1f0505160a28bf4828f02cc05c41458df22e3a09fc3631f3504f60878391075e3dd2076c0b301d904be059812e817b111c05e413987fe04e41d583c6827335dc1d38f50825f022404c40ed814a03b2096c12d06f60afc788412d9e3e0d8c7894129825204b47dd83911f3d04b61a383831f5104a67e58faf06f63efa08dc5a100521b5208cc3ef0c920fea08ace09075e380a089cf211e5a0d7478a410f821e3e047bb83831f15043e0878f9906ce3eda087c35d07523e92006c1910019042e1df800c81df03bc0064109877a0032083cb4f001903fe257800c80b3016400640bd817a0032017c02f001903f6083800c81ef237c00640e58ed20032068d109001903361a8800c8197128c00640c983ce0032063c1670019031609e800c81830dac00640bf959a003205cc60b001902de26c800c8167152400640af89a60032056c4dd001902ae26b800c814b149c00640a383ae003204fc1c30019027621c800c8133158c00640938abe0032048c55d0019023e2ad800c811314a4006408789c60032041c2a917e60a945cb408180ca165203ec07d1e2a0ec46b5407d86b20ebc6b240658192019203bc559001901d6426800c80df172c057406d83b20032031c06300da36a41d48db880db0ec41d58fc280c73e546c983571f11017e0e5800c80a70994135880b0ae50136006860b086e03f2025c1d3001901067478e9506ce3a7201fce5f1d22055c7c5403b8ac20032016c09914fd007e147801f050a3c42006c00d04f1006e001801b1049007e14782850766359a00dc211043a) (ReplayFast.packedGroup 6 0xac0078013007a443c025801501460504042813f00ce007c00e82ce803f004c00a88d1002e003c01e8003025219ac082836d033e05b4740401d8bda173c08586431132028200cc013002a234400b80030646093c1dc8af6802f004c00b85c7001e411c00c8003201a0ca47f880d680330224001865b0132038c7654017801e004c00a80a3007a260c00c801d04d22c7c00980a3001e00f44c1805f002a005c0b88019003a09a403887fb000605b40968a5d02663a0200ec0dd0025006600980dd0026028c00c8071001e005400b803d13060ca4703816d028201b402580a90efe46f200cc003001e004c823805f002a005c0b887fb014600f44c1832901ba012c20e82f504f61b1400c8e07107e08a41bd807102ba3c0a00cc0a300e2004c06e80130146003c01e898304d200543fd801902da2c7a00cc00300a22c5a00bc00f00260ca48238003002e13f48548019003a1a4c2068668803b004c0078329208e005c27e90a9014601c400c801d002a1fec01e8983000601b406e869b015205b40968e07031a2c5200ec00f0026028c01e898301ba09a200cc017001e004c82380190cb6038c44240198b8e003c0099047002e13fc0448003201a203a00bc00f002600348234015802602cc0078015000601d400980a3001e00f40258019071603c42b780168033111c07a4017a17603fa00ac00d0211004e0078003002603ac0218019002a0e2c83e856f02860e6c059800c802b008400b8015001e000c00980eb211e0084051814320da430423a83230cce01c40b68e071645006603f8ed9028500560108015002f4984001802702550056001800f002603ac010908f00be050c03f90c108ea02c4191866706da2bdc58e8bfb0e1e2a6a009c00f0006004c03f812f1055004e00a80a30046004c038828102da3032009c003001e028c02f8015004600a40368013002e022c30e8038802f017c01b80170146012c00a80030046003c014801d0702029400c844904f6048434984848033000c00780a300be00540118029003a03640a1801f0062004c01f800f0b46006420685cd0c5209d4030403f8026028c036805f002a000c011800f0052182430680388027017c001800f01460054011802901b2029400940378146017c06c80150006050c011800f0052007c00e803107021c5401b80f30f86000c03680d90286003c051805f002a008c01483810e2a007c00e8031006e03cc23f905704fa14e40f2803980e205b40544037889640f2018c0a5001e168c035905b029e08fc2258485006217342f284eb009900c636585d8803b029406c80030286003c051805f002a008c014801f0b9200c4035905b029e08fc1a982c70896099c2428231003900c60018015028600ac362829906f61532015c0a300e100a60a185a301f20e241898009026a04f41d3837b1a5e055c69f4023801e000c0a185a301b2017c0598029014a031408384470b9201ac09d80230a1e023403d802b07020b14163831a805702cc05284470a1e023443b40298006050c059800f001a40c200ac0151ad500860018074803f000c00f865b1d9602e200fc5c70112000c3f3840b07aa18e200ac0a3033601c2009cecb0131003e00a8029001e000c01080dd081e004a00ac029005600542e58031056e007a018c029081e0056015800f0006005406e8e1306c63832015c029001e000c15f83a7005600546f78d2280570dec15f8029001e03742078e0a8053003c00180b5005200ac15f834701ba3842015c029000602d400780dd00a900a600180b5001e11f400180b5001e037470d83a91c1d003e00780218006025200fc003014601c405a80150b96012c075801f00420a6436286cb01923ff405f91b28043172c932807520f5007e00180a300e202d400a8dfb024d003e051800f040e000c00f810f00d2097200fc003081e044a007c0bb003e003c01082bf1dd100860018eec801f000c007906d0029003e0108347057e003c00180a300ce228c038817f005217344c185e50b2a21ec01b85710b4210240b784870096059c72140299cbe00fc0b182b91ea500860018029014601c4140802120da043a010c0a31146019c00780030b9a260c2f28595028221ec01580370072168401086f5090e0fe455e8ae50df22b9a014c003016a0054075909f014600a403a8071027206840b1816520f634c200fc003003e221c00f8031075201248368efc8093007c01883ab081e0f8a018c01f20da3bda014c2b90d8a032200fc0030225003e001800f01c6007c08940139c1e38541ae8e16801f00a405180f90026000c00a800f24c100a6001814b028e000c071801524c2004a00fc0030026052c00f80eb014603e400787fa803f028c07c80130006037400a800f0d65004e001810f016a01a40c4400f803e000c007802900621b140094031800600c2014c5cb05aa1b541d1840f00960b540a88029023900c62078138805346cc80b401f80061b04009cdfb0191003e001807524c1000e04e80030076023c00780130a02407493080c10d822392009c00f014601c402f80e90076000c04e801f06263b6406d80fd0269003e074803b001e030c0ad400f8096028c074808f0076000c052809d20da004c860805b216e111c007800500b21cd4050850f055625d2009c08f0076000c0528049013a004c0188011004a))) (q (q (ReplayFast.packedGroup 6 0x163402e400782a639a41d88e5a800700ec003802501564984043805f00160c74001400b804a1b0c364800b000e00bc07284090a0a0f542cf82cf014e1f82017c0e3015600949308007000500960558007004a077c84f9228804b02ac00388d1004a014c015402580fe02ac4688087000e02b401f81550046009402591b2804b001c01f8155214a008a005c02f0156002c84f8025245100be055802e806701ec054402fa4c2002a012c00b01562342005c03b0016001c0128e7f1cfa0d7473d4025805e1b0c01d800b010e03e401a804b007a017c01982cf000e02ac0018087015a228c3ec814901a60b740124033815a04cc54b803313bd00f6055803d015a30340868be8807b021c07c813300be02b454b810d151d00d6025805f005e1b0c364800b010e03e403680ad097200f40998a9713aa071c08080d1006a29f201ec02f0d861b24005808701f201b405580ad097228345c38b9b059e071c086810101a22ea438f873d0f6211941d691150eba46cc43d402f8076002c003802f005500d60998a9713aa29d4221851d0e3e043409b402b80560102017c0070076012c01f81df010e03e4056815500ae008a015c07300d23a32012ce551ca20d747294021810e02b40f887d30249002e00380550005001e04380ad004e00ec00380f908b640c491f870900260084005809f00c9005e0248d3e8023013474c83571d29001e0088007007602b424f81ed0cd6010c01e80eb04c63522008c027015a005c82485a90021006e18f8037005d005e013803b000e02b4043801703e200ac00d80590715006e02380530041005e0568087006a009c01d8007010e017c032802100e1001e02f80ad20fa00140049045093e052419486c90076009c1b8806d0156019403f88b90102012c00383f900021a2c32b80170cd2098c00d4017805a02a40358133002e3892003c0ad004e00ec822804b0652019403f88b9119a001c0128061071a057c0ac8e2480c3044469440259172018404b82c1044a34ac208874e800f02b402d907d000e001404080d50652019424f86c3012201dc012807c810302b4194803b20ed01fe043807080fb14fc206850f0cee006c13082cc80f70bdc099802c804b02b424f808706220c0c1bc82ad010e0de40cb80ad007600942fb807b0cda06bc03884cd18f101ee28684fb20fa113c81840759a5a0ea469a407387520d7474c40658156021c09a80ad20fa0192037c045157606a2035c4cd00d61804067406b82c20a0c081816880d3060c02040678112174408f40218042004a032c03b00a5018645c838d012d008601088b902a6057c1c68e84809335141c18d408043004c02488b902aa35141c18d3e802700840098e65071a39a2009c02100260d5c730405b87ee3532029c0ad00a61cc405580a3073a017c09a81ed01de0166887801080a7014c02ac17b00be02ac18e402380460532029c39d03bd01460c0833307620d5c747404d871a066474e40499af635e41c18d7e807f00fc0dc4039a18219aa001c00300720faa00ac003002a06141ae83a91e4500fe01f835d07523d7201fcf5307063d3201cc03906ba0eac6b340399aca0e3478840378006194c797403580960492000c001006335bc017838d1e4900be0018f3080570a8417b400180020dc401582fb007600ac000832d065d00ae93080ab001900060008f3f005600c40008037198a498480e800520fa00bc1fa8074805741b4018800100563e4477c803524c2172c07b85e4806b16941098ed08063000401b802b198a00c47c885cb1bf6000c7c282c9016e00d407c40318f8202cc01880cd000e001480b850b0ade0e1423d80ca806f344c67785a30b0100d67c28e9305920564367820280030004015cd8f001a009e055802a800300040134031873e1c22000c3590bba00c4000909f022d00061ac835700623ee466280b30002088476f403186ae00ec01580af093e0884758402b815a00a680c839b0ade0f82013c3570bba0bcc01d8f848047008c1c183a91cb1008e732835d1cbd00861a58d30803b00ec01e83292092443c2b790bb0039007e1c5801d8cda004200ac00302e63cba009c199070634c2008c80b001a024400a80e30022000c2d185a1114a061c1e480350dd230aa008c01501c6028c038880b000600440ef85ad07f2007400f838d070636d46d98db70822004a00fc003033635a200ec003003a066c6ca401d9ace0d5c79140159016000c00a840906fe0dc42d185ad0b6211841fc8011014601c4025806d001a02ac57b8019899e02a400bc13114622fdc0198b96802b028c038800d0122012c036880b000602b40558015049e005c2d188a50d9e00640c38335028246240a481450006082418a87dd019d006612780a300e201b40018bf315ee06f437a82dd0105005e127800d015a000c0088bf315ee1bd400782a514610056051880b0006407c2d285af03be1014008816b07f203744518bf304d22c8c41f82a500271ba4601400f8006133c37a809b06ba0e0c1c68d1f08b637aa006c003001e004c01e8017001a407c1c487f701c619b41e88018801b004c001800f007a028c00a80e3001a3b2c88785a909fa00740be898311a2007c010801700260054468802306f63c8a011c003042900860018391068e3c7a00fc0171231007602f800d09fa000c00980e31d96) (ReplayFast.packedGroup 4 0x1334011909f009d003e326817321723cca005c1771b1234c422e804516c1000602f800b0156234400080870156002c056800f221e01b4008803b00061b3c0198050802300ec00186cf00a5003e05580052031002e000800b0076000c36781df015a443c02f803b00061b3c0558087026a003c1728032801f004400b400b800202b4428806d00be000c367803b0156021c0bc803300550006056800b003a000c367807f0002002c00d803b0d9a02ac0b5840500be1ba40bc8aa3183e04cc015400b80fe000c36780010076077c00580ad093e0dc401d80030d9e01b4025801b08c2003c021801e801f2bdc05580ad0031002e056803b00061b3c0ef849f006239dc025834100362bdc148800f17e5000605588d1015601fc056800b0052000432b803b00061b34367802706ae05dc374803b00061b3c055839d004a0142013c0010cae00ec00186cd0d9e02ac1ce8051004a1ba47c983ab02ed009660f813300da017c016400b800201fc01d80030d9a1b3c16a80ab015a12e4013800b005e00d47c18fc10dd200dc01240358762194c7c386e900da012c02f818b182a0404523402f9b4205dc6c486530dd200965f9810d1829002e00186c700761b3c03180010156427c3668087015a1024033839d203201440d580071b4205dc6ac83fd1b4a)) (q (ReplayFast.packedGroup 3 0x3cba003c03b000a001c1c18172800f000c3678005007606141d48f1e800b02b400186cf00760004002849f0cd619b420180eb04c643fa002c8510cd9000601d80030d9a1b3c056807f00021b842b689e503e20fe401087d30606001c063806f221e001400485a92092016c009807709de05d2003c0030d9a00043e9802103e201fc01d86cf015602b4003800b11a20052005c00b00ea46d4266400b87560d5c78b400780060004366802100fe00ec367800b00f2001c0ef839d00a1002e000807f00061b343e9802103e200ec36780ad001600440078f2e8023004400186cd0fa600840f8856d00761b1c36780ab015a) (ReplayFast.packedGroup 0 0xd000600ec36780ab000200e4002803b00061b3c00381850786))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28771 : (runProg 6 (evenMask 217) (s28771,get4 s28771 0) p28771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h20 h24 h27 h63 h64 h72 h80 h88 h91 h100 h103 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z932 u84 84),Z5122,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1967,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1967,Z1967⟩,⟨Z2749,Z7092,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z172 72),Z4356,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1299 93),(R Z5268 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2183,Z6202,Z2183,Z2183⟩,⟨Z2964,(R (R Z7336 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z472,(R (R (R Z4647 u63 63) u103 103) u127 127),Z472,Z472⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6586,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R (R Z3286 u60 60) u63 63) 64),(R (R Z7633 u24 24) u88 88),(R u64 (R (R Z3286 u60 60) u63 63) 64),(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4981 u100 100),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1756,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z6834,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,Z7741,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4082 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2031,(R (R Z5859 u63 63) u127 127),Z2031,Z2031⟩,⟨Z2778,(R (R Z7176 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z276 72),Z4450,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1345,(R (R Z5306 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2223,Z6412,Z2223,Z2223⟩,⟨(R u124 Z2987 124),(R (R Z7489 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z506,(R (R Z4690 u63 63) u127 127),Z506,Z506⟩,⟨(R u29 Z1502 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3372,(R (R Z7653 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5013 u100 100) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1815 u100 100),Z5736,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3675,Z7773,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1120,(R (R Z5182 u63 63) u127 127),Z1120,Z1120⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7227 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z318,Z4536,Z318,Z318⟩,⟨(R u91 Z1401 91),Z5459,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2247,(R (R Z6470 u24 24) u88 88),Z2247,Z2247⟩,⟨(R u124 Z3080 124),Z7513,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4732 u63 63) u127 127),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1535 93),(R Z5612 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6771,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3456,(R (R Z7674 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z5041 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1833,(R (R (R Z5760 u63 63) u100 100) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z6910,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3733,Z7805,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4218,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,(R (R Z5234 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2158,(R (R Z6124 u24 24) u88 88),Z2158,Z2158⟩,⟨Z2878,Z7257,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4582 u100 100),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1442 91),Z5488,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u124 Z2284 124),Z6535,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7549,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z580,Z4957,Z580,Z580⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5637 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2479 80),Z6815,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5091,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1936,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1936,Z1936⟩,⟨(R u124 Z2659 124),(R (R Z6979 u24 24) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z962 u27 27),(R Z5140 u103 103),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1973,Z5838,Z1973,Z1973⟩,⟨Z2763,(R (R Z7112 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4368 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z5280,Z1316,Z1316⟩,⟨Z2187,Z6218,Z2187,Z2187⟩,⟨(R Z2969 u60 60),Z7346,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z488,Z4654,Z488,Z488⟩,⟨(R u93 Z1490 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6608,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R (R Z7637 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z608 80),Z4987,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1761 u100 100),Z5720,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2521 113),Z6840,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,Z7746,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z5163,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2036,(R (R Z5868 u63 63) u127 127),Z2036,Z2036⟩,⟨Z2782,Z7181,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4467 u63 63) u127 127),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1350,Z5426,Z1350,Z1350⟩,⟨Z2232,Z6432,Z2232,Z2232⟩,⟨Z2992,Z7498,Z2992,Z2992⟩⟩,⟨⟨Z510,Z4696,Z510,Z510⟩,⟨(R u29 Z1506 29),Z5599,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R (R Z6752 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R (R Z7657 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z5019 u100 100),Z696,Z696⟩,⟨Z1821,Z5741,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6861,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,Z7778,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4160 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R (R Z5189 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2842 64),(R (R Z7232 u24 24) u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4551 u63 63) u127 127),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u91 Z1407 91),(R Z5464 u100 100),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2255,(R (R Z6478 u24 24) u88 88),Z2255,Z2255⟩,⟨(R u124 Z3092 124),Z7519,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z556,(R Z4911 u100 100),Z556,Z556⟩,⟨(R u29 Z1555 29),(R Z5617 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6793,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3463,(R (R Z7679 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5047,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1837,(R Z5768 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6948,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3756,Z7818,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4250 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),(R Z5239 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2162,Z6138,Z2162,Z2162⟩,⟨(R (R Z2890 u88 88) u128 128),Z7266,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4595,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u124 Z1452 124),(R (R Z5493 u63 63) u127 127),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6543,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3169 64),(R (R Z7568 u24 24) u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4961,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5645,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3570,Z7707,Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5098,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1945,(R (R Z5806 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6989,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3888,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z991 20),Z5144,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1983,Z5845,Z1983,Z1983⟩,⟨Z2770,Z7131,Z2770,Z2770⟩⟩,⟨⟨Z247,(R (R Z4419 u63 63) u127 127),Z247,Z247⟩,⟨Z1327,(R Z5287 u103 103),Z1327,Z1327⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨(R u124 Z2973 124),Z7356,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z495,Z4666,Z495,Z495⟩,⟨(R u93 Z1494 93),(R Z5560 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6632,Z2329,Z2329⟩,⟨Z3327,(R (R Z7643 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z615,Z5003,Z615,Z615⟩,⟨Z1770,(R Z5725 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z6845,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3647,Z7754,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4108,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z5168 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2044,Z5968,Z2044,Z2044⟩,⟨Z2790,Z7204,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z289 72),Z4518,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨Z2238,(R (R Z6454 u24 24) u88 88),Z2238,Z2238⟩,⟨(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R Z7504 u24 24) u88 88),(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R (R Z3021 u27 27) u60 60) u63 63)⟩⟩,⟨⟨Z517,(R (R Z4708 u63 63) u127 127),Z517,Z517⟩,⟨(R u29 Z1510 29),Z5603,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6756,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3430,(R (R Z7662 u24 24) u88 88),Z3430,Z3430⟩⟩,⟨⟨Z722,Z5027,Z722,Z722⟩,⟨Z1825,(R (R Z5746 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6866,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3710,Z7784,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4183,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),Z5213,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2128 109),Z6032,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2848 64),Z7238,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z340,(R (R Z4557 u100 100) u103 103),Z340,Z340⟩,⟨(R u91 Z1411 91),(R Z5469 u100 100),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R Z2268 u60 60),(R (R Z6486 u24 24) u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7526,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z565,Z4917,Z565,Z565⟩,⟨(R u93 Z1581 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩,⟨Z3493,Z7690,Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5053 u63 63) u127 127),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1871,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4316,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z5246 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2171,Z6154,Z2171,Z2171⟩,⟨(R u113 Z2921 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4608,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),Z5501,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6556,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3207 u128 128),(R (R Z7572 u24 24) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z593,Z4966,Z593,Z593⟩,⟨Z1712,(R (R Z5652 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7715,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z895 20),Z5109,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1949,Z5812,Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4069,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z998 20),(R (R Z5149 u100 100) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1998,(R (R Z5852 u63 63) u127 127),Z1998,Z1998⟩,⟨Z2774,Z7146,Z2774,Z2774⟩⟩,⟨⟨Z266,(R Z4440 u103 103),Z266,Z266⟩,⟨Z1333,Z5298,Z1333,Z1333⟩,⟨Z2211,(R (R Z6354 u24 24) u88 88),Z2211,Z2211⟩,⟨(R u124 Z2983 124),Z7364,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z502,(R (R Z4672 u63 63) u127 127),Z502,Z502⟩,⟨(R u93 Z1498 93),Z5568,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R (R Z7647 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5007,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6850,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3656,Z7769,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4119 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),Z5174,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u72 Z2071 72),Z5990,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7210,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z298,Z4528,Z298,Z298⟩,⟨(R u91 Z1394 91),(R Z5454 u100 100),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2242,(R (R Z6462 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u124 Z3033 124),(R (R Z7508 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4720 u63 63) u127 127),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1531 93),(R Z5608 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R (R Z6767 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3451,(R (R Z7668 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1829,(R Z5754 u100 100),Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z6872,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3718,Z7798,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4188 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z5221 u63 63) u127 127),Z1167,Z1167⟩,⟨Z2150,Z6068,Z2150,Z2150⟩,⟨(R u64 Z2857 64),Z7248,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4564 u100 100),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1425,Z5476,Z1425,Z1425⟩,⟨Z2275,Z6506,Z2275,Z2275⟩,⟨(R (R u124 Z3103 124) u128 128),Z7533,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z573,(R (R Z4936 u63 63) u127 127),Z573,Z573⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨(R u80 Z2468 80),Z6810,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3531,Z7697,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5068,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1920 u103 103),(R (R (R Z5785 u63 63) u100 100) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3767⟩⟩,⟨⟨⟨Z141,(R Z4332 u100 100),Z141,Z141⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,(R (R Z6186 u24 24) u88 88),Z2177,Z2177⟩,⟨Z2942,(R (R Z7320 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z455,(R (R Z4620 u63 63) u127 127),Z455,Z455⟩,⟨(R u29 Z1477 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6574,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3279 64),Z7592,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z599,Z4974,Z599,Z599⟩,⟨Z1735,(R Z5711 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6830,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3616,Z7735,Z3616,Z3616⟩⟩,⟨⟨Z927,Z5116,Z927,Z927⟩,⟨Z1960,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1960,Z1960⟩,⟨Z2738,Z7084,Z2738,Z2738⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),Z5125,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1969,(R Z5833 u103 103),Z1969,Z1969⟩,⟨Z2750,(R (R Z7108 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z178 72),Z4364,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1307,(R Z5272 u100 100),Z1307,Z1307⟩,⟨Z2184,Z6203,Z2184,Z2184⟩,⟨Z2965,(R (R Z7339 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z475,(R (R (R Z4648 u63 63) u103 103) u127 127),Z475,Z475⟩,⟨(R u93 Z1487 93),Z5538,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R (R Z3289 u60 60) u63 63) 64),(R (R Z7634 u24 24) u88 88),(R u64 (R (R Z3289 u60 60) u63 63) 64),(R u64 (R (R Z3289 u60 60) u63 63) 64)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4983 u103 103),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1758,(R Z5717 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2517 113),Z6835,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,Z7742,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z4084 u100 100),Z35,Z35⟩,⟨(R u20 Z1009 20),Z5158,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2032,(R (R Z5862 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2779,Z7177,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z277 72),Z4454,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1347,Z5308,Z1347,Z1347⟩,⟨Z2224,Z6416,Z2224,Z2224⟩,⟨(R u124 Z2988 124),Z7490,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z507,(R (R Z4691 u63 63) u127 127),Z507,Z507⟩,⟨(R u29 Z1503 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6738,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,(R (R Z7654 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z693 u16 16),(R Z5014 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z5737 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3679,Z7774,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1121 u24 24),Z5185,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2084 45),Z6002,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7228 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z320,Z4546,Z320,Z320⟩,⟨(R u91 Z1404 91),Z5460,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2249,(R (R Z6472 u24 24) u88 88),Z2249,Z2249⟩,⟨(R u124 Z3086 124),Z7515,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z551,Z4907,Z551,Z551⟩,⟨(R u93 Z1536 93),(R Z5613 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),Z6772,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3458,(R (R Z7675 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z807 80),Z5043,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1834,(R (R Z5762 u100 100) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6918,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3735,Z7806,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4226,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,Z5236,Z1193,Z1193⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨(R Z2887 u128 128),Z7258,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5489,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u124 Z2287 124),Z6536,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7550,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z581,(R Z4958 u103 103),Z581,Z581⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5639,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),(R (R Z6818 u24 24) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3566,Z7702,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5093,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1937,Z5797,Z1937,Z1937⟩,⟨(R u124 Z2665 124),Z6982,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z5141,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1974,Z5839,Z1974,Z1974⟩,⟨Z2764,Z7128,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),(R Z4382 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5281,Z1321,Z1321⟩,⟨Z2188,Z6220,Z2188,Z2188⟩,⟨(R Z2970 u60 60),Z7348,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,Z4655,Z489,Z489⟩,⟨(R u93 Z1491 93),Z5552,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6614,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3323,(R (R Z7638 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z609 80),Z4989,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1762 u100 100),Z5721,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2522,Z6841,Z2522,Z2522⟩,⟨Z3642,Z7748,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2038,(R (R Z5871 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2783,Z7182,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4468 u63 63) u127 127),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1353,(R (R Z5430 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,⟨Z2997,(R (R Z7501 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z511,Z4704,Z511,Z511⟩,⟨(R u29 Z1507 29),(R Z5600 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6753,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3413,(R (R Z7658 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1822,(R (R Z5742 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6863,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3691,Z7779,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z87,Z4162,Z87,Z87⟩,⟨(R Z1142 u88 88),(R (R Z5192 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2116 109),Z6016,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,(R (R Z7233 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4552 u63 63) u127 127),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u91 Z1408 91),(R Z5466 u100 100),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2257,(R (R Z6480 u24 24) u88 88),Z2257,Z2257⟩,⟨(R u124 Z3093 124),Z7522,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4913 u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1556 29),Z5618,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,(R (R Z7680 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5049,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1838,(R Z5769 u100 100),Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6950,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3758,Z7819,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4251 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z5240,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2164,Z6140,Z2164,Z2164⟩,⟨(R (R Z2891 u88 88) u128 128),Z7267,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4596,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u124 Z1455 124),Z5494,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2300 45),Z6544,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,(R (R Z7569 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z590 u16 16),Z4962,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3589,Z7708,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5100,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1946,Z5807,Z1946,Z1946⟩,⟨Z2705,Z6995,Z2705,Z2705⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3889,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z992 20),Z5146,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1984,(R (R Z5846 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2771,Z7137,Z2771,Z2771⟩⟩,⟨⟨Z255,Z4426,Z255,Z255⟩,⟨Z1328,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1328,Z1328⟩,⟨Z2199,Z6252,Z2199,Z2199⟩,⟨(R u124 Z2975 124),Z7357,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z499,Z4668,Z499,Z499⟩,⟨(R u93 Z1495 93),(R Z5561 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z6656,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R Z7644 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5004 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1782,(R Z5726 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2527 49),Z6846,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3649,Z7756,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1095,Z1095⟩,⟨Z2047,Z5980,Z2047,Z2047⟩,⟨Z2797,Z7205,Z2797,Z2797⟩⟩,⟨⟨Z290,Z4520,Z290,Z290⟩,⟨Z1357,Z5437,Z1357,Z1357⟩,⟨Z2239,(R (R Z6456 u24 24) u88 88),Z2239,Z2239⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7505 u24 24) u88 88),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z519,Z4716,Z519,Z519⟩,⟨(R u93 Z1527 93),Z5604,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6757,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3433,(R (R Z7663 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z724,(R (R Z5028 u63 63) u127 127),Z724,Z724⟩,⟨Z1826,(R (R Z5749 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2574,Z6869,Z2574,Z2574⟩,⟨Z3712,Z7785,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4185 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,Z5217,Z1146,Z1146⟩,⟨Z2133,(R (R Z6054 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u64 Z2851 64),Z7239,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z343,(R (R Z4558 u100 100) u103 103),Z343,Z343⟩,⟨(R u91 Z1412 91),(R Z5471 u100 100),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2269,(R (R Z6488 u24 24) u88 88),Z2269,Z2269⟩,⟨(R (R u124 Z3100 124) u128 128),Z7528,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z567,Z4919,Z567,Z567⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5626 u103 103),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u64 Z2441 64),Z6803,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3495,Z7691,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5056 u63 63) u127 127),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u45 Z1873 45),(R Z5779 u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4318,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1260 29),(R Z5258 u100 100),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2173,Z6156,Z2173,Z2173⟩,⟨(R u113 Z2927 113),Z7310,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4616,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6560,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3208 u128 128),Z7582,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z596 80),Z4968,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1723,(R Z5708 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,Z7724,Z3613,Z3613⟩⟩,⟨⟨Z900,Z5110,Z900,Z900⟩,⟨Z1950,(R (R Z5813 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z7054,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4070,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z999 20),(R Z5150 u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1999,Z5855,Z1999,Z1999⟩,⟨Z2775,Z7152,Z2775,Z2775⟩⟩,⟨⟨Z267,Z4442,Z267,Z267⟩,⟨Z1335,Z5299,Z1335,Z1335⟩,⟨Z2212,(R (R Z6356 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u124 Z2984 124),Z7370,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z503,Z4680,Z503,Z503⟩,⟨(R u93 Z1499 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6720,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R (R Z7648 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5008,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5732,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),Z6851,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3671,Z7770,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4120 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),Z5176,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u72 Z2072 72),Z5992,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2835 u127 127),Z7212,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z300,Z4530,Z300,Z300⟩,⟨(R u91 Z1395 91),Z5455,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2243,(R (R Z6464 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7509 u24 24) u88 88),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z542,(R (R Z4729 u63 63) u127 127),Z542,Z542⟩,⟨(R u93 Z1532 93),(R (R Z5609 u100 100) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6768,Z2382,Z2382⟩,⟨Z3452,(R (R Z7669 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z755 80),Z5037,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1830,(R Z5755 u100 100),Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z6875,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4202,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1169 u24 24),Z5224,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2151,Z6080,Z2151,Z2151⟩,⟨Z2867,Z7249,Z2867,Z2867⟩⟩,⟨⟨(R u72 Z383 72),(R Z4566 u100 100),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u20 Z1427 20),(R (R Z5480 u63 63) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2278 124),Z6512,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7536,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z574,Z4952,Z574,Z574⟩,⟨(R (R Z1627 u16 16) u24 24),Z5633,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2470 80),Z6811,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3540,Z7698,Z3540,Z3540⟩⟩,⟨⟨(R u80 Z826 80),Z5069,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1924,(R (R (R Z5788 u63 63) u100 100) u127 127),Z1924,Z1924⟩,⟨Z2626,(R (R Z6975 u24 24) u88 88),Z2626,Z2626⟩,Z3771⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4334,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u93 Z1287 93),Z5263,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R (R Z6187 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2946,(R (R Z7333 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4624 u103 103),Z459,Z459⟩,⟨(R u29 Z1483 29),Z5515,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z6576,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3280 64),Z7605,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z600,Z4975,Z600,Z600⟩,⟨Z1736,(R Z5712 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6831,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,Z7736,Z3618,Z3618⟩⟩,⟨⟨Z929,(R Z5117 u100 100),Z929,Z929⟩,⟨Z1961,(R Z5824 u103 103),Z1961,Z1961⟩,⟨Z2742,Z7085,Z2742,Z2742⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5126 u63 63) u127 127),Z934,Z934⟩,⟨Z1971,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1971,Z1971⟩,⟨Z2754,(R (R Z7110 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4366 u63 63) u127 127),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1309,(R Z5275 u100 100),Z1309,Z1309⟩,⟨Z2185,Z6204,Z2185,Z2185⟩,⟨(R Z2967 u60 60),Z7344,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z478,Z4650,Z478,Z478⟩,⟨(R u93 Z1488 93),Z5540,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6602,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R (R Z7635 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z605,Z4985,Z605,Z605⟩,⟨(R Z1759 u100 100),Z5718,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2518 113),Z6836,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3637,Z7743,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z5160,Z1042,Z1042⟩,⟨Z2033,Z5864,Z2033,Z2033⟩,⟨Z2780,Z7179,Z2780,Z2780⟩⟩,⟨⟨Z282,Z4462,Z282,Z282⟩,⟨Z1348,(R (R Z5309 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2229,Z6424,Z2229,Z2229⟩,⟨Z2990,Z7491,Z2990,Z2990⟩⟩,⟨⟨Z508,(R (R Z4692 u63 63) u127 127),Z508,Z508⟩,⟨(R u29 Z1504 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6741,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3382,(R (R Z7655 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z694 u16 16),(R Z5015 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6859,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,Z7776,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4150 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R (R Z5186 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u45 Z2096 45),Z6004,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2840,(R (R Z7230 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z322 u8 8),Z4548,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1405 91),Z5462,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2251,(R (R Z6474 u24 24) u88 88),Z2251,Z2251⟩,⟨(R u124 Z3087 124),Z7516,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u91 Z554 91),Z4908,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1552,(R Z5615 u100 100),Z1552,Z1552⟩,⟨(R u45 Z2395 45),Z6773,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R (R Z7676 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5045,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1835,(R (R Z5764 u100 100) u103 103),Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6946,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3738,Z7812,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4230,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),(R Z5237 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2160,Z6134,Z2160,Z2160⟩,⟨(R (R Z2888 u88 88) u128 128),Z7259,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z392 72),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5490,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R Z2290 u100 100),Z6540,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7558,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z585,Z4959,Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5642 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3568,Z7705,Z3568,Z3568⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5096,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1940,Z5798,Z1940,Z1940⟩,⟨(R (R Z2677 u84 84) u100 100),Z6984,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z5142,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1975,(R (R Z5842 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2768,Z7129,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z4402,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z5283,Z1322,Z1322⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨Z2971,Z7353,Z2971,Z2971⟩⟩,⟨⟨Z491,Z4656,Z491,Z491⟩,⟨(R u93 Z1492 93),Z5554,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6615,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R (R Z7639 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4990 u63 63) u127 127),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1763,Z5723,Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z6842,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3644,Z7749,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4102,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z5165 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,Z5960,Z2041,Z2041⟩,⟨Z2785,Z7202,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z287 72),(R Z4514 u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨Z2236,(R (R Z6450 u24 24) u88 88),Z2236,Z2236⟩,⟨Z2999,(R (R Z7502 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z512,(R (R Z4706 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1508 29),Z5601,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6754,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3417,(R (R Z7660 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z709 80),Z5024,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1823,Z5743,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6864,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3707,Z7782,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,Z4166,Z88,Z88⟩,⟨(R Z1143 u88 88),Z5211,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),Z6020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2845 64),(R (R Z7234 u24 24) u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4553 u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1409 91),(R Z5467 u100 100),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2260,(R (R Z6482 u24 24) u88 88),Z2260,Z2260⟩,⟨(R u124 Z3094 124),Z7524,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u91 Z558 91),Z4915,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1567 29),Z5620,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6795,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3465,Z7688,Z3465,Z3465⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z5050 u63 63) u127 127),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1840,(R Z5770 u100 100),Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z6954,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3759,Z7824,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4252 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z5241,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,Z6148,Z2166,Z2166⟩,⟨(R (R Z2892 u88 88) u128 128),Z7272,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z406,Z4602,Z406,Z406⟩,⟨(R u29 Z1468 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6548,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3205 u128 128),(R (R Z7570 u24 24) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4964,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5648,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,Z7709,Z3591,Z3591⟩⟩,⟨⟨Z883,(R (R Z5101 u63 63) u127 127),Z883,Z883⟩,⟨Z1947,Z5809,Z1947,Z1947⟩,⟨(R u113 Z2708 113),Z7016,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z993 20),(R (R Z5147 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1987,Z5848,Z1987,Z1987⟩,⟨Z2772,Z7138,Z2772,Z2772⟩⟩,⟨⟨Z256,Z4428,Z256,Z256⟩,⟨Z1329,Z5294,Z1329,Z1329⟩,⟨Z2209,Z6256,Z2209,Z2209⟩,⟨(R u124 Z2976 124),Z7362,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z500,(R (R Z4670 u63 63) u127 127),Z500,Z500⟩,⟨(R u93 Z1496 93),(R Z5562 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z6664,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R (R Z7645 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5005,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1783,(R Z5727 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2528 49),Z6848,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3651,Z7757,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4116,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5172,Z1101,Z1101⟩,⟨(R Z2053 u8 8),(R (R Z5982 u24 24) u88 88),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2817,Z7206,Z2817,Z2817⟩⟩,⟨⟨Z291,(R Z4524 u103 103),Z291,Z291⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨Z2240,(R (R Z6458 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u124 Z3028 124),(R (R Z7506 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z525,(R (R Z4718 u63 63) u127 127),Z525,Z525⟩,⟨(R u93 Z1528 93),Z5606,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6758,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3434,(R (R Z7664 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z746 u16 16),(R Z5031 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1827,(R (R Z5752 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2575,Z6870,Z2575,Z2575⟩,⟨Z3715,Z7788,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4186 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),Z5218,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,(R (R Z6056 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2852,Z7240,Z2852,Z2852⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4559 u100 100) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1413,Z1413⟩,⟨(R u124 Z2271 124),Z6498,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7529,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z568,(R (R Z4920 u63 63) u127 127),Z568,Z568⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5627 u103 103),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u64 Z2452 64),(R (R Z6806 u24 24) u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3506,Z7692,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5062,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u109 Z1905 109),(R Z5781 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1261 29),Z5259,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2175,Z6171,Z2175,Z2175⟩,⟨(R u113 Z2933 113),Z7311,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4618 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5504,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z6570,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,Z7583,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z597 80),(R Z4971 u103 103),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1733,(R (R Z5709 u100 100) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2510 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7733,Z3614,Z3614⟩⟩,⟨⟨Z908,Z5111,Z908,Z908⟩,⟨Z1951,(R (R Z5816 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2731,(R (R Z7056 u24 24) u88 88),Z2731,Z2731⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1003 20),(R Z5152 u100 100),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2001,(R (R Z5856 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2776,Z7154,Z2776,Z2776⟩⟩,⟨⟨(R Z269 u8 8),Z4446,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1341,(R (R Z5302 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2217,(R (R Z6402 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u124 Z2985 124),Z7371,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z504,Z4686,Z504,Z504⟩,⟨Z1500,Z5573,Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6722,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R (R Z7649 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5010,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5733,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),Z6853,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3672,Z7771,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),(R (R Z5177 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u72 Z2076 72),Z5994,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R Z2836 u103 103),(R (R Z7215 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z314,Z4532,Z314,Z314⟩,⟨(R u91 Z1396 91),Z5457,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2244,(R (R Z6466 u24 24) u88 88),Z2244,Z2244⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7510 u24 24) u88 88),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4730 u63 63) u127 127),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1533 93),(R Z5610 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6769,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3454,(R (R Z7670 u24 24) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z776,Z5038,Z776,Z776⟩,⟨Z1831,(R Z5756 u100 100),Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3726,Z7803,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4210,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),(R Z5227 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨Z2869,Z7250,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4570 u100 100),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u20 Z1430 20),(R Z5484 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2280 124),Z6533,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7546,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z575,Z4955,Z575,Z575⟩,⟨(R u80 Z1644 80),Z5634,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2474 80),Z6812,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3542,Z7699,Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5071,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1925,(R Z5791 u103 103),Z1925,Z1925⟩,⟨Z2628,(R (R Z6976 u24 24) u88 88),Z2628,Z2628⟩,Z3773⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4336,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5266,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2180,Z6198,Z2180,Z2180⟩,⟨Z2953,(R (R Z7334 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z460,(R Z4636 u103 103),Z460,Z460⟩,⟨(R u93 Z1484 93),Z5516,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6580,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3284 64),Z7612,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z601,(R (R Z4978 u63 63) u127 127),Z601,Z601⟩,⟨Z1737,(R Z5713 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6832,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,Z7738,Z3619,Z3619⟩⟩,⟨⟨(R Z930 u84 84),Z5118,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1962,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1962,Z1962⟩,⟨Z2747,Z7086,Z2747,Z2747⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z5138 u100 100),Z936,Z936⟩,⟨Z1972,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1972,Z1972⟩,⟨Z2762,(R (R Z7111 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4367 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1310,Z1310⟩,⟨Z2186,Z6212,Z2186,Z2186⟩,⟨(R Z2968 u60 60),Z7345,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z483,Z4652,Z483,Z483⟩,⟨(R u93 Z1489 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6604,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R (R Z7636 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z606,Z4986,Z606,Z606⟩,⟨(R Z1760 u100 100),Z5719,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2519 113),Z6839,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,Z7745,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4090 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z5161,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2035,(R (R Z5865 u63 63) u127 127),Z2035,Z2035⟩,⟨Z2781,Z7180,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4466 u63 63) u127 127),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1349,(R (R Z5312 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2230,Z6428,Z2230,Z2230⟩,⟨Z2991,Z7495,Z2991,Z2991⟩⟩,⟨⟨Z509,Z4694,Z509,Z509⟩,⟨(R u29 Z1505 29),(R Z5598 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6748,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3384,(R (R Z7656 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R Z695 u16 16),(R Z5017 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1820,Z5739,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6860,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,Z7777,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z5188,Z1139,Z1139⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R (R Z7231 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4550 u63 63) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1406 91),(R (R Z5463 u63 63) u127 127),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2253,(R (R Z6476 u24 24) u88 88),Z2253,Z2253⟩,⟨(R u124 Z3088 124),Z7517,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u91 Z555 91),Z4910,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1553,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2397 45),Z6774,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3462,(R (R Z7678 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z5046 u63 63) u127 127),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1836,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2602 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3741,Z7813,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4248,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z5238,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2161,Z6136,Z2161,Z2161⟩,⟨(R Z2889 u88 88),Z7265,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4592 u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5492,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u45 Z2298 45),Z6542,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3158,(R (R Z7567 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z587 u16 16),Z4960,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3569,Z7706,Z3569,Z3569⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5097,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1943,(R (R Z5801 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2681,Z6987,Z2681,Z2681⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z5143,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1976,Z5843,Z1976,Z1976⟩,⟨Z2769,Z7130,Z2769,Z2769⟩⟩,⟨⟨Z244,(R (R Z4418 u63 63) u127 127),Z244,Z244⟩,⟨Z1323,(R (R Z5284 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2197,(R (R Z6246 u24 24) u88 88),Z2197,Z2197⟩,⟨(R Z2972 u60 60),Z7354,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z492,Z4660,Z492,Z492⟩,⟨(R u93 Z1493 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6616,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,(R (R Z7640 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z611,(R Z5002 u100 100),Z611,Z611⟩,⟨Z1765,(R (R Z5724 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6843,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3645,Z7751,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z5166 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2042,Z5964,Z2042,Z2042⟩,⟨Z2787,(R (R Z7203 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z288 72),(R Z4516 u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨Z2237,(R (R Z6452 u24 24) u88 88),Z2237,Z2237⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7503 u24 24) u88 88),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z513,(R (R Z4707 u63 63) u127 127),Z513,Z513⟩,⟨(R u29 Z1509 29),Z5602,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6755,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3427,(R (R Z7661 u24 24) u88 88),Z3427,Z3427⟩⟩,⟨⟨Z714,Z5025,Z714,Z714⟩,⟨Z1824,Z5745,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6865,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,Z7783,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4170,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R Z5212 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R (R Z7235 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z334 72),(R Z4556 u100 100),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1410 91),(R Z5468 u100 100),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R Z2267 u60 60),(R (R Z6484 u24 24) u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3098 124),Z7525,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z560,Z4916,Z560,Z560⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5621,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6800,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3467,Z7689,Z3467,Z3467⟩⟩,⟨⟨(R u80 Z816 80),Z5052,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1844,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1844,Z1844⟩,⟨(R u113 Z2612 113),Z6957,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3760,Z7833,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4314,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,Z5242,Z1200,Z1200⟩,⟨Z2170,Z6152,Z2170,Z2170⟩,⟨(R u49 Z2895 49),Z7273,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4603,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),Z5499,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z6552,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3206 u128 128),(R (R Z7571 u24 24) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4965 u63 63) u127 127),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,Z7713,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z894 20),Z5104,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1948,(R (R Z5810 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z7039,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z997 20),(R Z5148 u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1996,(R (R Z5849 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2773,Z7145,Z2773,Z2773⟩⟩,⟨⟨Z264,(R Z4430 u100 100),Z264,Z264⟩,⟨Z1330,(R (R Z5297 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2210,Z6272,Z2210,Z2210⟩,⟨Z2979,Z7363,Z2979,Z2979⟩⟩,⟨⟨Z501,(R (R Z4671 u63 63) u127 127),Z501,Z501⟩,⟨(R u93 Z1497 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z6676,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,(R (R Z7646 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5006,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1788,(R Z5728 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z6849,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3654,Z7760,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4118 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5173,Z1114,Z1114⟩,⟨Z2070,(R (R Z5984 u24 24) u88 88),Z2070,Z2070⟩,⟨Z2820,Z7208,Z2820,Z2820⟩⟩,⟨⟨Z292,Z4526,Z292,Z292⟩,⟨Z1359,(R (R Z5442 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2241,(R (R Z6460 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z7507 u24 24) u88 88),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4719 u63 63) u127 127),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1530 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6761,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3437,(R (R Z7667 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z747 u16 16),(R Z5032 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1828,(R (R Z5753 u100 100) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6871,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3716,Z7797,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4187 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,Z5220,Z1148,Z1148⟩,⟨Z2144,Z6058,Z2144,Z2144⟩,⟨(R u64 Z2854 64),Z7241,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4560 u100 100) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u20 Z1424 20),Z5474,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2274 124),Z6500,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3102 124),Z7532,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z569,Z4932,Z569,Z569⟩,⟨(R u93 Z1593 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2457 u16 16),Z6807,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3528,Z7694,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5067,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u109 Z1906 109),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3764⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5261,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2176,Z6184,Z2176,Z2176⟩,⟨(R u113 Z2939 113),Z7314,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4619 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6572,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3278 64),Z7590,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u80 Z598 80),Z4972,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨Z1734,(R Z5710 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6829,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3615,Z7734,Z3615,Z3615⟩⟩,⟨⟨Z926,(R (R Z5114 u63 63) u127 127),Z926,Z926⟩,⟨Z1956,(R Z5819 u103 103),Z1956,Z1956⟩,⟨Z2734,(R (R Z7083 u24 24) u88 88),Z2734,Z2734⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4080,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1004 20),(R Z5153 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2030,Z5858,Z2030,Z2030⟩,⟨Z2777,Z7174,Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),Z4449,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1344,Z5305,Z1344,Z1344⟩,⟨Z2220,(R (R Z6404 u24 24) u88 88),Z2220,Z2220⟩,⟨(R u124 Z2986 124),Z7372,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z505,Z4688,Z505,Z505⟩,⟨(R u29 Z1501 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6725,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,(R (R Z7652 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z671,(R (R Z5011 u63 63) u127 127),Z671,Z671⟩,⟨(R (R Z1814 u100 100) u103 103),Z5734,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),Z6856,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3674,Z7772,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4138,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),Z5179,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5996,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7220,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z315,Z4534,Z315,Z315⟩,⟨(R u91 Z1400 91),Z5458,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2246,(R (R Z6468 u24 24) u88 88),Z2246,Z2246⟩,⟨(R u91 Z3041 91),Z7512,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4731 u63 63) u127 127),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1534 93),(R Z5611 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),Z6770,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3455,(R (R Z7673 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5040,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1832,(R Z5757 u100 100),Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z6909,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3729,Z7804,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4214 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z5231,Z1187,Z1187⟩,⟨Z2157,(R (R Z6122 u24 24) u88 88),Z2157,Z2157⟩,⟨Z2872,Z7251,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z386 72),(R Z4576 u100 100),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1440 91),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2281,Z6534,Z2281,Z2281⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7547,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z579,(R Z4956 u100 100),Z579,Z579⟩,⟨(R (R Z1654 u88 88) u128 128),Z5636,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2476 80),Z6813,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3563,Z7700,Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5072 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1931,(R Z5792 u103 103),Z1931,Z1931⟩,⟨(R Z2649 u60 60),(R (R Z6977 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3774⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4350,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5267 u63 63) u127 127),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2182,Z6200,Z2182,Z2182⟩,⟨Z2956,(R (R Z7335 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨Z471,(R Z4644 u103 103),Z471,Z471⟩,⟨(R u93 Z1485 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6584,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R (R Z3285 u60 60) u63 63) 64),Z7613,(R u64 (R (R Z3285 u60 60) u63 63) 64),(R u64 (R (R Z3285 u60 60) u63 63) 64)⟩⟩,⟨⟨(R u80 Z602 80),Z4980,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1755,(R Z5715 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6833,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,Z7739,Z3620,Z3620⟩⟩,⟨⟨(R Z931 u84 84),Z5121,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1963,(R Z5830 u103 103),Z1963,Z1963⟩,⟨Z2748,Z7089,Z2748,Z2748⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28771 ok28771)
