import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s37789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 1153049061915164752) (lf 57349)) (node (lf 119309428007061) (lf 900815593925050414) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543129) (lf 7895981169550786134046) (lf 4362543129) (lf 4362543129)) (node (lf 53332287234073) (lf 1107994370387132486) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 11208417415) (lf 3178833) (lf 11208417415) (lf 11208417415)) (node (lf 56628540153895) (lf 6420151563962208682000) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 129751768203276) (lf 1990891) (lf 1990891))) (node (node (lf 11611119757) (lf 878307490117713936) (lf 11611119757) (lf 11611119757)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 8265105220901695832128) (lf 57729796874249) (lf 57729796874249)) (node (lf 200118431989860) (lf 127554355527716) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 99516339626131) (lf 131951864864796) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 8265105198911463276568) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 738675561106538518) (lf 16174948497) (lf 16174948497)) (node (lf 1112522164304265398) (lf 9002758795676143108132) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (node (lf 10478020865789331144716) (lf 1008905283517022260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495894168) (lf 7379517371482252951582) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761883) (lf 76974940848136) (lf 761883) (lf 761883))) (node (node (lf 92918464454791) (lf 3490145) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 7895909104260166680592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 8265105209906579554348) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 134149948997646) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938927759) (lf 756694357796782104) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674276) (lf 7379400274593406222360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595131529) (lf 1044920334828765192) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941677) (lf 107764488110136) (lf 1941677) (lf 1941677))) (node (node (lf 47830433718291) (lf 900827138461597726) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702859460757) (lf 8264898035527627112476) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564352197) (lf 15838961772) (lf 14564352197) (lf 14564352197)) (node (lf 17248985325) (lf 9076689887159191650340) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459926) (lf 1008913531129298998) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466523) (lf 7084324435803647606824) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 8707601867903835865096) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046766629) (lf 7084306408210998558736) (lf 7046766629) (lf 7046766629)) (node (lf 1876165) (lf 1080969475362652206) (lf 1876165) (lf 1876165)) (node (lf 7986798663) (lf 101165002326036) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898505) (lf 1008895936929988632) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 13960249484) (lf 1062934733606715404) (lf 13960249484) (lf 13960249484)) (node (lf 141303419363537) (lf 114362497499206) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782161559) (lf 819747502097350696) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104703966975552176150) (lf 1080959578549895196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 828753601303609382) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 7969876246530466807864) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 963880277192015939) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548469) (lf 8264961092519480180776) (lf 1548469) (lf 1548469)) (node (lf 123709958062288) (lf 1153035862943596552) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9887652990688889487364) (lf 878285499884830736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 128104447385737) (lf 7379481334988652527632) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 8265105214304626065460) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 6789140491931134230550) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114358941221000) (lf 819744752848519196) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362412049) (lf 6715425574329711493144) (lf 4362412049) (lf 4362412049)) (node (lf 130856783577230) (lf 1071941932995690510) (lf 130856783577230) (lf 130856783577230)) (node (lf 7852564533) (lf 135254426697816) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759301641) (lf 864785690951942188) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 8265042150715703230492) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1098979474550980664) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3375389) (lf 548871) (lf 548871)) (node (lf 972878684850667668) (lf 1008901980485607470) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974313) (lf 6715398556030482104350) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564384969) (lf 1071971070926241872) (lf 14564384969) (lf 14564384969))) (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 7379382255796850196496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 1080962878158569516) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 7969732107153134878732) (lf 1990819) (lf 1990819))) (node (node (lf 25840603766799) (lf 963877532305375248) (lf 25840603766799) (lf 25840603766799)) (node (lf 3020251149) (lf 8265042144118633463824) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147973) (lf 1080981571735568456) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941739) (lf 135250937036836) (lf 1941739) (lf 1941739))) (node (node (lf 99516339658901) (lf 783715955963707422) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 6420178592157042720796) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206673) (lf 936833944711200790) (lf 15101206673) (lf 15101206673)) (node (lf 7986815065) (lf 8560118002699601379364) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 86321998758028) (lf 131954483036212) (lf 86321998758028) (lf 86321998758028)) (node (lf 516147) (lf 7379562407478526738462) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 7305586267904576503816) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 1384489) (lf 6346391609265000529936) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 6789140487533087719438) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 810737553325326360) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 698136016963354636) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192090799) (lf 127555697705016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650327059) (lf 1008895937332641822) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 6715389547731715719196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14161584277) (lf 2097307) (lf 14161584277) (lf 14161584277)) (node (lf 17181868220) (lf 9002983975657512042532) (lf 17181868220) (lf 17181868220)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 900825483422752832) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 1080958479843557416) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 1153022668803866632) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399556) (lf 3424633) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825541129) (lf 1080956279209656336) (lf 3825541129) (lf 3825541129)) (node (lf 12027736542807803314182) (lf 1080981569990737966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 118757188632596) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957261) (lf 131954482806808) (lf 5435957261) (lf 5435957261)) (node (lf 1071961176664260750) (lf 6715389545532692463640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14966988999) (lf 140747891376140) (lf 14966988999) (lf 14966988999)) (node (lf 141303419314385) (lf 135253218738246) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118208171532423) (lf 900827139132686376) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 972868789379727398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 7969930289725995352120) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 1008923975214694486) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 1080969474959999016) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 78074720927756) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 756694357259911184) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044928033423917192) (lf 6715425569931664982032) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453641) (lf 7896071254737473241142) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 8560027923010472411158) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161207443) (lf 864776894858919964) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8264952076524132401176) (lf 3691421747) (lf 3691421747)) (node (lf 184723389874192) (lf 698140415546802196) (lf 184723389874192) (lf 184723389874192)) (node (lf 2007269) (lf 17181769832) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 963864889196724268) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 1080987066340999196) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 936856485035114564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 8781623064364780814404) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 131953072824366) (lf 1269787) (lf 1269787)) (node (lf 101717107875993) (lf 1080959578684112926) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441666201) (lf 1071975468972752984) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218610196615) (lf 5829873768000938803216) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197744825) (lf 8264961094718503436332) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 6051198666989325418510) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961448974183116652550) (lf 131952335257616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7315234829) (lf 1080987065535692816) (lf 7315234829) (lf 7315234829)) (node (lf 114912455614601) (lf 698139315229851656) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177957) (lf 108862791794726) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147957909) (lf 878300893987373086) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 7379409283991684235292) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353681) (lf 11007123492) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852597305) (lf 8707745998485074772004) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 878307492667850806) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 7896107270340352737310) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911))) (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825541159) (lf 7084261372214724771856) (lf 3825541159) (lf 3825541159)) (node (lf 1459221259681833026) (lf 7084369475098456277038) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15369543845) (lf 8560027918612425900046) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745222791) (lf 864780748853870616) (lf 11745222791) (lf 11745222791)) (node (lf 7449468943) (lf 7895918115857467949080) (lf 7449468943) (lf 7449468943)) (node (lf 8560262138234951729288) (lf 738675560435449868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943791) (lf 135252279214136) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 131952335372318) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 16443449493) (lf 891802896575283236) (lf 16443449493) (lf 16443449493)) (node (lf 210014640652350) (lf 1153056755543883812) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 963875879145463872) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 8264925063722461151272) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 8560172030501967134728) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335525) (lf 7084324422609508073488) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 8264961099116549947444) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 17181081620) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059469) (lf 756694358065217564) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362461229) (lf 8264916047727113371672) (lf 4362461229) (lf 4362461229)) (node (lf 16040730767) (lf 738675560569667598) (lf 16040730767) (lf 16040730767)) (node (lf 1153054011731804368) (lf 129756331606096) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7896026205551489900690) (lf 131952670957608) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 7896026204447548293148) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 1107976778201088038) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 9076770962947600744504) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 131955758227542) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 532543) (lf 1080981569588084776) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 90169349013516) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 878296495001272336) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 8264952072126085890064) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 8265042165009354391606) (lf 48933703852101) (lf 48933703852101)) (node (lf 1049465172316979368) (lf 9076545764274534137878) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004465171) (lf 900827138327379996) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308936883) (lf 8264961083723387158552) (lf 16308936883) (lf 16308936883)) (node (lf 1843409) (lf 828747553519894548) (lf 1843409) (lf 1843409)) (node (lf 974935) (lf 17181818990) (lf 974935) (lf 974935))) (node (node (lf 10330573028832560988168) (lf 1008913530458210348) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 7895963155152276619294) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 1098986071620747332) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 8560262136579375169606) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 1302683) (lf 864790088998453300) (lf 1302683) (lf 1302683)) (node (lf 106115288604825) (lf 7896017198347805163550) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622395033) (lf 140753058881640) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 6641530507245635469328) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 1080969475228434476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 101164599672846) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 878287699444989976) (lf 9731956875) (lf 9731956875)) (node (lf 103915460010125) (lf 6420169582758764707864) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 828747552714588168) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177901) (lf 130853024677926) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925125) (lf 878307491057238046) (lf 12147925125) (lf 12147925125)) (node (lf 134702859493557) (lf 6641584557038233780252) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728659) (lf 13288824902) (lf 1728659) (lf 1728659)) (node (lf 1693418338862825528) (lf 7969885242734605287460) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777367054) (lf 963870381587324982) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564851) (lf 1080987066475216926) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 127552476479496) (lf 778327) (lf 778327))) (node (node (lf 110511187435657) (lf 3162479) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 1080950781651435536) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459221259480481796) (lf 1080963977804431406) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 9076626824669780443150) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 900803493190197272) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 6641584554839210524696) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027366541) (lf 891797947766325260) (lf 14027366541) (lf 14027366541)) (node (lf 141303419363565) (lf 118760409858116) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985504407) (lf 878296496611885096) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258007) (lf 7084333436405832597532) (lf 65424633258007) (lf 65424633258007)) (node (lf 134154915823764) (lf 1071946881670430756) (lf 134154915823764) (lf 134154915823764)) (node (lf 17248952545) (lf 7969876236634862157862) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 1008913531800387648) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 8264952085320225423400) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 8560181037701221892104) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 24740957888523) (lf 3441023) (lf 24740957888523) (lf 24740957888523)) (node (lf 128105521160359) (lf 1080958478232944656) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486466154191170060422) (lf 8265006135112823734324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 101165136543766) (lf 15503777959) (lf 15503777959))) (node (node (lf 936828446616682632) (lf 783715955829489692) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362461201) (lf 7379481339386699038744) (lf 4362461201) (lf 4362461201)) (node (lf 16040845455) (lf 936833944174329870) (lf 16040845455) (lf 16040845455)) (node (lf 16577880275) (lf 127557845188696) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 810742501865848876) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7896071240443822080028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653084887) (lf 936849887965347896) (lf 135804653084887) (lf 135804653084887)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 5756068777307456864272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 7084333445201925619756) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 108861046964236) (lf 1876131) (lf 1876131))) (node (node (lf 11611021453) (lf 878300893047848976) (lf 11611021453) (lf 11611021453)) (node (lf 11745468587) (lf 7896026197850478526480) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 1080987068085829686) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182836929063844724740) (lf 1008895937198424092) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8929043885775664726162) (lf 8265006119719660945432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948553) (lf 972862741596012564) (lf 16174948553) (lf 16174948553)) (node (lf 135805189939383) (lf 7231871364596804927524) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462601) (lf 878300895061114926) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638497305) (lf 6641602572536254922782) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973401673) (lf 972886381565771846) (lf 5973401673) (lf 5973401673)) (node (lf 3277077) (lf 8707836094666878156880) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 1153049062452035672) (lf 90117)) (node (lf 119309428007049) (lf 963865988708352046) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 8264916051025648255006) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 140750777180230) (lf 6510288921) (lf 6510288921))) (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (node (lf 56628540203047) (lf 6641512492847125954576) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575583) (lf 7379508371979579588652) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 134149814779916) (lf 1925315) (lf 1925315))) (node (node (lf 6346382602072256233604) (lf 900809545336029200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 8265006115321614434320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1080981571198697536) (lf 57730333745161) (lf 57730333745161)) (node (lf 1639370194860933164) (lf 129753378816036) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10537312403) (lf 131954482839580) (lf 10537312403) (lf 10537312403)) (node (lf 31339638464533) (lf 1080981568514342936) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 747682760361295894) (lf 16174948553) (lf 16174948553)) (node (lf 135805122822326) (lf 9076545771971115532324) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 10478164998020038606868) (lf 1008905279020490804) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845361676440) (lf 7896026205547059920926) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778267) (lf 78074452492296) (lf 778267) (lf 778267))) (node (node (lf 110510650499207) (lf 3514795) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486285992611741450374) (lf 8264843985735028801552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 1080981569856520236) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 135249460641806) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671497359) (lf 774708756306296856) (lf 10671497359) (lf 10671497359)) (node (lf 1062944631225090188) (lf 7895909108658213191704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668971721) (lf 1071941932593037320) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 108863999754296) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 963859941058854942) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 1080956280014962716) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443449555) (lf 15973179502) (lf 16443449555) (lf 16443449555)) (node (lf 16443613373) (lf 1153030367264423972) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459918) (lf 131953610481718) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 7379472340983537303592) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 7305658325498614562824) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 7379454313390888255504) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613957) (lf 7896107279136445759534) (lf 1613957) (lf 1613957)) (node (lf 7986798631) (lf 107762072190996) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957263) (lf 1008889885857701912) (lf 5435957263) (lf 5435957263)) (node (lf 855780147877691534) (lf 1080956279746527256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15839395980) (lf 1071941932861472780) (lf 15839395980) (lf 15839395980)) (node (lf 141303419347177) (lf 118760544075846) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615985488019) (lf 864783498371137576) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 6715425576528734748700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 882796796832153638) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 1153029269094957112) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 963880284506996808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 1080963977401778216) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 8560262102494514708488) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 86321394720907) (lf 734172510832263184) (lf 86321394720907) (lf 86321394720907)) (node (lf 128105521160329) (lf 7895990169053459496976) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 1080981570393391156) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 7231862349700968775702) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1543675923) (lf 819740898585133084) (lf 1543675923) (lf 1543675923)) (node (lf 1369119578441187344) (lf 7084360455804573614104) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 130856783495310) (lf 1098963530759962638) (lf 130856783495310) (lf 130856783495310)) (node (lf 2007283) (lf 17181638744) (lf 2007283) (lf 2007283))) (node (node (lf 48929945346057) (lf 878307491996762156) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 1080973872201269276) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 1107986671322202139) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 1153035866970128452) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 155659) (lf 155659)) (node (lf 7969822186296669536392) (lf 1008913530592428078) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107974297) (lf 7084333437505344225310) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 1098992668690514000) (lf 14564384921) (lf 14564384921))) (node (node (lf 40133315338247) (lf 3424599) (lf 40133315338247) (lf 40133315338247)) (node (lf 88859811120682653817520134) (lf 7895891089861657165840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 864796144030826654) (lf 7084369473998944649260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8929278100447367282850) (lf 8560027917512914272268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 1008885487811190800) (lf 25840603750411) (lf 25840603750411)) (node (lf 7315234859) (lf 1080973871395962896) (lf 7315234859) (lf 7315234859)) (node (lf 110514274869385) (lf 1080987070233313366) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 17181212708) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537345173) (lf 878297595452440606) (lf 10537345173) (lf 10537345173)) (node (lf 93089501971846011145191444) (lf 6641539521041959993372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948497) (lf 972862741730230294) (lf 16174948497) (lf 16174948497)) (node (lf 7986815033) (lf 9076626836764408348708) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 103364630364308) (lf 864791188308672547) (lf 103364630364308) (lf 103364630364308)) (node (lf 516123) (lf 7896071241543333707806) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 90169080578056) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3211625) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751782949) (lf 6420178585559972954128) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 7896017207143898185774) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 7231862345302922264590) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 878300893584719896) (lf 11745222795) (lf 11745222795)) (node (lf 7449468971) (lf 6715326495137909162008) (lf 7449468971) (lf 7449468971)) (node (lf 8560262142083443769540) (lf 698139315498287116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194343) (lf 129754720993336) (lf 16175194343) (lf 16175194343))) (node (node (lf 30238650327047) (lf 1008893184392585246) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002839869819446395028) (lf 7084324429206577840156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400341) (lf 747687708499165220) (lf 16443400341) (lf 16443400341)) (node (lf 17181802684) (lf 9076770951952484466724) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 11074084997) (lf 11074084997)) (node (lf 352291) (lf 900827140743299136) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 6715398561528040243240) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 7305793433487435923464) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 7046897705) (lf 6420241635954756255760) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1080987067548958766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957257) (lf 734173611149213724) (lf 5435957257) (lf 5435957257)) (node (lf 1071961176664227982) (lf 7084324427007554584600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730823) (lf 698139315632504846) (lf 16040730823) (lf 16040730823)) (node (lf 1153054011731837160) (lf 17181491270) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782210711) (lf 963877533915988008) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 8264952078723155656732) (lf 135802102669479) (lf 135802102669479)) (node (lf 103366625961301253300994070) (lf 1044926383417786406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3326211) (lf 9076734934150581715000) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063557) (lf 1008923970718318659) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 7896107275837910876200) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 81373255860236) (lf 876645) (lf 876645))) (node (node (lf 10537246859) (lf 878294295977984016) (lf 10537246859) (lf 10537246859)) (node (lf 8560118005452542083208) (lf 7084360451406527102992) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 8265006136212335362102) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 8781388851895389683734) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 1080962876816392216) (lf 7717953587) (lf 7717953587)) (node (lf 184724396580880) (lf 10403086356) (lf 184724396580880) (lf 184724396580880)) (node (lf 16443547829) (lf 135255768875116) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846101) (lf 963877534184423468) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 6346436652957855711262) (lf 4362543159) (lf 4362543159)) (node (lf 9076770979996205891734) (lf 972885282054144068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 1153040265016705092) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 237595) (lf 131954482987054) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 6715425577628246376478) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272265) (lf 1071984265065775208) (lf 15101272265) (lf 15101272265))) (node (node (lf 79790579942186610048679940) (lf 3440987) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 6198808649475800924176) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197728441) (lf 1080963977670213676) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 6051207674188580175886) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448981879765196806) (lf 131954482741264) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 59926403915789) (lf 5829873772398985314328) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 10402988040) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057823917) (lf 114360350015526) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 819744752982736926) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 7895918118056491204636) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 11141341222) (lf 1728595) (lf 1728595)) (node (lf 7852466233) (lf 9002893903664964468772) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 10551960965571011592206) (lf 900819991971561526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 1080973872335487006) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 108860778528776) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187370117) (lf 3195245) (lf 110511187370117) (lf 110511187370117)) (node (lf 2751782921) (lf 7379409277394614468624) (lf 2751782921) (lf 2751782921)) (node (lf 1459205866317692932) (lf 7379517380278345973806) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455))) (node (node (lf 11745353871) (lf 864774695835664408) (lf 11745353871) (lf 11745353871)) (node (lf 61026049810471) (lf 8264852997332330070040) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 747682759690207244) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911023) (lf 17181376568) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 131951999082526) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 1080958479038251036) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443285653) (lf 972867689868099620) (lf 16443285653) (lf 16443285653)) (node (lf 210014640521278) (lf 7969822193439333613606) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 963877535526600768) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 1080959579355201576) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 1153029265873731592) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 92919941079177) (lf 7379472327789397770256) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 1080963978207084596) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 7305649324896429572116) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 878294296783290396) (lf 114908697059465) (lf 114908697059465)) (node (lf 3154485265) (lf 1080958478769815576) (lf 3154485265) (lf 3154485265)) (node (lf 16040845511) (lf 747682759824424974) (lf 16040845511) (lf 16040845511)) (node (lf 1153054011597586640) (lf 130855843250256) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7896026202252887867526) (lf 131954482937896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 140748629696550) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 1153049060304551992) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 131956429054048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 1080987067146305576) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349))) (node (node (lf 9731940485) (lf 783715955024183312) (lf 9731940485) (lf 9731940485)) (node (lf 3154485291) (lf 1080962876279521296) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 1080973873946099766) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110232232) (lf 9076626829067826954262) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 15944596496389) (lf 963859940924637212) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282388627) (lf 1080963976328036376) (lf 12282388627) (lf 12282388627)) (node (lf 1974481) (lf 882790749048438804) (lf 1974481) (lf 1974481)) (node (lf 974903) (lf 135256305746036) (lf 974903) (lf 974903))) (node (node (lf 10330573028832560971784) (lf 131952939393068) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 8264898036627138740254) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 1107993270875504708) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457297) (lf 1153040265150922822) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 1269907) (lf 878307492533633076) (lf 1269907) (lf 1269907)) (node (lf 864792845495992488) (lf 8264952079822667284510) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627905540248) (lf 1099009161364930670) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760605869320014209030) (lf 3375457) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875364007) (lf 6715317483540607893520) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922748) (lf 7896107278036934131756) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 108861181181966) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365063) (lf 734173610880778264) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884133) (lf 6641530511643681980440) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 882790748243132424) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 134151559610406) (lf 1941733) (lf 1941733))) (node (node (lf 6641530511650192507012) (lf 900806791724818462) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 7084306414808068325404) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 13959913552) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338862694456) (lf 8560181053094384680996) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 963877534855512118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 6420241649148895789096) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 130851011411976) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261177481) (lf 3244399) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241161) (lf 6346436645261274316816) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646789) (lf 7379562416274619760686) (lf 1646789) (lf 1646789)) (node (lf 7047274535) (lf 9076734911060837531662) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973581) (lf 900827138058944536) (lf 1140973581) (lf 1140973581)) (node (lf 131403384971431) (lf 7084306412609045069848) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906513037) (lf 936833944040112140) (lf 15906513037) (lf 15906513037)) (node (lf 132507192107217) (lf 127556503011396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171548823) (lf 783718705078321192) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 7379481341585722294300) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154513055892) (lf 1098968479434702884) (lf 134154513055892) (lf 134154513055892)) (node (lf 17248952513) (lf 7969930279830390702118) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 131954281570368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581245) (lf 1080962877890134056) (lf 1581245) (lf 1581245)) (node (lf 141302345490649) (lf 1153030365385375752) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104447402121) (lf 6641611572038928285712) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 1080969475765305396) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 108861718052886) (lf 1908841) (lf 1908841))) (node (node (lf 936828446616682632) (lf 783712101566103580) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362444841) (lf 7895990173451506008088) (lf 4362444841) (lf 4362444841)) (node (lf 130856783577286) (lf 972862741193359374) (lf 130856783577286) (lf 130856783577286)) (node (lf 1108019665060905138) (lf 129756868477016) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13745439023113) (lf 878300894926897196) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8265006121918684200988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881943) (lf 972878684984377400) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 8560181070686570725444) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 5829855753602429288464) (lf 1368103) (lf 1368103)) (node (lf 516143) (lf 7895990184446622285868) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 114358605185036) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 819744752043212816) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234443) (lf 8264961079325340647440) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 7896107289032050409536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 108862657576996) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 1008892084880957468) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 1080969473886257176) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 1044920335634071572) (lf 14027399313) (lf 14027399313)) (node (lf 135805928259798) (lf 7305658340891777351716) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280507017) (lf 819750793317302307) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639465) (lf 6715389548831227346974) (lf 3825639465) (lf 3825639465)) (node (lf 48934106505241) (lf 1044943975603830854) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162391) (lf 8781623070961850581072) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3473689) (lf 1153051261475323992) (lf 90119)) (node (lf 828746454143238280) (lf 963877534318641198) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94298575369917379513745432) (lf 1080958479172468766) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973286937) (lf 972891879123910736) (lf 5973286937) (lf 5973286937))) (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 6715299469142098378768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292335) (lf 7896017206044386557996) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 135249326424076) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 1080969473349386256) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 1080987068756918336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177963) (lf 130852890460196) (lf 16175177963) (lf 16175177963))) (node (node (lf 12147925139) (lf 756694358199435294) (lf 12147925139) (lf 12147925139)) (node (lf 64325255864357) (lf 1080987066072563736) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 882790749182656534) (lf 14027399313) (lf 14027399313)) (node (lf 7986913385) (lf 7305739405685070168100) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606860) (lf 1008913530995081268) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 8264961087021922041886) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 81372987424776) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 1080949682139791376) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 1080987067414741036) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 17181032462) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745239183) (lf 783715955561054232) (lf 11745239183) (lf 11745239183)) (node (lf 1062952877763674252) (lf 8264843990133075312664) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013001) (lf 1098963530357309448) (lf 119311039013001) (lf 119311039013001)) (node (lf 1648378493627318318) (lf 114361557975096) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47830836387863) (lf 963857187447791646) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 6420241642551826022428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564352149) (lf 16375832692) (lf 14564352149) (lf 14564352149)) (node (lf 17181868268) (lf 8560262117887677497380) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 131954483052598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295240175770) (lf 7895981175048344272936) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827031) (lf 9076545756577952743432) (lf 1827031) (lf 1827031))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 7895963147455695224848) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 1080973873409228846) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 108861583835156) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140957193) (lf 1008913529116033048) (lf 1140957193) (lf 1140957193)) (node (lf 1071961176664260774) (lf 6420241640352802766872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15839297676) (lf 1098963530625744908) (lf 15839297676) (lf 15839297676)) (node (lf 132507057856721) (lf 127556637229126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532435) (lf 900812289282998307) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 7084360458003596869660) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 891803996086911014) (lf 65426915254295) (lf 65426915254295)) (node (lf 3195139) (lf 9076689898154307928120) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 99517413531813) (lf 1008916280780783688) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548461) (lf 7896071247040891846696) (lf 1548461) (lf 1548461)) (node (lf 140752589668560) (lf 1153040260990173192) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95117487743115) (lf 702640711203520528) (lf 95117487743115) (lf 95117487743115)) (node (lf 828755251310133384) (lf 8264925050528321617936) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933703852103) (lf 1080987067951611956) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608430249) (lf 7305649325995941199894) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474180055056) (lf 7379508360984463310872) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1712209) (lf 1107970730014720014) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 130857453863016) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846103) (lf 900814494413422636) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 8265105201110486532124) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 140749837656120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 8560262135479863541828) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3440925) (lf 548875) (lf 548875)) (node (lf 972878684850667656) (lf 131953072652323) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719529) (lf 7895990176750040891422) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 1107999867945271376) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 22541666230281) (lf 3490135) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 8264825971336519286800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 7379517379178834346028) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1153056753933271052) (lf 7315726437) (lf 7315726437))) (node (node (lf 81604190059559036492267526) (lf 1008913528579162128) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3020201997) (lf 8265105194513416765456) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013063) (lf 698134917183275016) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726061) (lf 101166210285606) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190661) (lf 810737553727979550) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 6715326497336932417564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085524113) (lf 1044920335768289302) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986683961) (lf 7305793448880598712356) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 103364630364300) (lf 864791194952532022) (lf 103364630364300) (lf 103364630364300)) (node (lf 417835) (lf 8265006123018195828766) (lf 417835) (lf 417835)) (node (lf 14899888282) (lf 91268592222216) (lf 14899888282) (lf 14899888282))) (node (node (lf 92918464454789) (lf 3309929) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833174565) (lf 6641539514444890226704) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 8264952088618760306734) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 7305649321597894688782) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 819744752580083736) (lf 96217938911367) (lf 96217938911367)) (node (lf 3154436111) (lf 7084261376612771282968) (lf 3154436111) (lf 3154436111)) (node (lf 7969930299079227113608) (lf 698140415009931276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192058031) (lf 130854232637496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 1008913529518686238) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 7379472334386467536924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449541) (lf 828752501791981604) (lf 16443449541) (lf 16443449541)) (node (lf 16376496316) (lf 1153040262869221412) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 963875879145439267) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 7379481348182792060968) (lf 4362575901) (lf 4362575901)) (node (lf 53332555800657) (lf 7674728314962298044424) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 7046766601) (lf 6641602564839673528336) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504384708614) (lf 7084369478396991160372) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 711654507528044572) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8781505959233624260750) (lf 7379472332187444281368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027382927) (lf 698140415144149006) (lf 14027382927) (lf 14027382927)) (node (lf 1085498367919587536) (lf 118761215164496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6715326495144419672198) (lf 1008898681950724136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 1080962877084827676) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 1071947981182058534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 1153035866164822072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 1008923977362178134) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 1080973873006575656) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 7231790286609372577804) (lf 843843) (lf 843843))) (node (node (lf 11610988683) (lf 774708755769425936) (lf 11610988683) (lf 11610988683)) (node (lf 1044936279962468488) (lf 7379508356586416799760) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964745) (lf 1080969475899523126) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461608) (lf 9076536757075279380502) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1220629) (lf 900809546141335580) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7084369463003828371480) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791027728) (lf 738675560972320788) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007221) (lf 17181802604) (lf 2007221) (lf 2007221))) (node (node (lf 48932092846089) (lf 1008900885470511148) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772715033) (lf 7084306415907579953182) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002144061472918) (lf 1044942876092203076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 7969930297422576746566) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 253979) (lf 878301994975412276) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 7084360459103108497438) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 1099005862830047336) (lf 15101272217) (lf 15101272217))) (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 6346382602065745772560) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 7896071249239915102252) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 90169483231246) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 734172511369134104) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125925) (lf 6198808653873847435288) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 738675560167014408) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974509) (lf 118758396592166) (lf 1974509) (lf 1974509))) (node (node (lf 10537312389) (lf 864780749256523806) (lf 10537312389) (lf 10537312389)) (node (lf 103916265447589) (lf 8264852999531353325596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761491) (lf 12349300792) (lf 1761491) (lf 1761491)) (node (lf 7047159865) (lf 9076680879959936892964) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 900827140072210486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 8265105202209998159902) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 114358336749576) (lf 794719) (lf 794719))) (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 7046766631) (lf 7895918111459421437968) (lf 7046766631) (lf 7046766631)) (node (lf 11953940559313576148996) (lf 7896026214343152943150) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 9002749776382260445198) (lf 7449944167) (lf 7449944167))) (node (node (lf 6420178585566483398790) (lf 878307490654584856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049810447) (lf 1080950782188306456) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443753096) (lf 828747552983023628) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080995317913796782) (lf 108864805060676) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 131954482855966) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 6641611578635998052380) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154915823812) (lf 1044925283906158628) (lf 134154915823812) (lf 134154915823812)) (node (lf 210014103650366) (lf 8560118003799113007142) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 7084360464600666636328) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 7674737322161552801800) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 765696608578928779) (lf 3383707) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 128104447402149) (lf 7895981161854204739600) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503909063) (lf 7379562419573154644020) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 7969732111551181389844) (lf 16577781959) (lf 16577781959))) (node (node (lf 114908697043081) (lf 774708756574732316) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362461225) (lf 6641611576436974796824) (lf 4362461225) (lf 4362461225)) (node (lf 14966907023) (lf 882790748645785614) (lf 14966907023) (lf 14966907023)) (node (lf 16577896691) (lf 135253889826896) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900678) (lf 783720904101576748) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 1080963976596471836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 882806692436803640) (lf 119311441748119) (lf 119311441748119)) (node (lf 3383707) (lf 1153056756886061112) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 131956428505155) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 6641611587432091074604) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 878297594512916496) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020251147) (lf 7084369458605781860368) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 8265105215404137693238) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992018976014504) (lf 91270471270436) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 29139004497941) (lf 963856087936163868) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 7379562404179991855128) (lf 16308953267) (lf 16308953267)) (node (lf 1712273) (lf 891797948303196180) (lf 1712273) (lf 1712273)) (node (lf 7986667575) (lf 17181884534) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 131954482970668) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 1080956280149180446) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288983) (lf 140750642962500) (lf 6510288983) (lf 6510288983)) (node (lf 3178773) (lf 1153049061244076102) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 900827139937992756) (lf 1269899) (lf 1269899)) (node (lf 864792845495992472) (lf 1080962877219045406) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 1108016360619688046) (lf 778333) (lf 778333))) (node (node (lf 79791760605869320014209028) (lf 3408225) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005338427527) (lf 7084252365015470014480) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922744) (lf 8265042159511796252716) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 114358739402766) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387271) (lf 711652308504789016) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739076749) (lf 6715317487938654404632) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 891797947497889800) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 135251071254566) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 900809546275553310) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7379454319987958022172) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 14496784472) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338057388088) (lf 8707755005684329529380) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (node (lf 855771350710796430) (lf 1008906383028650038) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 6641602578033813061672) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 135249057988616) (lf 778271) (lf 778271))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541157) (lf 6420223621556246741008) (lf 3825541157) (lf 3825541157)) (node (lf 13490495621) (lf 7896071250339426730030) (lf 13490495621) (lf 13490495621)) (node (lf 7449927751) (lf 1153040261392826382) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898509) (lf 963853888912908312) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015105872015) (lf 7379454317788934766616) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906414733) (lf 972862741059141644) (lf 15906414733) (lf 15906414733)) (node (lf 141303419363561) (lf 135253084520516) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615582834823) (lf 810740302842593320) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 7895990175650529263644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134154915709076) (lf 1107975678689460260) (lf 134154915709076) (lf 134154915709076)) (node (lf 17248821441) (lf 1153040263003439142) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 131954280783936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685058221) (lf 7379517376979811090472) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 7969930263337716285448) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716168319113) (lf 6715398548333900709904) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 7896107282434980642868) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 135249997512726) (lf 7047028777) (lf 7047028777))) (node (node (lf 114358941237388) (lf 878297595318222876) (lf 114358941237388) (lf 114358941237388)) (node (lf 3020234769) (lf 8264925054926368129048) (lf 3020234769) (lf 3020234769)) (node (lf 122059750949006) (lf 1044920335231418382) (lf 122059750949006) (lf 122059750949006)) (node (lf 2007157) (lf 130856380121176) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301653) (lf 819749701120606252) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 1080969474154692636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 1044936279022436408) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293449) (lf 1153030369411907652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 6198790635077291409424) (lf 30239724216359) (lf 30239724216359)) (node (lf 516127) (lf 8264925065921484406828) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 118756651761676) (lf 1892547) (lf 1892547))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 10537246853) (lf 10537246853)) (node (lf 15772000427) (lf 1080963975791165456) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 8265042170506912530496) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857723322538) (lf 114360215797796) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 99516071190675) (lf 1008913529384468508) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 7896107267041817853976) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079633) (lf 1071941933398343700) (lf 16175079633) (lf 16175079633)) (node (lf 135805928259766) (lf 7969741127546529169444) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101715094446217) (lf 819750800632234030) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 7084324430306089467934) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 1071965573368102982) (lf 5973401625) (lf 5973401625)) (node (lf 3227927) (lf 9076770976141740277840) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155655) (lf 3490073) (lf 1153052360986968152) (lf 155655)) (node (lf 972861642219094152) (lf 1008901984982138926) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 6641611579735509680158) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272279) (lf 1044949473161969744) (lf 15101272279) (lf 15101272279))) (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 7084234350616960499728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819292319) (lf 8264952087519248678956) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 7674584201973245181964) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204103) (lf 963849490866397200) (lf 17043571204103) (lf 17043571204103)) (node (lf 3020251173) (lf 7896107262643771342864) (lf 3020251173) (lf 3020251173)) (node (lf 119310502125765) (lf 8265105225299742343240) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 134151425392676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657349) (lf 774708756708950046) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 6346391615862070296604) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175079633) (lf 891797948437413910) (lf 16175079633) (lf 16175079633)) (node (lf 7986913369) (lf 7969822192339821985828) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 103914386137229) (lf 131953476263988) (lf 103914386137229) (lf 103914386137229)) (node (lf 499763) (lf 1080963976730689566) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 6124994647185017716744) (lf 1827027) (lf 1827027))) (node (node (lf 110511187370119) (lf 3342691) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 6198817656675055681552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 6715425586424339398702) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 6125057700878335901710) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911371) (lf 783709902542848024) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 1080949682676662296) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 140747891343368) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194347) (lf 118759604551736) (lf 16175194347) (lf 16175194347))) (node (node (lf 47832447000599) (lf 963877533244899358) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 6641602571436743295004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443400389) (lf 16510050422) (lf 16443400389) (lf 16443400389)) (node (lf 140753864851644) (lf 8781623046772594769956) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 303139) (lf 900825489529700416) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 8264916056523206393896) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1153012773199069192) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793767399558) (lf 3375481) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 8264898028930557345808) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 8265105211006091182126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 131952335323160) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071952929991475342) (lf 6641602569237720039448) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 129756332327052) (lf 1107970729880502284) (lf 129756332327052) (lf 129756332327052)) (node (lf 141303419347153) (lf 130855172161606) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 100615985488007) (lf 900812295390167080) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 7379508363183486566428) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 936839992360697894) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 1153030368606601272) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 95119098552453) (lf 131954818703432) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548445) (lf 8265006128515753967656) (lf 1548445) (lf 1548445)) (node (lf 140752589619408) (lf 1153049057083326472) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 9731940491) (lf 878287698908119056) (lf 9731940491) (lf 9731940491)) (node (lf 1044936279962468516) (lf 1080959577744588816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 7379562420672666271798) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 7969732112650693017622) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7896017195049270280216) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 140747891392526) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662517) (lf 135255500439656) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759285257) (lf 900827139401121836) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 1080981568782778396) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 891820488761327684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 8707836088069808390212) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 548883) (lf 548883)) (node (lf 972878684850651272) (lf 131953073610798) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719513) (lf 8264925058224903012382) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 1044953871208480856) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 40133852274697) (lf 3539287) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059377319) (lf 1080947483116503056) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441187619047702584) (lf 7896026213243641315372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 81373390077966) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961376916589078724614) (lf 131951059296272) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7315234853) (lf 1080981567977472016) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 698136016694919176) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177957) (lf 107763280150566) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876933) (lf 810734798842003486) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 7084261378811794538524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178546321) (lf 1071941933532561430) (lf 132505178546321) (lf 132505178546321)) (node (lf 7852597337) (lf 7969876235535350530084) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 864791188510081078) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11584834534455200006170) (lf 1080969474288910366) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321693) (lf 101164197019656) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499205) (lf 3342697) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 6715326490739862650896) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1080962878292787246) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7969732108252646506510) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480967) (lf 819738699561877528) (lf 10671480967) (lf 10671480967)) (node (lf 7449468967) (lf 7379409281792660979736) (lf 7449468967) (lf 7449468967)) (node (lf 8560226109437932765320) (lf 10403020812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194287) (lf 134152767569976) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546404981246148614) (lf 131951998820382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 7895981168451274506268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564237461) (lf 882795697320525860) (lf 14564237461) (lf 14564237461)) (node (lf 210014640652382) (lf 9076843009546522525732) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 963875884313002048) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 7895990182247599030312) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 7969876220142187741192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 6715389541134645952528) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 7379517383576880857140) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 135249863294996) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724190736521) (lf 878288799225069596) (lf 79724190736521) (lf 79724190736521)) (node (lf 3154485289) (lf 7895981166252251250712) (lf 3154485289) (lf 3154485289)) (node (lf 16040845521) (lf 10403037198) (lf 16040845521) (lf 16040845521)) (node (lf 1153054011731837136) (lf 127557308317776) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7895918115861830975622) (lf 1008913530189774888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 7084369465202851627036) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 1098969578946330662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 8781623057767711047736) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 131955757334595) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 8265105207707556298792) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 6051207673089068548108) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720901) (lf 774698305241579536) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962452104) (lf 7896017190651223769104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 7896107283534492270646) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 7305658333195195957270) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 15944596496403) (lf 900805692213452828) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 7896026202248525037592) (lf 12148170899) (lf 12148170899)) (node (lf 1712329) (lf 747682760227078164) (lf 1712329) (lf 1712329)) (node (lf 2023543) (lf 135255903092846) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 1008900880973979692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 7379454321087469649950) (lf 3825655849) (lf 3825655849)) (node (lf 9076798001593970114710) (lf 1071964473856475204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 1153035867104346182) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 864790095440904244) (lf 1286299) (lf 1286299)) (node (lf 101716973658265) (lf 7379508364282998194206) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564270233) (lf 1108013062084804712) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774343) (lf 6420169578360718196752) (lf 127004935774343) (lf 127004935774343)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 91268994875406) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 702645109250031640) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125901) (lf 6346382606463792283672) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 747682759421771784) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177901) (lf 127554489745446) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147990677) (lf 864777994370547742) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447573) (lf 1080950782456741916) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990867) (lf 13154607172) (lf 1990867) (lf 1990867)) (node (lf 1693418338862825560) (lf 1153029267752779812) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 963870386754863158) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 1080981568916996126) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 118756383326216) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001391241) (lf 3309933) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 8264852992934283558928) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940559313576148996) (lf 8264961095818015064110) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 9076536752677232869390) (lf 7986815079) (lf 7986815079))) (node (node (lf 1187857) (lf 900809545872900120) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 6420223625954293252120) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513093) (lf 882790748511567884) (lf 15906513093) (lf 15906513093)) (node (lf 132507192107241) (lf 114362363281476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 774711505823563816) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 6715398554930970476572) (lf 65424767508503) (lf 65424767508503)) (node (lf 118761350267028) (lf 1062939682415673380) (lf 118761350267028) (lf 118761350267028)) (node (lf 1720439936224313406) (lf 9076626837863919976486) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 1008911876090257472) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 7379508369780556333096) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 7969885227341442498568) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 101716168335497) (lf 8264916043329066860560) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430036103) (lf 7896071253637961613364) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 90170020102166) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724123619464) (lf 878296495806578716) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154452497) (lf 7084333434206809341976) (lf 3154452497) (lf 3154452497)) (node (lf 16040648847) (lf 891797947900542990) (lf 16040648847) (lf 16040648847)) (node (lf 16443662547) (lf 17181573200) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 878297596391964716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 891813891691561016) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 7674737355146901635140) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 131956429316192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516151) (lf 6715398563727063498796) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163))) (node (node (lf 10537279629) (lf 810737552788455440) (lf 10537279629) (lf 10537279629)) (node (lf 7181017131) (lf 7379517363785671557136) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 1080981570527608886) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 101166076067876) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 963877533110681628) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308920467) (lf 7896071238244798824472) (lf 16308920467) (lf 16308920467)) (node (lf 15101206729) (lf 936833944576983060) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 6789149506826970382372) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507029) (lf 810743601377476654) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362543157) (lf 6420241643651337650206) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 936857584546742342) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 963869282075697204) (lf 1286173) (lf 1286173)) (node (lf 833265998702641304) (lf 7084369466302363254814) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761939) (lf 140753461534830) (lf 761939) (lf 761939))) (node (node (lf 84122371432583) (lf 3440993) (lf 84122371432583) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 7379400270195359711248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441906360) (lf 1080973873275011116) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 130851414065166) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956871) (lf 878288798956634136) (lf 9731956871) (lf 9731956871)) (node (lf 846771849111306380) (lf 7084252369413516525592) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502109321) (lf 936833943771676680) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 17181229094) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140563) (lf 900806791725080606) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 7895963154052764991516) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 15570526312) (lf 16309182611) (lf 16309182611)) (node (lf 1693417238545760312) (lf 9002902910864219226148) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 999886538786652302) (lf 1008906378532118582) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 6715389554328785485864) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 17180983304) (lf 15101321431) (lf 15101321431))) (node (node (lf 6198790635083801870468) (lf 3309935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751766537) (lf 6641584550441164013584) (lf 2751766537) (lf 2751766537)) (node (lf 13490495621) (lf 8265006131814288850990) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 90169885884436) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973577) (lf 963877532842246168) (lf 1140973577) (lf 1140973577)) (node (lf 131404458746023) (lf 7895963151853741735960) (lf 131404458746023) (lf 131404458746023)) (node (lf 15839396036) (lf 1044920335097200652) (lf 15839396036) (lf 15839396036)) (node (lf 132507192074449) (lf 17181474884) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879239) (lf 878300894658461736) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 140748495478820) (lf 1761367) (lf 1761367)) (node (lf 141303352131776) (lf 1153049059096592422) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 131954483134528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058205) (lf 7896026211044618059816) (lf 12685058205) (lf 12685058205)) (node (lf 141302345441489) (lf 8560226073697495678984) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 80999653353768227677749252) (lf 734170311808974864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128105521160357) (lf 7084333429808762830864) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 8265042163909842763828) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 6125057705276382412822) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114358941237384) (lf 810737553593761820) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362444817) (lf 1080959578281459736) (lf 4362444817) (lf 4362444817)) (node (lf 130855843971214) (lf 1062934733740933134) (lf 130855843971214) (lf 130855843971214)) (node (lf 7852679221) (lf 134154915053656) (lf 7852679221) (lf 7852679221))) (node (node (lf 48929945346069) (lf 864785697394393132) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 7896107269240841109532) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1071957876786708536) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 7969930296323065118788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 13355835527) (lf 13355835527)) (node (lf 30239321546759) (lf 6346364587667236257808) (lf 30239321546759) (lf 30239321546759)) (node (lf 12953575607) (lf 1080959579623637036) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 127552744914956) (lf 1892515) (lf 1892515))) (node (node (lf 11610988677) (lf 864770297789153296) (lf 11610988677) (lf 11610988677)) (node (lf 11745452171) (lf 7379562399781945344016) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 1080973874617188416) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 118758262374436) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 131952335355932) (lf 10268876947) (lf 10268876947)) (node (lf 31339638579221) (lf 1080973871932833816) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206673) (lf 10403102742) (lf 15101206673) (lf 15101206673)) (node (lf 135805928128694) (lf 8560036937906308562980) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 119307280490633) (lf 864786796906020910) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543145) (lf 7379472335485979164702) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 1098987171132375110) (lf 6510288969) (lf 6510288969)) (node (lf 3277079) (lf 1153040265822011472) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p37789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415e82b8878a3171a8c8c5509d89561b24289909ca33b1bdc8cdc6bd0e49466635e84c8a32f0194264516f80ca45ba8cac66921c9464e12882a4a3231b2c284918f8d461bc2887c873220d0276361910e8137026c000809ca31b0cbc392518b8a121baa8c4c3cb0549461e36290e4a30b12848bd5183824a057a8c0c301088945fe2ab815ea1e343c4434517d807245928bdc039096d45e612486c50515428e36690a2a1ff09240f083b321fe026a8bbc32d051145d643c9057051145ce3ef917190ae21ec883516f89461b042e084caa2db16542f7516ba0d621ca2f6c5ed1065415e44c88308f871f0c43346818d9e415c2edc6810e6917562ed85d50c5945a686988a8a2cf0cbc144516589421a6425b45ed90ae21ec26445eb8bd6189c2f651638c16427a8b0c7550d5a1a2a8aec4a100de13842e3915b22ba06ba8afc3bb22993a1e01b80331d0d45763ff8876a2b71b042e384caa2b302643eec8990fb9455e0fd807501890f6e36a807909b10f661ec843907b5455635086f0a177091c85d514d849245328a9c82d0fdb23143f651518bbe13628a7c017002607328a6c6bb00da0a2a45ec1af105e1ffe45e87fea2970b8c29480c6a29315fc85e43af84d606641d5c3af08660eaa8a3c2150c6a11f43d9901f0469451632284cf0bc9450e31f8660a0d3021483451418afa44fe320866483ab146435186ea83a3075400f81d0a27b093c0288270a277100c1ff8b62a27305940cd51378c26198289ac7b90cc944ce3588278a2630f441e682e68b5316a4316512f8df21cd2896c0cf0205090e21b84310c86090a895c129005d44a624283d2a24f1a24017512582ca073a457c857115d448e3e188a884bf091c01e831304bd44860cb83a8a23f033c09a47838c8a18b23bfc77f0cf61e0a81fc219207e18b288ec183201d0a9e12886d7054d446e2409074a233237442ac42f10ca215288bc3bf222b2364424c8cb109141ce2449072a2271df43bd83d10bcd08b610b822c85f7094c17d802ea1cb01948725111a03610640cd510f876a0a2a886c481092921c63eb87c38f8621c4264510b8b2e1d6a884c0210d15441e36284c989461322882c36d0889440e21b8443063d440612886d30d1543fe14590fda05a1f5a87dc5210dd543e6320855ca1ef0b5c3698077054543d603990b8a1e7025c40fc81f21e3233c3ec4839918a20e2877c6df051243b681688a8a1d7233441a50e98b4218b2873d0d31101439625184c921c7025c870c871119a1f5a86fc2f9068543762cb862ca1b701cc2ae50d98a3a1baa86bc6c70dd92326226848e8f9f1f3c46444b5894212d2736c03d008a39b286ac81d21a7233443850d1a1a23c5c1558f00a1a30b0415a8ef4a19f091c12f50cd80ea03022d1c5a30c59432e03990c980f21572863c6c70dd5431612886d30d16008c15250c39b4e36743c48d9ea183128434884f3096942fe3f28820a17b190433047578eae18b285dc3830d26010413050b985f2034c09a50b7a16e052409d8e9ca16f39a40a18e7aa16b1db43d45031890e40c2859c4bb0a8142c610a8475034608d2857c7690ec61a2a3d7c7710f5d42b645088a310c1090610c8240a157173424fd065102d1276127804b0d5e0e7416e82768193127c218849c818f032400980c68f8f15342f347c580221f1c3e250a98ca6429e3da90a5a03a226a401c8cb1005428e12883c905b20a92850c69304bd209e2558826a13f16542f4509d8bba136284dc5a70c59426636a8755079a1e0284bc375088942561b683d4a12711842328278909722f442550918952093c02c802e8fef233c3fb48b9919a22e2847cd610c59423684588aa90db2264436508b919e207a844c7550f01421e1bd841c904f177c28684d88f9b1f3441340d5843a0352842c5710a81420e133802ea0f315342a583488fa7206c32987d31149204e83c8812a1031c8c1a4507f84a20a9a83ec133069141ee231822aa0f3235444d5077832a060c017418f82fe063c017507585f20d22839c649043204cc121507184a21b64153506f90d61f9646287e4a0db116c24d5063842e418a3fcc8bd0ff122d646288b4a0d7233c43450698db20a92443c8d5110d419e405889c911b228c44650658f9e222a82dc21720b5418e22c822ca0c321b444c8824a0bf115c823505d9082232c406505b88ce08b2469c8d311aa20f282cc2f906891bd617c871f04d20c82379c6f30ce21bd282bc6cf0ef941560cc84c30b79414e22b8494a0a3106424a504f882a4062826c3dd087e0d32825c0fd0459412612982550889411e17c8324a08b2c2c1af8c9ea087119439087aca06b11ac81a504190b6202e468880aa07f05a4120503d90b620fe468883e920b12b43164903920a240c017503b872240da81cc36d206f0be422e84448313117c0c4900e8fab1f5444385cca06b0da41df503388220832818c21903720902817c81d205b233441448638fa6218a815c411014a06f4106502982ca00ba813c219048540962ca85b8a0472164810c8d51025407e46d88199146206280ec8d511a5406e209901988aa125280bc8d311aa216280ac2170202404e231822c8fa31f44407501188ce08ae10b818b0455403e10b822aa01b084c317844d0445402e10a863708de08d232bc0bd041d195632b861d0ca9402637e84430c59) (ReplayFast.packedGroup 6 0x48f2920d0e70ad948fe77e90ff05523bdc16b922ca47b03140fc8ef6a477178c91ccf011dfe1e2478452379e0213f477f52359d5e13f475852339efa13f47bf515380d20cb414491530225489e7c38f8b0f123e228bac07522ea03148ab81f5243643642af92250d8e489c377873d1e15489e35185b6a2eb01d41549175244e0b6c86c922ca4630e842da522fa41a3abc90b8f7ca45b3a5477d8ef5245701ac90b51f9a3f242ea913d17500ea3bf490d81fb018204dc91392299d2a3c0477d919f80d61ae48cf52278bc6488e780878b1e11486e77f87951e0145d603a921b03f645d40b29112a2eb01d4911921b03f645d2912c6270ab945d686c855f0d8e4584889816922e9488e77e807507be0b9c910d0ef243f3c042738efaa4370f7c03a8efd2436436490eceff09ca3bea90dc2e721de43fa90cc0e3005d485e85d86c5065a47e290ac643204d484e0889153051143fe87f8f9909ce3e92908c4a901ce00ba907d0bb0d8a0cb415891f990f620cc14451df8e7a1bca8dec2cb05623dfa8d4c6d30545468e8d18f9909ba3e3a8d1c4f109ca3e328cfc4c910ea22148ccc56d0c96186a8bbc38716d545d637588950d4216ea8b0c73d227e186a8adc3b103a1444e0e781d3090e192481350ff89fa13947cd50ef8db2136286cc6cb09b142860ef91a8a0af01c48d150358dae444a3f8c0690fe1235615b90fe91a31aec87748cf8d1a47e2466c6bd22e922f603888bc9197181482b48c580be477a461c06322ed229e2549160914701c48cf48a18946456a44cc0712379225e12390a08f5f18e43d748958d464362111c213044508de10a823684bb091c12e4263848e098a12dc24704b509861238260844b084c112422184260882258c4a1096112ce25084b28973128425c489187c240d211dc215047508d610a823484670854119428d84920a32142c2490509132e25184ca85130924144428784920a1a266c4a30999219627b91fe9037219440d481190ca2042429c8a310a5215e45188a0900f228c40347cb90ae1f2a3efc8570fbd21e644c88788fdf22643f747e791321f9a43fc8c310fd1fce46187f290fb232c43e484191962102428c8d110a11f2646887c8908b23544224885918a22123f1c8cf0fc51f0646687c08cdf229c3374625912e1892429c8950c4921464488624885f214c217484f90a210ba3e4c84f085d00463e480108f831f0400847cb8f9600428bcc06b2331450e3039142a297080c8a5516f80e245e21edc4ab07b544ce276916ea20f093c89950f784a243da12fc69704bd42ee03891069cdb010473642c5858a42ea829c48120a5424e1279092904f020c4135013842e404a0b5c21b02d50c0e12983028547094415142a184a20a82114c217045108be10b822e84f3093c13c4277849e09da139c24f04e509d61278274853f094414f44d9895613621bcc25506f109c61278270847f086411f42458432091211ec2190479178e36a85e2a14702048515071810a41c2906c06b00e23a9a905c43f08760f52904c02f0cfa0a8a903c1b1005d19ae08a802e864f19ac3924323864610d419352058e5e1d32901c4f7096d48060668110a3ff010c25b51fd8336009408150ef856a43ba81cc515095617741ed480f890a40e219dc80f085e228c42942a585ae01dc12890f70da60cec19f82a4872f124c1cb51fb80ee0b5c8c4483390ae20ca8fcc2cb0dbd469e15c91a6854b0a948fbc3c50889468e12486b909460ad419782891066215c43d91a3099547d6367877aa1df092419790eea1db43b436f51f3809a147c8ab515d82c64572854c635215147c68b486dea3df09441e586d7054147b6324855aa31309448c451eb86f605e28b3c4a322cd422636b83cb211145ee250869122f50a2e124828aa34f092435d91a6a2eb09248cc833722e947a609c8096a3cf1ae426451e58cd61b7a834c25120d1478e01a81e901314786095802ea2cf170c26548938492459a25bc4a10d2212da445c5c90c4a222c4658892a0d30f2483451df8d7645da8eec6910d6a1b7a8edc145012d462636b9188915f1f7c45786dea3b322bc3ef51d7a1e202628eac16303be06ba8e5c1fd2395454687e80929183020c8a845a58b4a18b245dc5550c59178e25580830bc613623f8c32d0d8a092425191d311762304462885710ea20b43f884cd051a06b408951d38dee1c92459c8cf11651fa646687e8a3a3231445d51cf86221a548d2482990520d8a45ec3bb0b8e22f48bc51c98d8a01c4124832f239143ae12490eaa39b07fc8e5c0490189472637b82890e4a20cc42b88c0a38f032c08851c5824a031a426c8d5109a10ba8c5c6cb231545de12482b322ed470e3aa877aa38319a426451bf8fbe215c43d84c78946131a8dec3b322f146ee0ff91b9809203028dbc781076245c6038917122f146d61289068a36707d40625171a2e220ca8d8c6c92111415e362807109460fc42fe917920ae132a8d7c4c9235b04443f68874a21f1b24376486990d2233c038910ea1d70a241b28829a1d620a22f6c6c500e217b28d5c6cd05b6463e290918ea353010c0b184b7035e219c3fdc8cd0ff5469e1d9828a872f0e5c2114393872e0e4c2225173a2e6026204ec2490139469637b8702a34716fc3bf51518d9612ac2899150a34319f433f802ea33f128c1dd915b22f2)) (q (ReplayFast.packedGroup 6 0x266a5f7c06712723bd47388f0524da033419b87eb02212cf659e8c6b034a2fba44acb3d18d6069c62e44cda2260ed403c925109b21acc15484cd112a3bd40338f011e0a3be445ec69111a1225677e9113070e0ed491c807924a2136435982a9099a22540ae80ad0cfe12ac2d7924e912b01e40608047247a2a2458381a7034a49ba2b5c32d051113367748edf1dd601a419b8289105a40b48e888a923ca1c921dac3871dfa3b841da8ea700ee43bc92c9249009a0b6c06243b5a2263b8474983b5070e3bf40368eb124be3ab492c86c50d4622540638137078a186c75b864b0b8e1334873856a912b444c7708e931dfa0e1c1da8eb124be49642d78e9102c63ab415482e31d52077445e8eb70d92157c8b088949d634924758923f07b616b475b87851d693b861c38ee122ee01dc90fc2db231f0314023815d018d45de770807724423bf2008c01102213b861c39177018e04dc90f8ee1076a444c77e861b0c9648dc26e9243231e498c7bc518f818e057477e8137248e463c29e86c71e061fc4782524380d6490c76f86a3231e1b141e286c71dda3bac2b58337110240b4869828d0eee133291bcee11df545de90f82e31dee3bf48898ee1243e0b8c1c383b51dae491c2d685af0abe458478383ab1d7e07748bb52238d761b147cd521f9dfa3b8490f521d865a484a770c07924a23b841da520f8286454a770c38724890f1636486f0876b3bf490e807921b248da1c3ce95078a080c9118387076a011c889926b1dc202dc04f920f1dee3bd4158922c9dc3080c90d8efb1dc23bdc77a82b124e13b861018ee11df549be559927515ed49ae77d806b1dfa3c0435c8143099221d4934c8850ad1495e22c900ea423120c11e43c5878a3a528aec04322c90f161e29223070e444c93480b7013e4574907c6cd05463a242af515da2260e1c9119269016e0f148ae81fd24d5457677d915d1f0e3df4158922ea2bb3bec77085c318d63bd47cec2b11ded3b860358ee1241e3b7a1e2c3c51d293b567738ee10f2a3ba21e2cf9d22260e1c911807724d202dc1da925723f607f4128804703b2157c91286d321ee464c39783b1078a3b5c0b592111df649bc76a8fa51f5645747c752579dee3b5c77d8eff0b8631ac1658f009f3b3a549118387076a444c93480b724ae3e72939d2731dbd495e77a927324ae3e9415a922ea4af170c8688c6a9f3b495c7ce527380d23b9477482b5242d49a62af924d24d249cc084926719861cbc6845275890e08f2939d267186149c61d99170a44701e41ed90d924e2080c9118ef6a49f14f43a680e70ac200bc313816b08720d2c9278ef4a4e301e486c92389d131cbc37943879dfa0e1c74492471df9492e39e86ea870f0e1c74a521b85b601dc06150ff8d92470a1c3cefd24360e1c0ff921c870f492c87f86a32356080c2d683ab24363bf42af86c7231e1bac05b872f1d7e3bdc77a8f07070e050c1968adaa497486c92550ffa436444c77e820921fe0b8c935c55f244a1b1c8aa85b8a4373bf403c90d924e648da8ded1bd1f120ad47bb43b5876a15024cdd21b2181043e087899b0021491e77d84dd1df1490e77284dd1dc53a2603c90d9248500463f680109cdf45ac26547c39cde3ba47728ee30d7201ac01f87c321810ed674483b503fe080c2d68efd248e057493843b5876a3a2477e924724be49aa1dac3b524e7080c2d68f011dee1e44783527187562bb477b8ebf070e3c1a937c5c31a1149b603482491d7e39c476b8163007603343e243b59dfa491c1da8e8924d705748899269960e499e77d8eff0b863b5a932cf010f2a3bda557cf871f4a0ae47be43b59d12444c77e807907b643bc92885610c9248e41019247076a2aba91cc3db24712abe1ec8aaf160e2bdc0d687771dd9493e9278f04876b02dc1da525f80f24362744d25f00f2029474492638abe4986363918ea4bf3a2486c86a30abe1b1c37587370a853a2677e8e8900f2487a744cefd1d12487a92ecdb10c593a2674491131dfa0f6c87783b5040648da826c4852099496e21f83dc876b0f6477b8ef5076a496c62f87711e11496e15c8f00a49b192411f4e899dfa491c90f82a909b243bc35982e704063a22557c3d9156a2abc3bb8f8b1f060ed61d983b51dd9470683584b2a2eb470425a5113a22601d48ba90d92499496675684dd1d55486e3e08866a2eb486c889c07522ea005c88952579f360ad47bd521ba43649368ba804d009207ec91352479d2a48f609e8e70a44f48942db521ba2ea005c03a91130bc607e40fd921b244d48ee9298691008648d6455919fa0d612d27cecf9b1d5a3dec35d9255205a22a436f92530d1a3e3429e8f9ca2eb45d403a923d00ea467c86c91751dfa0aa416d82e31eee3aa47c28069242e13947c381fb0aba48ce320861a9d1717d43018b7c9d1348d49198069065a0a2441687ed0222033474584fd1d11467e8ba80751dfa48ec0fd9157018204dc926924724ae0b5c7548f89233e3e1292bc2a91dfa186c3258f7f9efe3ab4753924121753dfe2b68881205a434c92b8f9b21763dfa92bd2551ef648348f3525580d20cb435d8288a4a71a4436f52518da21362927c3371989493603a923b03f6491c925d21f1df9492675884e71d59491e26c86d1248b186c3208560a4873c042798ef8a47f3ac42798eaaa47745d403a923b247e) (q (ReplayFast.packedGroup 6 0x317a75bc0450d263ad691a86de9d67011425a4eb18d763b4a43bc3c920e221dc8da4eaf8d760aec1444ea98c961efa748c6c500e20cbc8fc4aaf808612ca466c6d9024a0a8a451c3410da641fa335c1650cd64492440c341235121de147813303a120ce03791668fff103c24a410f821e3a522b6c6030ad90c5e18b86fb10651e2e01f87848f0f1944428889c8f0b15a4441888120d6434c8ba46c180d645e419891ac899b0dd4885439986021a2a1cbc349087e0bfc017816b0227189c2b0410f822601dc08784db07321314035878b05ae47ec6c88f090d82132443a887723a21ffc26685290d9a428c77f82a32326499c76b878706520ec48ea8f071e163afc35081fd072e1bb415287431e0a467478144cd80d6136c8fd8f090d821324439906b1e0213343c28eff1e0e147c77c86910b6212d40218ebe8f170e642628113021e3bdc3c585291dfe1e4c3c68ea88f173bdc780878b0f223c245578f068f8718a42ae46e5a2d645e2249c4c50abd0e66089810f0dca1f0c46684af0db6228c6d8852b1d22080c16b91fb1f421e147cf8fa30abe0a941cc849308453a467c2878b0f223e847cf8aaf8dae470a419c0d106051b9637288331df523364668f9b0a523e62466c5150a2e3e92451c8a3021d13362668f009067043c28b8f008dcb044c36d84cda4ca1e248fd8f08876b120c24d428d8c0617d45c141139d2a3bd477e81430dca0ed408784db099a148477c806b217621ec41986c5065a0a341d888750fda044c088800310e641ac8b28ed707763aca266c10f09b61b9491582b51e01044e2668112914f1a54066803f0622038483784b48dcb3bd40878aaf021e1b9446648a38a2a3bfa372c10f09b63abc8688f010d763ac2266c23122b60a321dacef5021e0ed410181fd099a145c29092268dab1b1c34f87370dd913361da81f9021e133475a88a2899b0ed410186d51dfd0ed608786e509b60ed429485171f3a3a421dac06909b646f490b91bd00d23bf40a180b909b63adc3e183b5099a12bc28a81ff24463e6c453856a899b13347734eb7958a17d475b4eb39e1246c47834aaf8a2e3bea451c06b09b642ec43d88331dfe080c4518f00919b3bfc28a8efa899b3e945578f87076613323e1c7c30a2a3baa3e1cf990a163e3a1dac4db03f607e47d28f7d155e3e1c3c886bb00d21e2c7d48fab0f863e9c46683371f320a24285902d076a3e3a36aceb3021e17c4257852b1e021e3c3c48f090daa3c1a75bc5f1217a2b1a75ac4c51e021e243c78ea99d52157a759cef91d5f043c2858f9b0f121e3c7728fa09d5b202c8064eab886a08b2754cf090f863c1a753c39f0b693a4e240849891473bdc8d38ed68dcb043c26d82a9114614a428b86e505c63a4c7bb8f7d0f261e347c08edf1f053a4e7488ea91d5e3ab43c9878d1d6a3adc3aa91b69d2301a474892171f313a469158f850f261e347cf8edf1dc1228e780810f0552136c7498ed51d4e01b435d8eb31d5a228c75b8ee91d5e147c7559253115240b4748914c9dd31e3c76f8eb49d67136c28a850b1d5e3aac3c4878f0d223adc75a88d10f863aca76acefd021e3a4c05e80bb0552136c0338ed51dd23dec0a186b9099221d48698885115215b49298f790a3e48bc2e1860315153ba608782a909b61aec7749255106240b443c88a92176494c7cc8eeb8a3e3e32774c4db0f121e3c7709255106221e485d8ee59f3e3b7e3e1855e9dab136c28a850b1daa3df43c4878f1f063e0436ac6d523853b5615486bb1daa1aec1548eb18f1e495481688a924a61b7c7c98f970d1a1e847c84e9385ce043c15484db1d623b7c7498ea71d5a1aec9068ee51d5e147c755912324a53b963c4878f1d6e3ad41e687c320ae3aca76fcefd021e0b9c75880bd01760aa426d92731dbe3dec0a1806b0d7213247bf90d31152494c7bc851f245e3b8e30185f515153b7e77e84db017a3b7c03486bb05523b941d88ee29dcb1aec26d828b22e240b47cc88a90a3e494c7c64edf8d760aa43c48edf1dc70744118920e9dc301a490b8fa09dbf0aa41d8913122e23e82758c2a909b614542858edf1d623a4c75787890f1e3adc84c8eb49dbf3b7c7be87890f1e3e0c84c8f809d631aec7588ed59da63e3a758c6bb0f121e3c7588ed38d221b7c454902d24a93ac67718f9521323e4a748c3b10efd3086454899ba1a642ea453c82b106241ac43c90bb1f1a47fc76944cd8d760a2c81683b59152494a1c3c6f9114d043e74a810f00ee0e1c90f810f00ee0e1c8c78efd22260e1c1da810f099a01dc87782d713363bea5f7c18502d5266e77e8143133648a477b81e51dfd266e0a18b7d0b8648a477f4895807e43023e1c75523e9133603b90ef099a031402680470f851336774807721de3b9435c806b099221d444282d71daa050c8cc410f9d2a3bd4087838722260ed476b90bb10f620cc362806b099a493444a83b1133513365be84cd035a266e196828c821f043c92f8efa912b225461881a319dd22560d381a518410686816828a821f3a5488983b5021e49cc1c3889521a2068244ac10f076a0aa491644cda49a2cba087c3b5070e444c77e807924a2133406380c5026e00c402680470092043a0d0c89524ea2cf2087d24d1dae019c5f7899b1862267c0d0810f019a39c24cdc0671e023bd40cf81a51ce23be41248a61019a) (ReplayFast.packedGroup 6 0x12ec29f539f8c6a084c3178850a73b165430485b6a7370bfc1a4476b895214fa3b2c7650ed61a2a9ccc63525e642943285397890e191c0e58240a72b121c0dc823ca727191c0dd823ea723191c0dd8240a71f121c0e3823ca71b1c542a2538b8c5e4dd29c4c4670e2a15cc3d69387a13614fa9c2c62f26ea419c32853838c5e4dd48338652a70308dc409c8130ca14dfe305935aa6fb4074810847d267a08dc39181050ac54dee3228562a6f3165432284cf0c1245142f391478ede06748a353778ae615829bac45301b608929b9c73906894dc61478346a6df04140ae536d8142057a9b5d2270ab94da623387a8a6cf03dc9af5365816e05829b1c5750a810d2e3578278852b104414a82e4868f0d2c21d8346a6c3035c9afc18b04514d7638a853ea6b7062c2db5359851e4d5e9058344a6ab03dc82d535388ce403a9a8c0f7045105ae2ce816aa69f1204828534d89ae15729a5c45b0f7a38a29a4c5710cc14d1e22d87aaa68b1164115449988aa105424c534380fa0a7a9a0d1b50abd4cfe2bf9142a67b11f431e87b4a6771aac13a53398902413a33dc7bd0f55176e33d85daa66f1dcc1b491190f654cd61488299083d4cce183838aa6631ef4969532f8f364ae43d9423b8f6e407c11d532da2863422840c10521014cae3558272a653212442753278aea0572992c28f06894c8e3dd80c8a64309cc98fc6af0d561eb298ec0f720c54c6e23387aaa2831ee48a05319853244a2389c7130e0e1a2a98bc47125df18e497753158ee24c4e23887b2a62315f433347ff88fe1ffa987c12506854c3644685cca617103424a5309a03a4bce31a92ae81e3119497940e581e20392983c6cd0dd50396072802ea60b0db41d453038eea2242980c76f033a0f62809c63d255d03a6809900f009e03a40bd802ea5ff09ec1de52fd88ea18ec0d6877504764bee1df92f99092205a97bc6d305414bd63978344a5e71ee496852f18f72164433352ef8ee21eca976c6ab04ed4bae13292e90f420c82974c265074d4b9e22b92b6a5cb16542f35115a22a0ef2971c0f520b54b8613e83bca5bf0da43b9827d077a212446c92ae99df1dcc67752dd8c2a198296dc60f21794b6630a9148a5af01f401752d58c82198a969c6410afe1992968c7170f554a7e16e929ea59f1c64966c0f906494b2e3b983bea593190c81852c788b64ada954c48925514b162fa8654a58711f43d992c1a03e08da95fc17504454af60cb900ea5771e6c95cc7cf11b1214e42988daa56f120424d52b589020d22959c7770f654ac60d383bea55f11dc956c7730f654aae31385b4a54718fc95152a982424852953c6150cc54a9620c80c8a547181c33152a182420d2294fc04b0189223644688daa53b1abc139501988fe101c80c529b80aa09c294cc19d0ede0f5a777c28f0685390e35282729c5311fc20784989c4f3bbc714807100de389a714ceef1c8601b47144eef80c2018c0328eeea1c3018c27686c50132438426552978d3a455a892c1f522494a563529293809609d2948d25f0a2e0704062525f8a2e497a947c05f027e024a946c1e7229a207c04d502980f640a2945c6c505114a268ab814521e54a1e3348288a50b01f44515283806e05148799244a503051404d527f8d7649f634986dea4f71b1c35292798e7e1bba8ebc03903da475c8b252778d4a1bb2939c13721c949be01c919e910301f4440526d909a20f41c7524f806a493a12dc38304b549ae39f81d4a4cf0afc34d83890126499640f8260a42f015490b52638d3a3aca92cc647204d493e27c84b4a4971ac402c8f7a8747015435783a304ed4926348918ea48f04fc87252458d26455a921c691247f463c04b523d8d7213bc01b8693245148e601990e4a46f00e404c4f9b8d261ad47cd9156a3d300cc02f91e8a45f0b44834522d8bbe141c8775229915e025a913c5d70ba618b2411c82304c1488e0f6809aa44301647be521f8d36455a7bec2d51ef9224e35f8892a42f0b7c352839b04ed483e35f88c2a3ff0e148ff520d8d421baa8ffc69b04c147ee1c18c56a3e31a7425a51e58d7a00cc0a390e4a3ab0db41eb51c38d7e0a223fcc7f9105d46de35191b18a3a1bc28d4c6cb0a1245528d3c09721fa0a228cfd18f0131467629186f2a3331b2c28986f0a31f467c3ec51778d9a1bc28bac0811ef945c636c82a2a2d71af40328033028e1324870809486330e5418c516780ee03128b0c4e70dbd43360fd90cca2b747c426450e780d2439a8abc03d061a433a8a6c04322630e0c13051238a52012c1709156a22701b41d9828aa1cf033409d921ca1331abc13b506f86da12141eb50578d4a145c7d5c6cb0de13ea60c89024836b06d40b54fa7856a0cb46264fa380ea07e40624fa185c2012c03b8f7c9f3f1a9413a4f9d8902406a7cdd08b11561b7a7ccc5950f053e5e022869d096a0e0c7cac86f0f9a09827c9c0451f231a748cf4f8f933620727c2c2c109ee3e1218cc31904e13e362cc816a9f0f1b1c925482390461fe40bc4f858d3a3e068678f7fa0c212d27bec6cd0d4a3dee8c982a304ee203c13a419f833e1f027bccb07151206945594f7786a229fa77cc457092a10ec1924eeb8d6209d2774d19f10e53b9e02582709dcb19142b04ee18c8a179276fc0790a2e030a76bc64904813b56026852101853b4e1ef83d90766)))) (q (q (ReplayFast.packedGroup 6 0xcc9eec6911d694ebe68982cd0ada367406f873b0b0249262a6850d088610dc21e8441069246bc5618ae127961b6483f90ef104e17741eb82d1081a0c7c57f835115a546be09f81451a5145ee314855aa11301c446846c1819a04ec36050358aae056a6fac06b235d378616092449a4b1ce469347898bba42222b6c0df0ada1e243c78d249b03152c6f34d698066086c10c9281012e07640f681e300c636b46c093dd1b5522c69d790348f130b3406f821b043a1e543c787891bea42446a488b11a8a37846dd92831f36018c02f8e1b1b9e358c1e588a29a930b346a38dbd25063e6c032805f1c3a38042ab8d649163087410d9091059a16cc3d08de51a9236fc6b488b1248935a610d821903b2078c0f48d69079a073281ac09b2502052c69d4df59be21e846fa456d81be1e3c69282cd0ad9349669287a11a4d15b68bd906b1156494c924917b20d622ac8ee886b110a1e2425785f10c561ae435d85b50ada18a43158e011b8a1d5481a456da7fa052c2b6809aa49300e492453ff80ca132a9fed3fd1a7638248f485571ab14ff62a5854d1a8647a46b053fb8df244029fcc62b1d4f16dc10d82170c563a9c0cd53f7843608642ef81cea24f086c10e8687224d4fce03282c327e54fd615b93f383da02629f8c7450dd5468610d821d23414fbe31486c70d96156a9f6c74523394fa63a286f2a383025c8e087d8a7cb1a7c3a285230dd54f7e34f93d78e6e1baa9eac6a30a3a45da9d6c81f012549ae458825ea3530b349d940df81be36828b5c06103b6024a6ebc04d009216da6afc0cd0276038206fcd5f01be4f546894d759b3213846cf47038c5616da06fc0df1a5d07560a585511a75037e3818d5f006205140ea85431aea037c45785511ab922be032868d059a13bc35c922881bf01942518145062200c406688af1bae37b402c80571b6a35ec12382bf04be207441088250f821f943ee80df02de024a6ebc14509c6229a457c68d059a13bc35c88af23d135d6018854b028a0c446fd82cd22d61f64415883706c60ca42a280571aea15446ab9255251e37140ed81e70da641fc6c383c91bad45ae346821b0c5218ac10e906b2116097c92e90911bce13ec25a50098a02155c6fd48b1904a1f74940483b8d8e49aa0eac7030d8e150c39f81d50a891c963f180e08e07357c00c801b086e110c1928629087a110431590090e060d1439282a910760afc16682c9116236e47098ddf0d4a1b348c4916a9163357c314862b2012110c21e8703068a1c94154883b057e0b3416488b10a89466e45b886d096945ae34593ad0eb522c600c801b088218ac02c80571a6236d46d68d6d0d9a1a8c8c493df0d161d6c8aa91a909b614646d8916b1df920ee39282a9088610f438183450c5218ac8048d5f0032006c22093d70a8a12bc9db82c1057a348468c86cd0d464624345875b22aa46a428c855a8e4b1c0c6af80310e4a20ec9db830f0d2e433c41088b51162348c0268dee91634edc34b830f234920ee2218329107610f49f293e90dee4fac6868149239e347c45890791172466c68e53eb809636429f4cd23009636e29f2c69500620c3c6dbd0cf1a8336dc412483b806220ec9f28d0d009a012c69b8d411a621a541b190cf27cf422c41b53e586220d8c41b88b32116473c12f93b7a76e01640268d14a76f346c0258dae90774f546914725888610f438183450652357c01893b71a8220ec34b90cf103a208445c883906c6110c21e83290296051469d8d4320f21bdc39286bd1a714f8e1e4914ea7c31534704483b806235046988db9028a0d8c41b883b11661f8c3ee91cf1b5e015c6b693df0126001407053df843608640ec81e703b636b46c093dd87920732381d3b70e0636429ecd1d9012d1c0e9eb93b70e060aa49df82bf05820a8c3668d208e074f649db8da30dee350434b870304bd4f6e31b9380a7b34f5c6af93b71b46350468686f71a621a5c01882bf219e1c0e41088b50e054ef610e821927794f5e6af93d5809a15129e9c33102760d8a9e7c6cd05454f3621e844109b613bc28085031bce37a46f5907121de1b6441385dd07ad4ec645b8db790da12e26afd3b71abd35066db93b11a81357e6af843708860c9410d843d043a150c2a284a9005e09441a293b92796275c6db93cf1a8136de18683111b6d4f2e9e58331065a37329e5c6290c56354c197908ea773087410c857502694ede10d821d276d357e10d821d1abe4ede84885449abf10f421b8443064a4ee49e583431abe086c10e93cf279a4eda9e8cdc3065a35529e7cd331a5234c4196830f13ad4f3621b8443064a357c18885430ae627ca9e2c21b043a4f129e5c5510a854f2605d86e90a5d4f1e87e8096a78b09d41278677005d4f0e237848ea7834ed429093bfa77e0aac15f8d16a77f36ac1598d14a76b4ed416082b51b554ed66da82ab1b95357e21b8443064a086c10e93b5005e35041278db7061a150c2ba855111da04ec6af53bd82a604d29ddd06b22c94ee610d821d04a24ede01793b5895215129d9c6b921c9275e10d821d13ae275401753b1861e34c29d7c099251e0194694854d1a7142d623090b4a4971b64042924aa75b0e741394711851e104417647058e0a1c4434553ab909221729d4c25304a20d0a9d3c62f257d4e9682d804f26a507260e281c9005d4e8e2c187152743) (q (ReplayFast.packedGroup 6 0x110c10e85dd0c5210f410c872311454f362ee854091470d144518560a773371c27a8dc2a2a3018c8a88892a75f382427a8dee910b17744428540a503026c8b581e91b0623046e44dd3a0c247c2442c5dd27fa15b406f8443043610dc10e90910a120c7c81a888500c6374a442c21d043642444428dd39b560c3464f87431ba5221601980970fb622143eb902d112615a470450358e6e462a2b6c5dd033e110c10d8437043a34fc6908e071b96051415992811c2615b46f69091063e36d4174830d206a2aea2b6d2811c26018c1598145006613d404b87d90fae41ac81684b50cd2230c2b6528180c60acc0a28033043608741978893105a20c441c87dd06c6025c18684f51b6a42446f6524982ae2af2100c21b042e01541cd8201033537761648ddc8bbb067c2ee8d9ea48b34cc6e68dc50d82354a90ed1a10dd5456e01980391a6d36ee3668dba8bbb177406f856f0e8a1a7c221843d22b64c1c1a251979b2e138c6cc515b8bba037c2b787450d3e4ee489986cb0dd544ce3148562a1c72b9c58290bf86a22b6283cc6bd21c93a1e15f82c91b5936ee16c86ec9b0342fc0704a0da05e224a2eec0df0e7628342ee4d499a9213b42718dea9a93379c27c8df8942300dc0198d30941b1a7c363856f0dd523be15f92968bbb067c6cf456d8aae3572123c06521c644ca0eac443087a15441a18734833f037c0ea856d033e14dc2a5824709f613bc6c042479a3a138468d419f8ada075410d821d116242440cf8d0d1a2a347c186803d0582491427388211a3a1f942ab8d5f1a1d067e21b8443043a086c0ea88b121220c7c2b684db0432140c166850109de4ff47028d3b1d0e3bf46fb8247061a49142ab9251103a20940ad8d590bbe1f744778aa9019a017c6c4819f251d15b60ea821b043a15b42ee9091116322c427d85011bd122c668f84f31a3517762b681d5043a08642ee8d0d1a46345468f830d058249140a4882110724f4c1b18d0f0652228e0b081348bbb086c10e8503059a13ec28084ef27fa37a47028d3b1d0e382477e8df709520c349228821104a20e43ee8363065e371c128922d005e362402b916b1aed15b60ea80df0ada177427d84ef1b761f146d1854d059a14dc6d78d55061a49149f393d28f8b14dc6f345dd8ada075406f8d0d1a46345418682c1248a208441c93d31a1e153468e84e10a6e346a2b6c1d50886086c21e821d212215b46868d231a36138468e854d1a1e0d2409d83310ae615d4573456d843a086c848824f088610f416684fb09de34dc6f78de7028a1ad4255802f0a9a0d246aa856d019a017c1988581243a2af46e182d1279915b602a8d73028a00cc6f78443042e10f41a48d55019a017c1988a1118a62f04506826b195e05c40ba87c50fb2024a0eac56d1a260b342ee88a303aa00cc0a288b11a924ecc8ad4d499162344c2b685dd1146075410e821b2122093c6a484ab005e01540a282cd088610f42a69079232e1f5c3ee902d0ff622b48d7850d2502358402f88c51b9a1b6487788270b7e4922940d1dd198a0cc46aa52499ac235f46c788c502c6076c6e681af076241fa8d7ce1123ba37aa8d4c05f00c2356c4138d4ca32f00cc94091e9012e07646ad806127ee35328adc033043a086c84882cd1bfa379c8ee8691246922c6689856d0bba228c0ea8033043a086c84882cd1162360434885510a96355c8c791e89163344c2b685dd114607540a2940283ab087410d90911a7a34dc45881d51a8522c610e821b212234dc01c8691059a1ad48ee88b1115234e4869919683ab00e42a58d3903aa46a26ddc5371a6d07560ea91ae9147177468982cd0ada456c01981451b76228c924940d1b6549262a58575249136ee35c8065247a025c6d987dd115a1b7c929868f1b5e16b46dd515b859a34f46988693006e22c469c86b900ca456a458c2cd0a96350c92486b5026e1b7c8ec88b08bbb344c166856d01be4ff42ee821d043650149d754098c161362a00d3f71b094ebe68993fd0ada500c4518d91280250326a4cd13059a15b406f93af27fa35240199409280e4ecc4514f9b868236aa451c2cd0db618a4315925d25063e6c031805f00c237f46e28d571b0e2204451940f87920bbaa04cd1301be15b49d78d49043618ac10e84ab281250346d9824f212200bc02a85b6a81b0b349418f9b00be38442ab8d5aa813037c2b68d13275e3524a0094091b21502e06c87c0a8134ebca03c21b043a50168488540a8030b3492292831f36209402f80610fba4a040ec93f71b1e155c6a64d49a7fa0b342eecd3d280250146988693006e22c43ec87dd20d622b4a0386df1a6e1ad435b85071a8635242ee9250a80f34c401b8693096922c6458809703b20184a035405859a5004255821b043a093c3559091005e34dc01880551a565014458916b03b2501e9fb8d2ca80b1f643ee906b115a45948ee92531a8a350c35b86bb0df2351c69987552201500610d821d1a72500435c8065212234dc01c93d9a7b2494a9fec14b028a34ea9d7cd13275e4ff40a28d2ea7fb037c39d82cd0c5218ac9fe9401280649747cd8dfca80700cc8d454019a6234e491ec06524794ff606f873b059a086c10e909127fa34dc6a18d390072477403293d8a7fb087410d9091059a50046f78dfd0d724ff2a00c033043a086c84882cd0d6a4ff48728de6a7fb) (ReplayFast.packedGroup 6 0x36742928c431aea152c2a68da327a6353a6e9c19f1392012c6d982c11b2127266d9819f0436087401789c905960b0415a8de5017e19dc6e94de59b66087410d802f139219dc06c819f0b0a0ad416082cb018a374e8d08d911b26365413b840b232527262558d8f01b2374c47585851392376e6ba8d969ba703640cf8137018615e44e94dbd89be383a6d9cd9f1b1f03640cf80df088618a421e869f0e8a149c37786c70d9a1b2c1a293bd0ac535a627384f31bcd351e01784ab0ab903660cf80d904a235a269bc4ab0ab5348602593c49a3334fc1868db495772aec69b47ef8e861bb2392cd91057a365206cc19f01be110c21b843d043a0864a03831f01b2363c392834522f604d43f782a9276a1a7c9f785170de11fbe09b87ef13af351c69747ef9a42275a392c0d901be067c6cd9407086e110c18f87251a321fba6d6c6290c5634e4186925c9b1f036439284370886501c18f8d9b033e037c6c78d191699363e3f78b4d9b260cbc6d147ef8c5218ac2ab8d3924ba37ec1868de1104a21b444a8de71c06344439c89f281b3110ca038d9b033e037c21e8343169a03649e587ef1ae200f41868d791bc2208441287e510da363c44a93d09b1f357c02691a1225e1ce46b34d799aba0cb46e54d719b560cb46a847ef8c521cdc2a0918b0ab903666cd8b4d029210f422183430e4a10dca03831f01be085c3148d7113aa256418680d91b6236ac6a880690a82158408887ef106240d46d593b524aa36d26b8c19f1ad334442a04d21959602b461d4d1184360874254804d005d2d36392819f0436087469c84ab169a00bc0268540969b366c21e8443068634cc6948143065a05744794725969a131421b8443280e0c7c6cd819f01be34448bd8d190a824ed40a4821b043a01340178d211ad236441868725017623b26b4c9e51a8f0c346c84d21886e110427384e51b6a383c2d685af061a38546bd83ad0712276268cc0df033e1a7c9f7873721f61502688c4c50c5234cc69885411a2234fc29088850ab5344615584e7175b308493f4b4d8952150255dc30d1b5d26e6127804b005d23be221843d043a086409a855706891c9610d821d136e26e401745dd898a45ea193d3ad04b506861599186800b137401f85690f16220c0028724833f06842ee86290ab6037c0cf85dd03420c9c34f87370d8e42cc37548858d3e20de39b90c68adb18a436a855a864f34fc6908e071bf64ff410d821d064e50146da432780ca13a401982bf232a4a220d0c19f0342367a11cc4f51ba623ba0d0c5dd01be22142ee81a10a8108461088deb09ea3812108c4f909fe37a2105c63d2585068606f869f043a086c25581a104a200bc2ee8443086e18a422090910a12015c18f90ef0ac20c9c9fe856d1576344474383a50422178c1058239106e0c3477e8db31ad22b4e93487da84233a1c68c843708820e9487786290c5617a40ce821120e2070411c8837061a36cc6d6878d1b7920de10b8bad19062d340ba8d7903da35c211cc43708820e946988d2b1a6a079c1c18b64842308640828211042e04941478ab3153e2b4c5768af708a20da423e863d106e08e268cd1711a2b04945614d118c5218ac16c906915a30f142f44abb843a086c2558251005e015c28490910db22aec16c91b09577086408286d9042210dc10b8441074a20d483f812515662a7c5698aed15ee11441b4847d0c7a08dc41bc8150f920c1c1848d308adb177406f81a1086e110c10e821b21220c7c19393fd0a1243bc2df84ab04a200bc02b80310db215b469d8d311a5613fc15f8d3d213a23046a38d2d00c2058c0ed916b24ce1f5c6a287fb22aa06bc16c83b71a6915b631485090ac243bc10e821b095609440178057212200c421b84410ada3bf46bb830d157638140f4883721460e946ec8383159a2d1c09281c120e120de15f8d8922d61f64845825b106e464255dc2bf0db223046c4806103b645ac93387d91c16422c8aa825b106f0b646ec456d8a1243bc10e821b095609440178057212210dc22084ff0ada41c48b882d9074a20d46d98d791bb60c340f38383168e07041054835887a110484e88c107ad15b60928509043a086c2558251005e015c848869f0db215b41868dbf0e861baa2b6c69f15b21d0c2b68abb057e46c46d9456d886e10f422082d9051e0e9424b8acf159a2b441f08de4864f087410d84ab04a200bc02b9091095e34349db830d2322344421b844105b234641d2838319121d0c69341a18bba086c10e81a11a1a347c68b81490ada363c691832f0d7e15048488d15007a0c341b18837106a422c45c8327219d363e2ee940d0a81221681a85408adb068468b856d01be1a7c10d862b043a0aa415893bf110a34620d0c0df0ada1a7c10d862b043a068415482b305924efc6e08885a122485c8cc85b6834317742a08885034234cc03185dd27fa086c10e9091281a28446a188a3812e43f44494885834234cc2ee8d3b27fa15b410d821d09ea13fc69b8d3d212250342d788c11422350c6958d2d03b645420d0c5dd27fa15b410d821d006622149e690910342371c6d584ff1b9216bc4608d6f1b0601840ed92670b5a373a0d0c5dd27fa22142b693cd281a00cc03188a31c1213fc7089403213a23040498e1d1b1e1f5c36183bb034150362b6903501bd500e70885af118235f40ed8d8e9147))) (q (ReplayFast.packedGroup 6 0x343e06c8da10a6e456c6b18d7b09f6343c6e18d85040223146b988310fba45aa6bdcd6322b634fc6c68dcb1af237b406684f91af5358e6ae84fb1aa922c604480df010a275c176807f010601740cf8d63116235742808d589163022406c8dbf0a0222c42818d891a76371c7028033019a0cb42d7810d1aee1f5c8b54dbf9a7e36346e58d791c0e00cc06684ff1af7043470787d7040245ac6bd4d6380fe020c042805d01b2358c69f8d8d1aba372c6bc92129ac701fc3148d630ac1359e6ac8d891a76371c6908033019a0cb49014d638042368437c86ab00461b44345807f0106021402e80d91ace354c6a68d290d7600cc04b87d70fba40b4456915f0dbe359434787551ac5359e04280d91a421f5c81692551b2534868f48d2e93af037c03f8085033e022406c89d71af24f2c690807f09a6152c0ad8ac29a434f2c280854b15a3371c1968d5893af10f406f807f088602141a1819f0112492206ccda1055203646908e0b15a215b406f80850fd70aa406c8d2115a215b406f8e0b00fa348431485630df2036415484410c56382c4eb82cd057e37ec6ae8db500ca04fc355856d01be34fc011801300660334880827704ea0e74182875b23de0ca408887eb0fc6357a4ebc2cd1bb9036615486d501b11c1e2b7855c81b30aa46df856d01be0364689870713ae01f404291328e0f1c1c154869f1b7e15b46b3910e8e0f0aa431487070d961b1c8c493ed0ab5462638386cd1b7e0aa434f856d01be004c13b80d91a26275c1ce92170c5616e24ebc2b313ad1c1e220862b1b7e0aa42b680df00263e7c34f82770046093c37687070d161d9c3ad456d80a215b26dfc0d905524efc3668dbf0fde349a6dfc0d9277e0aa415f86cd1b7e1fbe34f87eea18701542de4e11809e0562690c0d91a252b466c882c71b3d1c960e082088e0707d405f456d8d560c7413a41fda196157206cc1fd1b2601dc06c82a901be348439241fd81b20ac46ca40d98552036410193b703fa462486182030c5207e431591890bd21a7c92f86cd0dda1b544e441fd81b207e410182a90c5218ac0fe8e110d3e145c568925e83fb38449db81fd21960aa42b68702a197053c06f4703a196030a2b6c2a90a4e15b20fec0d9040607f43e185370e054ede154807300ee01e47088629276d348618e8d20a76f1b542b140d981b24eb600990cb808e037a621c21b043a310a06cd3ad219603629dac0730f8503669e093b7275a0aa406280bf01b2053c9e293b50a524fe29e2c21b0c5208741288d46a7834edc9d682a92196031468882512781432e31490caa76f4eb415486290d5609d418e93b6a77b18a49dbd0cb01bd4eb69d6815501be028c03b82a927d238429d6c537055218ac06385251d4d4b0e87891e290471a6c1c48822a42700cc8f480cd240704343eb51b185be4662142c2b3065a07841d9928f21fa0a128cac4e3099145c610b821d0aea040a87dc155008e030a879c21b043a0944042802ea1c31a7402290c7a1e6433a848c217043a040c029853ea0d31a948cc49b9855e025a336c21b043a26e2124c3370d7e484a086c2490fd240b41448285021a19b40d487c0a01318f411b4f7f89d2402270cc8b127b237a26b3cd671bca3862704ce091126371a743d023091d386606f807f0c52156c221843d01be01f41a280731a2601fc3a28e0b1c3215e45a68c4c9c33367c27d84ef0f89359e6f28443087a362c3a28747069215e47438d670b02037c0cf90691a263dfc70c50698a6e01e406382031a613dfe1668abd0662387a743c443087a0d246a78d2f1b46367c7d386c11b2634346cc4d0f89f6140c6f54d0d810a45c209ccd0f1a1a04e409e8d1e9a1b34340a08d3a9a1f343c69481471ab1362e6f28dd28bf717ec0d28d8a9c23367c15a8d929c170acc1668dca9bcb1ce46d44dd38c5215826e0c63d2026407c8584dbd9bc235d69f38362919f476446749d7859237024e4c7450ab520a619788291125240e0f185c321c1232e3a286ec833f037c697813b028a353c0398d1281bf037c0cf80d90a6e272448184db0a4e14444658d7505a634bc6cb8d9f1b32364c09d86912112353c2a88da29197037c0cf80d90a6e272448180bb016a110c10d8437043a232c017824f063e275c47648cb81b2067c48185110a4a037c29b89c9017a02ec26d82a911c234bc6cc8d9d1b7a0aa416982dd1b26232c6ca490381be067c06c8537139210dc2218903063e099c8d08269049e449c386868b09560b8438c8ddb14cd240e06f819f01b214dc4e4821b087a08746ba824f0d56012c16982e104f200bc25589032036376c525835f13cd240e2558537043608746e98ddb1205374e221843d02a6162c6a783431bb6364c1968cc49aeb037c06c85371b2e067c06c80df0a6e27241548d2f1b7a110c21e803f1b220c3494b88210fca357c6ba4dbd9b22365c6d9c0450d3a3dfc94b4d759a9e4ef42a8854d068a0b6c6ba4d8f892a438a698cd8f1a62138427b8df89b1f379c6f684eb1bd534c66de8dfa988719dc33c802e9393363c06c819f088610dc21e89c9049e094418f93b5136e310c1868d31277a15441a24d3184a234cc21e93a91a520cb44dd4c43842e25441278d3101b615d447449c99ba610dc221819f1392012c18f80311b66363c06c93eb1a5e365c1868de11042209441c886d2406) (q (ReplayFast.packedGroup 6 0x1fc29d87891b8d0a9e1b28201096e0a9c2a58dc700c603642a585570f13356409f93c711890a9e1b28691095e080425b808701b21e249e582a700be20cc432c13f012d20ce3eb87dd205a22b47578d7a854f354c153806311a11e26044810511de0a9c09b81510d6a371c0318e1886cb080425b84ab010e43cc0278365027e1e246bb854d1a951e263c480d9027e0a9c35a923a8f13155c2a586b7827e35621e8c13f1a950d9604384b7095643cc02786910402036491a83651aee47742a58d7c86cb036425b86910402463c34892350db2025c04d805f03d20d942ab91dd054d0d9602f91a91ab10a9e314862b27c2423a100c4b7010e036441982010026014c02780511142052c1e8855711461a4491a91dd24a636e46be86b7251a38746ef83cb054e0ca43c4886b10de20e43ef87cd06ca026c130848d03b2421a3c4d1dd22ca219470d8789235d228e10c8daf1ae61a4c6f786b50dbe22ac456908b0fba0b1404d916b1baa07649f18d8487a3014c0a58051009e12ac06c8da107a236bc6b98d550d26017c04b87d90fba422c45682610dbe0e2435b86b51be237cc4518dee87a3052c06c90c1043221bc83587df1156025c04d925300be01840ec86b71a9a35941e8914e91471be43aa86a7220122860a580870402013c0098833096e036445080970136018c03081d91ade360c9fb81e91b912286043820100a2014c00c8833096e03643ee88ad1142228c3ee88ad0fb241ac25580d91b42370c6bd86f90da245949298dcf0d6e1a9c6e887550d15228e06c87dd115a49fa450cdaf1b561a4435d86de840320cc25b84ab010e03646d0821b043a43cc29e814b1142228c04b87d90fae41ac81690c11b5e370c12788c5005e01fc10048a38436087402e8063005e093c6d548a1810e20cc0a584b7095643cc06c88a11b4214f406c87d90fba41ac45690c124fe370a450c09710e3018c6c94833896e12ac04380891b4200c401c8037006a43cc29e8daf1ae61aac2b6831d04f20e6c17644b7810e368441984b70f8b00e429e8d968bb70e1c6d044b781b2368410b821d1142228c2ed81370a76040c25b8305063a21bc4388efc8bb7228c2ed87c4896f12dc1c348a381b2052c45187d9012e01946cc48a3a0d6228c8608d96914714f46d048a19b420364009805300a203cc450906b096e379c1c38daf029648f2450c8a110e6479c6cc48a1843a0864032806300be37146ab83410269225e83584b690e31f3444b4833810e1f6e6d086290a76156a3e2cda10a7637da2edc0d927650e1e29d853d1bd1080629e8d54810f03646d080df033e0174458808700fa080461d83871a6637146e6803323ca025c6e387dd115a14dc6bd438781b2037c043807d040236844588c3b070e176c8ad8033006a34e46a18d2b21121a3c2d98d448bb7037c02e819f01b2025c3eb902d1d5e0cbc06c86bb033e43946fe438781be01740cf8d3f1b96384c01988a28403021c2a880df010e01f4458819f0f8a08046fd8d3f1b9600cc0d042019162021c3e280df00f601740cf80d9040220c43ee8879012e456c01980351a7234b469585af0d7220cc69e420181b222c404387c501be01740cf82010d724394264803310ea49a469d420181b222c404383870f8a08046d080df00f601f46e28d8722be380436788bd1c05080606f807b00fa0174194811d040237ec6e285db1d5d080606f805d033e128c1008d3f1b9600cc36291a68403037c02e819f0112085c2ed8eaf1a66360c94180331b562b244878aa51616025c17685330fae1f6c10088391ade0d8c0b1940a8bb7037c02e819f10621f742ed80968f8b3dfc70384ef1bed0e1e1c385db806634ba1c3c19f01be22c4043807d1b421ce470188a1157606846e540879162037c02e819f01b236841c380871bf6355c69c80cd0f8a47a43eb902d0fd249546e2811106520cc46fe8da10d56037c01186f922021f0c39d85da810f037c02e819f01b2021c27786b924721ae427780d91a5221c469048a18d7213bc0cf80d921c9021e06f805d033e03646d08d3f1aba00cc55d80970fae40b40438d8d0102372c36288c2810f36846ae8d3f01be2aec3608e13033e22c40448629033a021c36988a1065244bc39d855c917b1be439c87349143368455d805d01b200cc04b87d70fd248021c3c8b101be01740cf80d91b42284461d80970fb2422c1c38dfb1b5a225c6d84387917a067c06c8a111b4222c461d93b301be022417482970102067c02e80d9142236844588c3b012e1f5c86987d9211600846da8d3f1aba363494b92890d8222846f6869b1c26385c1c38e14987730ec2778abb957613a47034c3b9bf61f1628084fb0f8a37da55dc4ef09c614dc6f648bd916222f489949d79aa245e46dc48bd91621f0c6d0873b01b2067c0448157159122c60cf80df011203646d0808500fe22c417488bd02b6374c6f28ac8917b022406f808511620ba421e807f08860d0c02e80d91b42152c29b88bd1b9636ac69989d71b8522f606f805d117a384c6dc8d431bde275e27d9282917b284488180df00ba067c44988310fba025c6b1833718762aec27d8d189163037c03f8085010601740cf80891b42275c17688b10a9614dc06c8d0f1b7e35846ae8d53117a35526dfcd210fae1f7481688ad1af623149078e129af7372c6e691dd1b85) (ReplayFast.packedGroup 6 0x7546d0853d0956022c87980870886086c21e8441043a12dc2a6807f0aae4ee410893af005e0d1419788c1213a0f744fe87731b4d12de0ea84db1b42021c365869f27ae18a4100c56103aa136c6d084b7010d07566d080870d3e176c3a281d50d9608022edc5db03ab07546cc45db8bb6022c06c8da1095643cc29e88c50d6e23bc09b88711b2e12ac879821d043600bc12787c50072025c3eb902d1126155c2ee46b78956022c87986b700c6017c6a946b7887a12ac04590f308860d0c35b821d04362314017824f224e176c6d0853d01b220dc4878d551b8636bc19680371402025c26787d7205a47d42b586c31be5243e1278da10a7a12ac04590f301b200e404b87d90fae41ac81687c523e212d46b89286918b176c0438da10a7a12ac04590f301b20174041807f0d6e22c441b856d05be231401c91c0918b36146e18def1baa1afc46a48b18d961a7c39b84d30dd520de35b85dd106e37a47048039278d17766dc85dd1bdd20de3e2889324d220b23e2cdab1b86177601b88328bb7075404580d901be067c2ed805d004637dc879808300fe359a2edc54101be008c0cf808b1b42021c0448443087a17742ed90f300fe0d0c0ad8ae1206a4f2a2edc0df00ba067c0ea80d90bb517762a080df00ba067c0ea808701b214242edcd3900662b4c04b41d5810e176c0ea8033006a34ac8ad85af1a7a284490b8d350b661e4c6a245db9b421f140eacda103aa14ec2ed85dc906b0b542b64755843a08641a0807d02691ade0a586b68bb7022c0ea8da1010e1cdc36383d100ca036409b80970fb2422c6d086f9098a18a439a812521ca15743349171060a0c748678d9087a3085c10e872102050e1e011910883ab13146d0808701be1d541e886f90e6e1b1c2ed807d03aa0e1a2edc6290e0d0f4603280d9033e025c3eb90d3205a3684043869f07a2176c36690e50cd21af46a1928913ae0b5437687431c3d1d560438da1110a17746d08087110a019406c819f012e1f5c816869f0e8a0f4498385db898a49149e5928a87a301940cf80970fae40b406f807d1b46224c6c943878c521cd4098855c86cb0ca43c441519142079c8ac88248117004c06f808b0fb6368404381510d9a18a400980df070e0d04045853b0ab905461b2808b0026037c02880530062368404380d91b8636ac6e2806509c605443aa88351b8d054600980df00a6370c6e284e3006237340a886bd248e354a1b2c08b0026037c029808701b2368413d806306ca35242ed875502a24f2c1e887d7205a224c14486c51bf90f4600980df009e00c404b8099027e0f440f48d5a8eab1d1437c86c703a9176e00980df00a6022c1b28d491b42021c34f808901b2176c296883686cb018c13d808b0062368404380d906ca0eec2ed86c7070e0ca43aa87891c0237dc361814b234d1e2636291f88eab368406c808b010e09ec1b283bb0bb61b1c00c869f00361be4345801301be014c01887550f12052c6cd478980c6025c0d087d91bce4eec6ff45db84f600c400981510bb6355c7488d608bb7018c09f80970fae40b48698893217637f21ddc0130c520eea1b2c01301be014c314836507774f9436381510ac50d961b284e309ea37da1b2cde709d237a20a8c443087a0d1406f821d043245ec0a881348117004c06f8053010e3684221843d0d96022c13d878906ca4274460851327be0d141dd8d9b09ea365a1ddc441087a09ec1ee8b4d1b4e35fc1dd8cb286cb018c3658051009e014c01880190026006c6d0869f01b208441b285db1ada35dc41ac14b1067025c7c887d88bb7014c1088063006203642ed87d90fae41ac8168893096a014406c8da10cd21a741448db906520e1a2edc09723c6052c70243878df21cdc39a43658422018c06c8da11ae636bc6f48deb070e052c8f1915124ce1f5c6f78df1205a1be434587551be61b0c46185571aa9022e04386cb1b421a7c2ed8da1010e004c06f80d7009e0144045883306ca20d2451c69d2519228634e914c906b18ac00980df00a6013c2db43658d96004c34f84370c52110484e88c10a264f7c1b28561074a20d40829071024a22840a58d771dfa38346c48dd907060edc66748a18432085c54f8ab315da18f423e8451046e20544058225044218bc0ba8b090c2a2a22419c08b010e004c06f8051009e014c01880d91b42370c6b78dab0d3a1e246e3814b231e4a023c4c6cb0d3e176e3a282018a1e1baa045c0870d96004c06f8051009e014c6d0820109f2022c2ed93b927ca37222edc0870026136c36580df00a2013c02980311b421a7c06c93f109ea08446bb8efd11820d9434e8d891bb245ac40f914c811713d426d8da10d3e036425b8dc7011635da25bc6cb0d3e4fc2045c08b011e13d426d90d90b7e084477e909d11821a747068d8902c60d946ec914d076e20743fd81ae86cb0b648cc42018026037c02780531ae6370c1c38201029604fc1b28de8870f07a425b8dea8403004c06f805100a636bc0278d73010e136c36580311b421a7c06c820127e20842100d0d90b7e1b2c84e88c11be63614030916b02c6499c3eb8df10ff645540d782d9076e3752043cda1010e08046cf850109f60e1a25bc1d903b65002153c24f00a200ba100cd9f010e368410082a700720e1a1b2c54d1aa90a9e04382010bb6080425b808701b236841b282a700ba))))) (q (q (q (ReplayFast.packedGroup 6 0x180c3289067274d2b86807822d019e41da569c47d0f652b4623081910eda0ea255ec28f22512aee31c92b2946715c42b043b78c7a408480e8235076e1eca508c489026609124ebc6350ca103a623180e8939318dc2fa81ad0b9a402c30f8812938f18cc3178650926f072c93a490fa15608d247ac63b034a08d2477d0430e42151419186ad00b21db413b48eb8f7641b2462c6491163048c81348858ca242943d94871890a3bba41bc61f0c3a11c43b8930d0f651f6e0dc848707a51f1621f843304ca0c823c4c3450692033c96b47558ae2150a214c4290ac11ade39087aa8cdb1f4c11b45fb8ae6150a214d11f00fe156a18ec051063a09e21e1c0390d22467c35c80390d2217f473784b487830f0c21483c08bbb018c75745db8a2243ea18dc6ab063609d2257cf9924bd0f462848085054f3e6486c426184360874153424987120982045d0ed0511021e043808b1a25075620c82e48117022c0ea820180e6432a0eac1d51b42080426d85dd00f2092425785db1a6109266d081d50402177403c8629049237ac29b855c849336840ea808b0402177403b80a100ea01e409b82490a6e0d02124c6290c5607542f3843d08860d0c06c8da107a214f41248df715a236242e18c4e8493017426d80d91b42139427e8d571a7237146fd80cd110a09246fe45dda75a086c314821d01be14ec29e83d1095643cc01785611b36365c21e8443068613cc2788e0f1ab6372439b832d141d0f461e88df91bee13c46f343d187a237ac2728de887a3137c26e8e048683365c6ce84df1b31080604593ad03aa03646d0821b0c52087410080df0a760d046a38d4f087a09449d48a01065a364a1a0d3ad043618a410e80bb1a8e10f412893a91376364c1968d4e8403110c314843d0c56086403c80a300ee01d4050809f0686179c6268b3d106d022e9d680d91b42086c10b821d07a2136c10080df0a76040c487853d060a022c128802f09560d043aa82db0bf623aa045d3ad043a085c10080df02060c146d0853d121e0f4426d80d90432022c88f88ef065221c425b87888117080406f93ad1b42243c1e884db0a7a087410b8103060a14ec06c8443043610f41a185fb011635c447988f5005d022e06c83d109b636849d6820101be14ec487853d043a085c08183050bf6022c10d85dd0956244401745fb8f8a12dc35b420187a2136c9d681d501b23684314862b00f201dc05480a700e601d42f385fb033e0804487853d0bba043a2fdc43d08860d0c10c8abd14fa2a9c56281a5106d0f4606c81d507a2037c0cf843d00ee110c03983430bf619b403c86290c5601d42f38da1043235e43ed8837158602947bc48379b060cb46a647db9a6214dc56884e709fa37e22fdc0790c5218ac03a85e704322b8455e8ae3155602942fd8a808cdb0f4406f8da10bb7221403c85da8bbb087410b8103060a036425b88b087a336849d683d08683368410e821702060c14487808b03aa036469883411b6a37b425bc69d106d0d9634e80450fb507566d081d5095617749d680790a2a43cc62191a101be19b41b2808b0dd607f21b2c0d90bba075403c851509564eb4879821d043600bc33680df1b4214f429d91a109b2177c81c8441087a0f741b28629029e15844428d9e86cb037c9d686db03fa053c6cb8d9b04320d9405b84f3133a28cc49b81a31afd0d9621e84430686271c4dd84f315a107f606080c304060b9a0eac0871a260d946d093ad03aa07f406f853d118a12dc06f80d91b4218a42ad855d024a1cbc4878340918b0864314821d0aba432c09a44b79ad237dc2708de883fb4ed40eac36503fa07546d08443087a14dc29d820101be01dc0398343096e01cc6a744b780ee376c6c98fa7065a0284570436583aa367a0fec1d501b218a426d81fd0bba147c29293ad096e37ec46283651b9615743aac62921961d542ad4365918a087410c80712456357486583650269231603b80731b9648ac6ae44b7918a12dc4e4490f842e087448744b7814612dc06f49c99b42085c10e93bd121f0c7408148c5a77a136c06c8629096e436c1a048b19bce370c9158d548683085c10e8103060a086c314862b043222c401783410d2220dc92e8efd0d72458445489130d6e447c4cd8f9b0ab50d0631482191bce36bc35c86930dbe244c45487c51336447c6e183410ab522c610c82510f86447c19488710d2620dc3c4cde70f12370a438c6290c5649746d5878980e21e2241bc0451f0112de31484b68fb745941c48f9483fb07f404387db1a2e347426d80d91b423a446928d228fb714943ed8da101be01cc6c547db9b4218a4023808b096f053c2ae41fd9b4218a42ee80770a4a037c02381fd0115075604381d50a52344a0eacda10d3e12dc9838da1110a12dc06c8443087a0d140ea85dd00e64f2c3ed883710e202843794871833e110c21b8acb157a0b8418f4837833e10dc21e83050de602841718d8e8f8b37a40a18d548d6f3bf40a18d508bbb021c68943bb808a1a7486741d581b2021c6d080df0a7a177402383bb03a917766d084b70d3e48722edc62900e6158a25bcda10e6e18a44e441d59a3a347c6918d1b1a2e1374748408b842e087438c8102810f368404381d509b62214045917b1b4207540458537232d080629d819e8117021c6d086290116037c03f88b10401084603f88ee8117) (ReplayFast.packedGroup 6 0xd4c64b51a1a34241f28d3c7150f5946860468e1520763854665519f91b6206447a5197a03a2aea8bec07b03990cce239901d108a0ccc42651718a8645ae29f8053225909163238244a18b19249bb50818c9240c2820c7d111b540ee1a98ca4a06f120c82746ad8ae61584395868b0e0a1ab429f42b9857238bc78682bb1e5138668398c38811b02346c5cd8b0e2e3aba6efd041091d243e31d890e9aff35fc6824d8f8f7e4da21cfd353073e1eb26c5c45d1c311e9e0db924c8e1706f498c42a19bbe319c2018b7884df363c6338357197d023622e808d08261254209845d087210ec97580c8811b0a8420a84070f4e02348399170811b0a843d3848105f240ec385871d0dfe4b9c3dd840701b240dc1c88371011a435c86290d0811b0a843d3848105f240ec37f80d91b164b9c3dd8407082a04dc1a2911b04de01f48b0917d011a2e1281dc45d20751e9e3d38c51216a1eec8ac47a78f4e46521c8c45d072245aa3d3c8eb054210ec24887a70e2e46523d3c45d21021e9a150d053054109be17c86cd1b6a117486b86d504de0c82150c45d22020a8470a901919f138363b7819d1c1938563dd90b485430a84639845d0e971eec70f42a187620a8470a919485430a8497b86cd232a1eec38b874aa32b0d5c66551898e5e0d1a8a8c76f22c543b63b8820a8e271c4c37e868a9c2b03248768e1507de3c340a182b51e4a1d2479450eda2a2453c8764e0b88fa18f4705933ca2fb38e481b82c1072238aa8bdc77119e9407e23e901e9c8f391c15a8e66a2eb0db41e9517197e62d046e08c60a2d70c542225165848201ec8135161808e02fa8adc42d047945661ab8c72a17342e488f8324a2a32fcc8a7c77304154536267912ea267011c060512f8c8a156a895c0730186449e00a8134a1db43b46074ef58c7611f451981ad1c150ab615682c3056e3bd2156ce2d055a38aa15cd12705720adc71c51279e2e0b3c716512588f64bba876c27d21d91b5e0dc87db07ae1b5c151807d0479448603a81d2a2130fc45bc510790920f02881c76f0f6d407e17c834320b20414391901f201144062418494a1e70d241a186d321df01dc8c950ed87de3c3280fd01f267941b617c848920d9436e0d183bea197067412050bf8c7a42c2855c1010a85427691285e6a11f3e6461a4fa782da3e9a843c6230f6542061ce8320a0fb3874757506d8e5e41f2825c44d08962ec281dc321073a410a81cc42d204d40d63df86b69c2f1c8c70b4fa781ae08827cdc5b30a7d3e563df8f3286670ccc3d84e139c2608927c8c43915a13e163228c4c9f031dbc39187b69eff15cc3a74f7986021bf2777c4cf0a593bae2058eb186da2b42757c7bf21693a2e2308e189b0f1db46c34e6f8eda410a70fc7150f5538762308e1b8e2a38663b687ac9c2f04149bb4e1598a204245f94e138c3a1eca6bdcd7b11b9383e267855e9c1b2aec705d01f0469382655d92990469381e324872f02664dda702c2551b85380e99e9081201138060dd8a109bff19149bb4d9d8c7a36726fec1b7240d37ee03980c29ba7374c665442d825e44aa199c42d06660ef26fbc479046d37ce09891e09b9b086c1b79036825b04b46e64df183220e926f7c4bb2739064e04082a2830306040c9802e9bdb10041f58b709bd310fc1a24de788de100474388f49afb1ba46be4de588be44826efc3ff08022d026eec46d08de303a6ecc191075537560e482409ba7042461c4dd186b2332a6e7c43f086a110c1cc4b81970206b45994dcd824e00ba6e5c241207e074a6e4cb7119ea0694612475b86e21d6a6e3c3a70752015413a4dc593da27c43454807900e2182539ca7314ee1a2a6e1c36f005d36fe2b683ac9b730d841af8c469b6b0d146d083489b6342442a14399a0920e642224daf88de11ac6124dad86b20d7c63e4dab80a244b26d0c07d2325367608482369b1f0d841ac8c508eb31d643454d8d80ee0a7a6c5c2f908ba021c81d831e860706741df40d381a60c0a6c4c35f1949361e25d86170b79361606b85429b07065c1174d7f86c231ca6bec28f017a0bb26bdc863091d35e630b935a9aef15bc8594d7388c604041924d71890e11126b7c583274135b622f92bc9ad306b431d82349acf04041174d6585fe21c26b1c4bb0b793586393872b0d15357617c83209ab71ca4396868a9ab30afc9444d578082499a3c5c4dd0f150f0e27083c29aab0acc8a8428580c60a126a9c2170c59354610b93889a9b018c9fa4d4b89da4fca123c4ed048d352616092829a8f01147c24d458d7245826a1c2d522e934fe2798eb091ab018c46a4d3d9a1e0f42124c69b049134ee1ac90be847300dc11c4d3980ca465214ac0a5052934d62ca937e9a6704749b64d31806a45aa453c13b114d34b622892be9a571174974425b8082096a163c2c72479233604288cc9a5300f48f84ad38bfe3a2a2b5c0690ad52aee31e8ad2946711dc55d48bd8c8228ca2edc0790bb51b3e36788bc9a4b01c49454d2389f245f2690c07522490c6602883189a3f020c9164d1d856a495268dc4832429346635e833123a5345e10b904a94231924508431d8d560c72687c4ab21e5333e02c8eea8cf7116c33d4c4f85c24a52626c08521dd310e02c9106969b11f4810901d169930ee2419390969b18f456982350ede06742f44b3d8c864a9a576c62f08a2)) (q (ReplayFast.packedGroup 6 0x1d5a9e0c45727ed4d6e0ce8a10a077437491e479987ca0e2a35bc79904de3dfc22b86b70f7631ca3cccf7f0f32023481d8bcb177e2e5423d8d9d17d2408438b8859268e2f6c88cc449281940ee7bf84650f32023481d8cad181e114423e863d223232fca0688592042407480487b525de04143918cc70d6e3b948f0c5730f7d44668a88ccaa0771e647bf847b223240ec81a87171b3a206446d8137267a1c8c1ac91250bf615cc8f08d00a06b119481a503ba2a20424232820b0ee640ea88cc79922320d6461651199efe44648a8c717268d44663cc8c38a07733e43d8c47f26151e668a88f7f26b6086404687990f622f2c668844d07d61dcc9bb885910b64074405931319ca187438b85731b0a08923d8c46508920d6465b83e10ee64ddc42c901d262618c435b9043282a1efa3ccc46527ae02345ed8cbf19b233ac109845106d21dcc1f3903b107a231c35b872120861efc3ae838d071e1e643cd825702ea1b6c2f8832116f20bc488c87b0a6b73dfc243821908ca41249e0524988ca1ada3d8d2490f611d4e38c85730ea51ec651987b126b63402a0dc3f51bbe34b297fc24f04a20b9a8a8cdcb090645443dd9158a2a345447bf4dcb9efe4bfc324845720a2120c10c862d22ca16546e5541984ce03fc191541784323e629e0c2190c9218b448290430e4216642d393c10a89505638c94138ae64e1a9e0c0ff01da48d48ad5051890641429d9c1a7222d4bfe7bf848308ae4c2a924c7232491454622b849aa0771dcc1994f7f9efe2ec4623903b25fe41cc601863d192e11c40468c8708a24ecc64893c11dea123c65088590c8a408480e90bf046a2aec5a8819d22a14ece64b808d190e4a343979371281a04149d98858a81b11c49e253f38e2a1e929f8c859203a4bba97fcf7f011a321c5d88451188e40ec24093f519224fc4601928b8ee64bfa7bfd3f31efe0d7c5ed4f7fa7e64a2c9f9903b1efe4fc41af8453011a30b466c8ceb0ee64bfc21e940ca313191c8b14f7f81b6114c9f9903b27e23dfc1af8485051e02346168cd92312082c804876f102a206440588db04424cf40ba872316f20d14208920a9eff4fcc3df8f7ea80f408480e9009267a0414a0353e98c7a4fa27bfd3f320763dfc946541189524acc9c6540d985a33ac77a8f991a013e5620e8f94a31304148c44f7f8e2a3dfa9dec2e7277a0bb2a05c3f707fa2de2a03c723069950161fb8c2ca7f305d411053f3a076023424093f317422f2c22793f517a648b497f907317294bfe23b83e706d2085431e8abb04164cdc46c810505e2212497f8342a7e74fcc9fc87bb2439500e3ae87aca7f34fcc81d87bb011a3394839845304261eec61c847d0c7a4d5c67c93370616021c9fc540189024ff622d8494a7f330e467c8ef5240d4fde240930aa7eb120422d930aa7e74b1c81d53f1a0e640ea9f7c2f104f60d0a82ed05d04414d1e3dd9346a07736b422d874b20754fae23f840d092d40ee81d8cca8ebf1d7c3b0866ea75b1d749d653e9a45a4c4a9f3c71522e14f8e66c840116d14f861f58cd0a7b310c4813484f890623aa420c841109d440622d9100a7af11ec23b8cb6a7a30a3c82653cd9b523e629abc485051e10349e6881911b62aec99e876f0e464d5a9e6c40d08fa18f48048235020a06749e5c871087e2af29e3c72f26e14ebe24293aea3d347a440653c587ee123a9e0cc9107c2325a8fec04f23f94efe1b98abc86770cec11053bd80960d2a88bc4770eee445c51947cb82e205dc3e553bb860e10ba9dcc29906854ede1b98444a76b1a9413b53b3a04240229d7d021203a382421f8e02a75b095c1c6539d9f3233829c4c1c126ff19148b14f7f8e5e3dfa9adc647037616549ad537788d6123a701c47d1c054d6e3b785e89ad311d46b4534185e20c9298ccf9919e94c1e4058222a5f306b431d83bf25f208d2975c325064246560289098a2b345648ca8c50a53312b425485b49b8f1db46e343a580a2013c1d2517b8ee645ea8d0d0bf17090236046907ca32f465c42c408da3424ba4046929908264872268c52d0a6a134437652e9890223aa96bc64912094b0680e9312a57f1dcc95d4dc788c2371c3d652bd875201541d34fd58efe3f52959c0290036040a958c63d08fa08d21dbc47d076d402623e9008a3a715e437084d10a5d37b66f692b0a213474c02583a49bdb37b488452b19bda33aa953c48f204642fa94cd1a1221b115488652958e5e4dda383c4cf0e0d4276322909ca51b3624682528b9b7249d464b5289834e068c61a52878e4604141a35283a6820d1a940c4bb0b6d49d61ae8c66a4d335ec3da526785fe035292ec25304a20d1292ad33d08fa18f496051d3874a474c13a52498ae61d32923cf790d1549161498346a47b1cc4399868aa477165430484bb0b6948e6391933ca46b071c0e1802e877311dc31e8abb077208d2916c77317a54876639835d1949484e38a85faa41f38743df52079f32342a901c775256148062ca853d0b7547e63b98f30911b22342e4459d8b3a18b281cc649120a40e26f2c76d1bc947c640b91e9900607ba8f2c1050e4637fa8f0c6450851382631e847d2042407470451d3874a1abc1d441d38106074a356c5730ac21c9c3564d7186da35c28d4d1c11b3936b66d691a9197d470640c842e9b8f0e9c3558dc6a35f042410551a986b2) (q (ReplayFast.packedGroup 6 0x366c0a58d12a937093ca4d54998c0252626c1c45f1b0552962ff94a497df16645f754a58c062a223b3c3710ecd528e27d8fde9ae308646b854a18e2e3a2aa46c32f2919527e31a8652a93b12b4343867d0efa17baa2cc44d04493fc6a2c8fe509c63fc2a4dc253064151dea2c8e4f28cf138472b545989de13ec7ec4aa7a8b22a9c1b09476954f519c55354998be62a2aa4bc6ff010d525654e8a9506a22a5aa49d49317560d645d2549386be52461a98bb8a91f17fc4b8548d8d7e43aaa45c77317a152264db948786be270aa42d3991535520e23087650f59221631a88848303117c70283a9074e093c0c05481833a204a0dac599036951c6127947091e751fc479835111d951fe1af835913a951f62ff8cfa81e703cc0174bef86de2fbaa3dc6ab252506d61b781b4a8f304fc0a18e34a8ef2aa41ad94588ecf1d9c8854015802a004c09a5475a1e23532a39c80b044951c612882e4a8df04fc09d8e20a8db01e402580c2902718dc409823495eb322c57a9385179d51ae0c6817d0859517ea2d945e9cf751ac73d81451c6951ae0a4814b1c4151a621f8435075945d603d807d22e9519e1af8beaa8cb0d4c65e54638dd243626e1d0491b861112a30c331065a3c62a2fcbfd18160d4c55850ab8e3215cc855545d81ee08b2a2dd45b17ee0d64554545b86a20d7c555466d8c6e11bc336545997da2ff41ae8ab09f9f11e49ed4fb39f660cbc7e7545788e64b82a2ac5f5169d4e0631b846f27011416300808f0ace1412a29c6330b9151460919392a89f048c9ca544d81f2512e2ba8542a07740ec2b05443816e057aa18c48711894b7e23c88f4a3433394a219431116246846398c3919f211f431e83e308b64adc96f8ccaa8930f8c96f4d858aea3612995cccf2656511e89e8546a88b103c064544388b611fc24d5441a15e1ea2a1fc29b0e660d1aa1ed08f06d24bec423543b8bfa06948f888f4a34303241ef840d083250c445891a0a87311dc85f54378aba50d62b094338e121b4439a48b18c92120c458543186ee2c425a6c595169950be147930ea8430da497d4dc9860e1f220c3c1871b914a2623a942082a300e40a8517d8132207c8674387a82a0e1c345512780e6449c0604b81a85645f20c3d289170103ee07d8187045d502e20e8f32a7c7502c9f1542d809602faa15c025003e04d23acc9050eb218b21c3c387005204d2a11c255005600840e783dca77f0b9c17280bd0dd54d6e20b826b01620b9297cc47525f104c60988346a5cf43fc9de52b9842608545ca521d830e508a8acc1b3277d432e95c879c9bab19248654dd1835a445a6bfc3e308f64b7a6b3c6471ba9125e2318d6686ef125c1bb8d7e892f125c1bb92e722b13676228928a9b1311ec6ce46fb98e6096465246a7a65644f46218544892f0ddc90e40d38df6034a1bbc2a9092e0ddc0468d891ba21a9c6728cf9089250343b98859203a211455d889126b630e2353c2f926364da43538467042e384c2429049088a0dd453b923c9ba3374424b542988920e3a6c4cd89092d509e0ce8890a84b19145a6542381fa08a2843c1cb14210cce80e908706651e9e21687a7005d125e24b8377251b119c70f50bfa51a42faa10c8171092423a98cc41926454a3640b884925194bee179844f0f914a363b9908ea1b71c646b9508f86d20f9486d4497a51a125c6824dd3820a157a24bc3772492119ca118dd30902125c1ef8419011a423c60d8cd11b822da2847c217211e4bec98c8b51089e4a2a98cc36908fa068c85f881710924b2a97dcb71233e4c62847cb33184a0da49d9908ea343339461c8cf9170a46841b4847d0ee6068c97d4dd3a846374a8cfc47d233e4bba8e0c3e5071d374e0468ce519f20da40468ca51996374c6728c39089e0bcc23d9009042a4702946d24906ee50849464e0d890a0a3c23e863d157a38341ea542388b24faaa10c4590769507e3249039842e412468b903f20714eae1b4846b26ee4eac1de46b784ce1adaa0ec28f08221f6a9a0c0d7268109a613482e6a82b009c0108134a7c315347914f7f87ca0efa670c6db01120ba2420c17508a2084c420838a8d6f03fc18f43779efe1adc17c808d06ee1bd2421c3e126ed1bd6232872125d6410a1bbc6b71efe02341bb8ce10dea4a9c9f088431796306ca02ccd1089a4fa69e09376908711c4224848f10b2407442193e91729210e80e82f91086380c55d843d0ee64bbc98c484388ca0be439090431aba0c943ae825701ae210a9f0c08d19b22f6c6168ceb08a23bd49458d0127af10f47cc46f588ca0be404688711c2648b43918b95183626a44d68c2d08a211c4a02848f10b240743da863102621bd29e0d01720254a9e95393e119b14a9e1fb83e719d549a623e92a6a48f0dd41ea522d851e121480f511586d20e32709c28f090a41626e5c47124d1338683986b686ef1adc7bf808d0902372c1bb8bcb172a4d5c23e901f17a648b413d836907ce445455d437788ae120404693c106ee28945108c1b19a2407c3b98ef50522082c67081050c8a446c37ac6f50e42410c91e904727ae3572701d021203a380a1bbc45105f21bd43909043208e35743ae80d701fe03b412b8843203e0a441498377251629021bbc24f04c200bc2228377247a491a421c451184a11dc1b483e70ee60e3441e8843203a1f4470953d784c2) (ReplayFast.packedGroup 6 0x3d462b890bc9a6f190469b4edb8c8218b21a0c4ab09523d4476d83411b321374a824edb9ea63d4425693e51db6196c3164edb895654345068edaa7cb12b432e862c9ea73d442558f4b2a12137ca828f629ea353c425584a91e7e3cd46cb84e529fe3ce2506c4db0cfa19dc2558a0d1e82543c7a54a0daa22136c27184df1ea23d5c7b18e3f0cee19f437886eb27ca0aa417182e105b61cfc7b68f331e163c7c7b8869514193d46a8884e309b619f433b86f10dd63e1c15487490e863d4c71a8f5105c60b8416d86951e4a3bf47898a0d808a01c450694e6aa23136c33e867709523cfc79b950f8e921baaa86c4f109ba3d0aa85c4ab0952542c79a84e71e75542e26e84f31e89542625584a91e7e13747a5550789b647de33e86770dd539568fb84ab0952395472584e51c99395627884df1ca947de27c91f6aa0b53cc6cd94ff1ead540e2c28540aa0302e429654fd8af653f29e4c4ab09524f22a78d50129e212a432e8d97120954062548f36a9ff196c48254fd89561924091855ca9f711c424754f9921a023451254f781761bb2a7ac75d0b7553ce32f8da90cb22412a78c4a91e7d47de25584a909fe13b47eb517d8d2e45f21e3c3c723ed472e03b91caa9db017c0a08501012d476e03091daa18f019401b90c6a3b700dc0f082c301313d3603191db21e23d32a70c45915c13d3634a94e09db753b47ac8f4d09ce3d0a2e1c6dd17e917062e08edb0b8a3d222e0c5c30b823b72a77c0f9199d53b6a768f4f09d63d02a76c4fd09ca3d12434c86924c553ae2b2855ea9d31a4c1608d4491ab1b14274814b11a9539e18782bd219d343e02c8d0f2495476603182b310510aee15d86bb02964762a72c20301891c0e03a87028bbb0cbc2ee54e380d6479aa70c03f0969537e032803503ce026293cc6c724f153763a286eea9b746fc04c54d7a0d6535aa6cc87923cd535e34884fb2309476636f91d9299528d63b98a34806700cc0a38096a46f13ec91b54d5a1a6479a65ac771196928ee3b88a3aa05f1b14155856b205e0eea885c45b2215534e03b82d70185534618790ce811701a415a832d0115533e03b804b05a6030aa56cad915920d6c582408b8d76022a708c0491c214dde1f59376a32b190c241824084c7010434d8262a2fb0c3c15f917c873b0e748ca51b380ea01248d94e539ca652b472d481f903e47fa803c551200d3ffe2b58d5f0fca20b27f9cfff1fde3f742788ff2a95b3f7427c8ff29ca7394c73284e31fd5394e26f84ed1ca53ffea568feb09ba3ffaa56c4c509ca52b2a66c0730181476e01982b323b526e601b89b8a997018c1598096a33700fc8cd91cea95b3f8c26f8feea92b3bdc78682af1c5d1bee37d8ce4a14b18dc32990a515754cae30186549acf120c6b35171834611d4409510b8f7a1ea2812c60720492a7e1b493b2952b116c3de849a952715dc85e475988ae1ffa3a5c5ff0ca91b8e22d874a870318bc1c0857315490e0631794cd0c5e0e0454e845b0f561eec55243818c5e1d6454a835106b62a9454b8a930e2a0e0437192048eb318bc3ac90430e421db429f8a990976112454f85ff0df9424e9958a9b84b23bf2471c6e30e991bf632a90ad28190e063ac87150c5e14fc1c085ad09762a7c2ff8ff91d162a54621830f1df90e0631788e711c61c5429f84bb153e130c2608e8b15321d648d390430866111c21a845b21262a548b88a9d1dfa17fc1c0876f0ee21dcc8858aa115361a2c49b86fd15221c8c6e4d33d214a19521c0c47107ee188430e931311ae23643e7879b070237223acd4cb295a159431788e311ce2a9438a853f0982533c54894950eb219143b88aa08eb31d642ad54cf8c921d648f6549591c6239c10581050abe35843978763234e410c22d9494a99b1c5455254cba95a15943178aa50e56156c2af91ed0c8a041454890ed154152b62b2862f2996533436594ad15495336a65862f0aca238c47394cd154a1c542fd853f0982533c821876305f9533e8b894791d39533647188e70976133c29f8aa10dfe1c6c384868b215e165c2da80870c2e18b453c8649233e2a42a65c62f0aca238c47386d10aa62a943acc7150e4e14fc85784c1234e358421984370eb2442aa64c7090df9531e38d87690f59531623e92eea78b11249e254c38c6617d432854c188a2088a9d3c07d279d3a7674e855ea4cf11ec4424d878322361a6bec4111af90f0e03283c29a9700dc6a54d3f856a34fa8acc41122b1092602082489b771a846dd4f7988a24e9a095c12b24cd1cc63988f78a97f110c04386ff086e0c921cbd3a9072d1e2692e8788821b019c086536b8c8a4daa9bec63d26f94cde23b93368f0b13743c24ed3833a3b4a335c07b0cd5428625090a093931dd44e454bd934617dc48d54b3889a52caa5dc12302bd429e31a90a70ca152e62ef9498a96f393c2798e62a7af4f5c24a54558c065152a5ac45304494106820900ca413094490454b39bbe08920dac17d036952c60848fcea95f11bc47a48c988de2322a56c7150e9937de0848df6a9571d2439e855e8bcf19142f3549981061362a3cc01d0026040aa37c6371012202c810889d046e050c3294e23a8de388c0a28e689d3b3b9426c4b07a9322a242fb8b068e2751e4711814b1d390bf634582fd0e25519e72794671cc552a631a9312988331049c28b9aa94f)))) (q (q (ReplayFast.packedGroup 6 0x153c25490228ed719043b586ff010e2412968d47311394ace4da8949233e29c251dc773147549b623e90a6a4b312ac2548fe31fde1384800454f8ae2153a2ddc4a9095a16942d185ba8a9f19f434187350a9e279c2b280d90be2195444d907309564df44da4ffd895612a47fe4101895204042a051c989561924099855ca1bf12b42548d7893cf1c8c341867d0e6a279c86f90731f7a19148e4933d136947264da88db103212a4256847d14e2468e47a8d791291437e04e8a6693cf1a0c33e873520e6199c06c809d0e4612a486f89a112e211f499e862f2152235c2b28d5d101615042a280d7296a279a86fc67d0cee12ac254856f0a5a14aca7b84a9200e408e390853ea00f12a4802d2b30a81400e22c84949ffb3ff42964e599cb2244a123c4ab09523dd471f8f3f1e9600e41234ffd8cfa19dc25584a90a5602f43764ffb895612a42bd852e9fe352bc81193c29fd7542c25584a91e6e3d042708f4e9fd3443c8684a0d8952283479f4d5d9226159c5334a7789521cfc39b853e94e709640874a6d927e4da49a985b11ec52996856848e94b326b4924941094831594731493f8c0617d449f4a25890e06e48ea4a0b8956191c0dd93972939273e17086f08bb307042f540d9939e17647de80d88bb3273ca7c8a770bb21eec7f48a588bb329dc94689cf0bb127c623292d092fb088c405885b29f50366a7c897d01b229642268a7714ca12a49c680d70442202c42d940c939f29dc4d6c58b1cc524360c88eb08bb325f406c8a590d0619f433b8687121a0d7c9248dc48bab03dc6c140d98d0e19dc33e868314e64d1c38b85d507be176450580d9144a114410f821314ca00b400d89f105e626b420c840d033629041b4847324da12a425694f4935b27c4505834f139d17662ec848101b223ac8d049458e2e35722ecc6770d0619f434387bb14e5036606c89cf08261756341867d0cee1a1c9918a7281b30deca7c8eb1095212b40c889451d161db42da86ff01b2175445889ac8bab12b43168dc1233e2904536836d080e11fc2ea85d907ad2996532894502da3fc47f54ff981ee08ba7f8c16d26a53f9e2388fe69fd725f40ba8eb114493eee22a8fba9f9311841d44eb1895212b43b685ba9c8b163c9e44a659fe2391452c8fc91ff23ac430b8a649d633fec25584a91fd60fdc1f58a251d6229027fdc67d0cee02e405b8a65139e1bc436e83ff1e513fe67e48617040619f433b84ab095229943058ff90822273c37886dd1e763d147f9c4e31c713fc67e48ff104063fcc208861714ca182c7fcca410cfa12ac34384a914da1e043ba8e3d1e7a138c7a44ff39f9224347f882030c2e273c33e867714ca1bc404886dd1c713fc6a7c8e4514b20fdc6ca89051fd319247f4846f13593fae7178f2109c63c8a7f4c64514da3f9e22493f128193f7e3df83769fb30da41f38dd09f071dcc1f7827d1f6d39167ef8fc90cfa19dc011801b0d0e116c3dd92e91c52282c520907f254a3f6406489cf04ee1df4101827d0ee63e0c15f8e449fbf1a1c33b867d0d0629ca7edc5750a7d1516254872101f215127ecc41501913f5e2bd852c9f9305b47294fc18172083a7dec21712093eee1b68407075128362558f4b141a13847b44f5f9ebe3c9c1c28efe9f7306743b785ea855b0ab4a4a4fad895612a42c795009cc712a49ae46679cc63eb43dc86669f5b15f4731ce630cfa19dc54986ea9d7b0b8413b4e63813a3af47318a669d7b12ac25485770a55398e3dc93109cb326d40848a129caf17fc30289449cab120c92c4e4b8902437a04ec09d1cb2139472b8e55141a392a72ac09d1cb213ac72b8e5509b619f433b84a92a1e3cea72cc4a91cae12ac79a4e57813a137c27b84f1095628347a24e55813a12ac2548f4b09be3cfa729c4a9095a16da727c69729a1392e25584a91c963f6c27e8fd69c9713ac2728fe0813b392c25584a91caa0aa472c8e631ca60b6c04e8fb91fb23fcc729873d0e86393c8e48fe6813b12a472c8e631ca6136c33e86770dd6396426e8e63013a3fe42548e5309561d0c7f9409d9cb2398c7258e550952394c16d84dd1f7601c41718ebd05c2395c154867d0d0e3fb440e902d22de02741d8877d1ff93af67e084dd1f91398e7f88e551c96398c1708fad1cb23ef40388ff11caa3f7c15484a91fd640147f68fe9103a3af48168893200d3ef67f88e4b1caa398c16d8fbc9fe3398c26d867d0cee543a7f6c30f07753fa6187902e9cc7398c7ac4fdf9cc63f643a2874720053f6673195071eb1398e72c84e109523ce272cc4ab1e8539562558f4309b619f433b86f11ca9395e25584a923463bf272ac4a91eb2138479c4e539ca63f7c2708ff69ca7139c26e8fe49c9f3fec26e8fe89c9712a42558e4b1c9e136c33e86770dd612a42558e4b1caa393c3a48e529c9f3fc4276850309f23f6a725ce551c9639643a48e571c9d396625484ab1ca5395e25584a91cb2137c2758e509cab395472b4e4f895612a4a334e4b8cee19f426d8e4b095212aca3b86eb1cc5392e33b867d09b612ac72584df1fb1392e25484ab09b619f433b8e4b1c9e13ac3758e509dc312ac2568ee09cb3392c27b8e589fb313dc3758e589caf12ac2548fd91c9e395c26e8e5c9fb312ac2548fed09d213d47ec4fed895612a47ef84e31fd949c69388f30a7cb12248134f538c26) (q (ReplayFast.packedGroup 6 0x192433b402d9c26254a00dc62f11c200a410f801b120222744059375005a24d4489900d23ee23c2016c64b00523de449d89e31b16286a00dc5f1005a006c72992990eda066a482c0290c0624d2480c62f020212ac48248e18052008c48088e11293180c49dc401122718bc4eb90ad059d241632886550c6215942ad47859d5a22723a8c1971d61176622485d88d07408480e900b1f724c4a33bc029126a26648d18a528bb30fd4247454f89124a82201c64713cd008e011876b01b1091e2b28d36804726b4325802300521efc20140238052008c52586351276180c9aa89710c5e2bb432882471439100ea848a0c859f1134a7d40238a9e00a401189ad0f7d008e06c82cf0046163c080914d120a1d442948f62859f00a401180bb1292297c20086831e65091e44e880b23ee4032011c2470052153c01184db026e19f4343877b122616fc478920f020212ac2548f711e7e3d2c71f86bd007201949ff887b0fbe02542018096848f12ac254898b1e7e3d2c71f87851316153c09b84ab0952176412382cf0a61091e33e86770a461bb47b182a9048d176626d84ab0952176429747858072019409b858f0f0a3d5a4c5c0230a9e244c4788029241d244e0148137095612a47908f231c5e3ccc01c80650f7e163c3c28f2491e323c4014840107fa286a478c029126a0fdc49545d98052040433e8677095612a43df86ed1ee23cfc7a58e3f055223c2167c0290a9e008c26d8101095612a42c785230f7e3da47b88f3f1e9638fc79982cf007217622a7c1010b1a34da0a8c2c302a1008e0148023084638742a74683a16a108a2a7c0230cfa19dc2a74023a9fa008a2ecc6bd24e5008e154802309b604dc08084ab09523dc479f8f4b11e238fa011c5d91c8a00a401680230d06073c30687be8d071a0c16c8ffa8d0712ac7138ffb0552136c09b8101095612a416f86831e1e38b47888f1911e300e483c4683820212ac34188f11c663a4471d48f1820212ac01b89b90fae40b48c388931e8d1a0e08084ab1e0a3a4477d45d9895612a47eb45458c8a2812014c0290a8a23c2014c02913ea244a1c3c425044900a6014901511e100a601489f50ed6437c06c402986f21dac06c85d90052395c49f860312764de448f40298ed603641bc89f50052221423e89b486f3086496b40298cfa1a0c1bc86870cee00a41c3876f0bb20404255802d0046262c2b186451476073c2ddc47f23a900a62ec837900521dbc2418219095612b44c589d31476191c2dd85e493a7101c84a4029890623c422b867d005a008c00d802920fe4c2c904498b8ed603644fa8949130628a43e2c63515d90de64788457020219f4011848105f241643e28219131623c417c81010902115c70983790889262e8c983c709291f1608088f1223604143e245d991e204042ec8db520b11f163b580d913ea1dbc4c189b50c5e11f43b893db14e217c477045d98bb227d44e989f5142517663e289f511e2115c3b580d902021a0c33e867709561a1c828838721be17643b8937b140917664fa8e590ed603644fa876f095626d423c87730ee24f6c5228a710be217623e2cdb513150de6016868706f21c843e24db591e2115c080867d214a120417c934f14ee36d2852c8f10cfa008c3ac907e9317262c852867d0d0e30ec3bd50a5820223c482c898b0cfa1a0c3438677070e0404255937b0ef541662409058866f3c747b783371d45262e4fa876b01b20404341867d0cee1a1c854848109060e1c86f8f1d1ede3a8c19b8143214a262a854c9f511e2115c080849520b2106450989d386ae274a52cc1010956296207ac0f5063d299e301939894b316042af49f5a2a223c63718a6713061dac06c8a592152252431791ed113a202c7bc89f511f223c4229822323ef05b47584feb82da088a4fac76b01b218bc7f5856513e947b67f585650ed6527c06c51d5880e47528dec6450bdd468e23e88f494cf3fac2b791a3013a1b8c53351a39fd6418c29d8459201e16c43d64fb5a37a0af416082ab1f6929669a291a30f7629628d1d0a91fd615943b580d9268a468a8e4c5f52709468e86f91a3122546a610a847d2351468e4c189f58c6a194c44e880b271627d286fc62f130542a62ba8feaa00b080c0fc85ea9fd712ac2548feb2152401405c86170a59401625490051fd6437c854519b895612a437480bd0a5d42a63718101095647b47f5914d2565408e30180d89fd71b8c53386e323ee3faa7f1c63527093eb634a919a8ed7199ca79876a9dfb190c24382409b93048449b4a77881e414a482c5f11f5a24fa080c905020212ac2548a771b9214fc2a087391fc63fbc80092590d721a448038efd204615b225bc30f096d408e15492531d6a22a400094d4a00f1a4402282c11d6937262b981009abb041492a49e782424f92482ca41020115669b485b126a5153e3768ffa82031c8c341867d0e6a153c8e489050ab204044f3876b01b1279e4c189b508fa18bc8544559920a19f434187350a9e47244da89e70be21c8c25585590aba19046e480d8920b19f434187350a9e47244da847d13ce17c439184ab120a15642ae864101b235744c1862f214d3576341867d0a9e12ac48285590aba190406c864514e212a42a08735239226d423e8723095a03dc6ae933d11b620648d145598a9e19f434187350ab204947de9006920b) (ReplayFast.packedGroup 6 0x33b43038cf71ada3f9c669422fa68a08bc47a4ae18bee069423e8812845f356c6138b73045e33e45708b73045e33e422c900f02da4cac6b68cd3113e200c44d90211ab6309c30183fd03e604fc804422f96e608bc6ad8c27233e33dc8a1865f1ea108be117934516e508be1178d6119f108be11788f5a63a2bf2117cd5b184e359c995889f1006226c80e902103b203241ef8459042e11f4804933d11ea04143918cf726f6135c2678cf30c02023c9138ee503e639940b6876b045d359e6ad8c27263a2bf4570c47d0c6e15942b38cf315c208dc47a810519ee1914267855c95c318dc81088191136236c99e8723229a33dc57085f70ca1358632085710cc92a6e1388a9a967711641168b3b201d356e2418459148619248139165133134de2fb89c69a3711c420092ef18ab405c1674b3ba32a006c68d4b398c6e37da2d3d4c70432192431685970ac2157459c86f90b4e1eb259cc5610aba1be429f4ae18c5e2f5467b8467233e309c538c483283d29b626785e694c711c42ec410185f241d41a1904702020c7a4bec44d12f9201e0f98807091d297e810900a94b311bc8f8823494a711c44424a4b89ea00ca053c0b3014e00ba522c2b31125290601c84f500c648fa51dc31101c1006e067804f003528d627c92229463409c218822c94531db49008e8a943b190c233900f045a4e9490a8241019e006a432c05f10c924ae0ed892a94371a7449590f11d65285668e90fd251d1be637c86d10d15284e7aa8ea3028238f2506c63d08fa408480e90090f6a041439188bc837b06cc0de80f294171a7ca6e401b803640a2502c01b1acd060600d818085fb006c17e49f98036520a4fac01b1c0927ae00d946a93c7006c6e149db803651024e9c01b2075272e00d92348f4f006c3d349bf803637f24dcc01b24791ab600d86ac936b006c6b049ad8036456a4d3c01b1be510b600d842c825b006c096439980360e624d0c01b1b9d266600d8ae08f13006c3c4499180364fea074c01b01d1262e00d8d5a8393006c0e4418f8036063a382c01b0e091d9600d87649307006c83b40e5803603921cbc01b072d19ae00d866a85f7006c17d4977803642ba345c01b0d1500be00d802e92e313d4931496b85ca1bc24b2c4e72482538a4aec1531bf5136603c850b1f3213624abc14121c9254e02a8f7c929f012c75e493fa586493a49dc7b90ab24bc249ac01b29c124ae01b80610131247e0a1811092334234162490d87d249a2484c07705b64732019cd2921e200ca482c0631371240616b94e491e326144c4834f130d239e35c927c91c313a4863480f827e0c3c870476b82aa44ca3a8c13b09551a1e024807503ea0302341c6710ef5059e0b3903f0862403a333c46f089a18bca3782248b530fd47f844ad8b521502192c01b064a0c840679082874b006c24282f906da203c6e6821d297e0e940179175277112ae160830d1b7903ce00d80e701e512a600d80ef24310de600d8e11005e038c0cd434184c22cec1fb8b3884c30ff42008c548203006c35593fa81b3006c13080de800737d400190e4813b027471c82b31e2d027616682b51c59008e213848e80371dac06c83790046006c25584a90c6a199c1a081010be202744d08683101234d4a478e5302da4032080c4ad0ea2082c0828100895b0d04333801b0ede12b4305809d146912b61a0801b095612b434347518682199c1bc801b1342182c04e4687838246f233ec4490df91516205906e86830de4011801b0682269c7f3890d13210d061a0820b020a1514080876b0bea0362080c76b01b2008c31a931311b6215c08084ab29d619522a2c76b01b2008c31a931311b6215c333847114c617fc44286550ea2159c48443418cfa1a1c3bd866700461dac06c8101095628ec3b88a630bfe238448485670caa226c9be90210c52402c8048d8906820674082854513d64f4440789cb07fe239a470c7710ed60364011866714c617fc3a89381020a296453847518ed6036400d862f26ce25da333c101095623842bc855f020a23c487688f1020223842bc914d004611c43b580d90cce1d4447cc5f5110923c6255810111c215e42af914d0036466c01189cb06c20d5448481251409238600d856f0c2e3ff23a8c76b01b218bc1bc801b095212b46bc894e8ccf0de43b889a686830d7c0114247889a4dda016c121272900a61b68e088047008c808801a804700a401180d88053006c01486670c320d045254023805225ac00d862f0c6a008c329889b203a00b44cc8a0b14a628cc8408a30805b00a44b586350c5e008c329889b203a408408084ab08fa402408285630c8a4bbc5294023805215947318a5e8037006c06c86672a0a006c06c8101048d006e00d8023005a180c48c402d804617c401681971ca500b6011864b127e23c47de86310c8e408c016467790b24f0a016c02d004617c4255892b123e11249e1868310b100b64828023805a238400d8029004625ac33b8fbc805b00a452f80238036008c3a889830202238444d901d25e60d7c4b2835906c2255c016895c91c3290432a475180461d4447888e70caa159447048e788e2040444d88a5203a218c979848f06be0d641b0844913b627e450a8e13137d23867de86450c9600a473187bf14d9008e00d802311ce3ef44708645121123867f3875111f119de44d90210c8a))) (q (ReplayFast.packedGroup 6 0x3d7c7a88d63044e412424383a0880b39c41c28e7487ab04dc010855304a20954175801901821f6c0c083d5219a070420284851c891016127875d1ebe04dca0a85ab080a04244ce89a30be63d444d444059402280c2f98f51140d0f56175813700320084060824f0aa6060412882550fb604dc89494150b560f4c23f837d0032009c202810907aa26522d5ce99070a3a52202c019004e27fc1eac3f72022040c73a42eb8732154ca3841818aa60e641be818108fe121c24282ea874352f44d442eb826e505421882eb28e24bfc26d82a9026e1a1433f825107410bae09b867f0cf2094412783d512d60baa1eac2510032008401380c10456040c73985ab1cd10e8637485170a4e1cd41d085ab1d3e3a4474d43a19d2e050c78941818302154c1cc82a906fa04dc128801904aa093c01383b107aa0f4c32e81031ce239cc73a83a10b6216b47358e771cda1a74450881d104a40b4436916f096a39e426d85e287430df409b8019004e060432e81031a5e094c1d883990aa6095412883d507a6111473a8e73049e39c41548e7d074239ac1c181eb0cee070432b820f07b639e48b7882b105e422c425825b06be101233bc76d12510e861d085b3227239dc0fa80450d3a388427c94752309197610b825304aa119c22241818aa60df409b801904a6008412a824f004e3a0c6d28f2f1e0e040c33b81810cba11141138ecd070637f44ec465d84a23c6c2438485282a3a842d5c8f3065a27fa2a9cdf7026e0064013837d0732102420684110f46040c10b802126a6119c8248487090a50542a980c11c1616ac71387ab0e2618b432e91e09c4f14ec3894e0b826e00640138e0b0205154e09b94150032009c08185531c1538463df87aa8aa704dc00c802702064d4c2d585b1282a085c2b7855305c61c4a2a9c4bb04a214ac29f862d0e2a1e842a98a0f28c23a92705c4670d0a19fc12891a71d421cd4a308a0e9bef04dc00c802706fa0e64204840d08221e8c08182170d0a19fc3ae846726d2469c8248487090a1efca0a873511791e8e82d80190056066c73587a31bfa37dc1af89309bfb0d7c50b4df782ea389a3d1c9d9124605d44aa4399873237f44db439986ba0df43d18d2f06a619fc33c868904aa26ec242839908b6521a3d1c1370032009c0818467026e0064013810306ba085c1a9867f0cf21a2412a89bb090a0e6233bc2171c210df606b8e0b06fa416c6fb437d8cee0df412787a3081a0c3477b47a38f4619dc06d80d720b6524a3d1c67701b6382c06b867f04a21a2424290730f464fd471d894b042e4d7c7cc877b284538ee1af8967042e09547068411126237d67cc919f149d1e8e06b8df720c6521a33bc37d1c1626dc3d18409081a27644ef84491bea38ec83989870cee094412994069c77382c4db87a3081a51fc4ef4df5826e121447947a386fa04dc6fa89d50f46121c4c3941502123a623d1c25106fa3c341278ef71b2a382c4db825507620f541e990490f462074845902d115645bc79185e313e6136c374927f1e511e8e01e87a29beb093c1be8ef7007a09447868d951c1626dc33f86790d1209541d88329090a2af41cc83d51bea20ac84587a384be433c795869b0f463cba6fad16f050e3c8c35d81450bc63ca428b8e2e86fb19fc33c868904aa093c1ef837d1bea38ec24293fd13be0fdc4ec846107320e9c3d08da89c770df41ef825104aa38ec4c39397090e39161ea867f0d121dea71dc37d13aa042409b8231282a353ca3f89df08fe38b622d90489beb0df41ef813704a209546fa83d508fe121447989de9beb0df41ef8df50cfe1a243bd876f04a209543ed8987038244a48d789d49beb0df449183fd1d1627624b6c311061a3c0a1bec37d07be38b44b68df5026e006401080c10aca035c8594df586fa0f7c716896d0aca035c73d496d9c8a394c06d80d720b638ec6fa9049011e366c2b7896c9ca7093c1868e2a9c8b036c09b80190042030471d90490ade366a71dc46108ce116c4af8df507ea259a716ce0b01ae04dc12880190042093c2188487090a505471682e525fe42dc29380c09c5b035c1168df686fb0f7c9b0837d04aa093c6f880db08aa389e1af896686fb382c9b08df701b60f7c12882550fb6093c4af8e27017a25b41be81f5038207ec4b985f91dfe0e0c764437d889e252c1ef813704a209541279129282a256408482f31d2a0df48d44e279c164d846fb83df28e1384623f84592091382e1ae8dfc9c0b06e43bd83dc9bfb0944129836106ae277c4ea89f309024bd26fbc9b701b625426fac91501b6248a6f9c3691efd373e058826705c937363b68fa89b871dcc57d4dbd884a4b424c8c34913220d0a6dac08d16111c1e3228706952b120c54a4d739d0e08d2676c2d321dd32e63908d7299270c04a6448f5842e3e62117c22f20b52016091924c8fe71224090823c845f405411780f715f908be1178ced06be324a1cdc5672655053665c8b73045e33b447a840120b6035c9a9816d274a119c9aa8afd08e22a4c85e8cf30aca023c30281f31e4e38dc4038805084210741cd839f018201e429b82d708961fcc77f8f431e723c54817814c997308bc676818919a64d5457e8a431b6a309c50e848906b232e26dac22f19da0fdc22488f527863f9c42c8cf70c7e2d326b3d09d0abe06743918e0a9ab7030471748f5845e) (q (ReplayFast.packedGroup 6 0x16ae22d81ab0e42526a2a9c67f0cf24bfca3880bb0dd50f56a2e839f829a24421c7c39f045610720a6c77b08ce16ac1ea814d14b6154c0c0414d829a16ac1ea877b08ce338450b838f102a378c5078a5a9bc728b452a89950c6e42c4115893099c335b43bd438f907e16ac1ea8ce10eba28b41b4877b26a605b480a89df089e0f9c1c74ce18ef6119c8d3877b0b5604dc80a81ce86671dcc1994b4d87c20da4a1443d58ef62d3480a83d4969b0d7c3bd84670cba154c0c0947f091208ac4904a69a6a6119c38a91a70ae63e6a507c6491aa11dee09b85ab0ef633824a2c46512891dee09b8019004e1dec90949b18032009c3bdc677020516ae3bd85ab03551dee4d881ab09021dea4d8c5e31362178c50786850cfe1cd409b941504a2042474b832f1d3d28de31794b2935328844d48a3d1fb229a24fed48906c20d744ef414d969a119c51b8b4d0cba378c4fe8485091205344a38dc1136127f66fa8b4d13fa283a6fac6850cfe1cd409b94151179378e8088b4c847704dc11d4da581b64fe24e0c3eb138124a620083f71251338633b81ce969b04dc5a6914119c125ce4b3895f1fce25ca6a3c77312c11cee39d834699c3094c1278ce1039e119418f4ce184a6093c22d831f0355178e10c85e2969b04dc00c80270206296639090431ea215c4500c5ad0a7d27f619486850cfe1a2432e8467090e1df451b873513fa28047b74a378f72387a4fec65d090e27f4500c773029927f6344865d0cfe121c3be8251065e3c722f9c5f3138d27ce984885893db094412981cd261e073a11dc23b11e5268e97789a293cb2164810901d125926f69558660931b0c441878e70900f0c346a3479f891e21743e78251049e180c4038ce10f3d26264988df5132925ae31b90b092b32d3442c494b889a23c2496d009250e4cf2490c92313ba37044c3491b93da0d4450348f78c5e25541a8895891e318dc317848f2966216443080d72042215c11b8653020a15940ad437d8bfa0df23edc25104a612243ed48df8892112c4ec47d18c6a1ed2311c0db0441104e30e92c087c71bac17443a78fa24eea11dc25104a64bd20ead47125fe06ac4f280bb0dd2073e52d83d51221073650789f306a2296a0d5c68912d611fc33f877d039e06ac240848308d20944010802b03aa104c20a81cd11e218f41d389bb12421dcc0d18ef1065a0cbc11d43a784a2093c3b983a7124a068c77682ab1de10e9e128834f04fa248c0d18ef083ab25ac344847f0cfe1df40e7848104a207541f183a71f0626da1f1c251049e26ec3b983ef1f6e0aac7c543a7869e4c8c4e841d5a8e206ac52c896b0862095412783a70902120c342867f0cf2008401393230e6a1bac50085170a4e04d42af41cf835625ac23f843104aa093c4ee81cf1382104c3b683a6839f11fc240834f13f906ae6d2896b090211fc24184690356261c4c6899313120bcc1b4844f069e26140ea891b07ca1dcc0e7883d071e05b40ba93531295073e80e8845109a0ef431181ce83ab106433f867904a2093c1f141ab9b4a25ac24081ab03aa26f44ea41d5835607544b5847f08d228dc46f83531bc6276246fc21511ee23b446f8773287906ae0ea892d12d611fc0d58a3793ba0d4c47d41ab92d6085431e81d5125a11a42468a3711ee23b43b983e706d24bec46b88470f6e0efc97083bd0356523251bc92d06a60d5c4f99319136d24b64b5848113aa27dc23f848113fa19fc33c82510d12093c3be87731e1209644dd841907c74c8c9df41d58c7a36944b5848108fe11a449689d513ee27f42278369137a07544dd825907c60e3441e901d255a27f24dec47f090227f44fb836908d224940d183e5137a211c96549bd88fe12044fe83e506d2113c41f838f02da05d49a98958925b25ac23f843d1bfa26f46fb892d233e3e6451b4df7805611fc0108483039a1a2433f877d08d237dc494877303463b726fbc21506d24bec6f1d0bf124526f60ea8dfd12d611fc4de8df683ab02dc0ea49bd92d611a46f189d9069e26f26f1c63d042a378a6fec25112d618f446b8469102a08dc23487b50e4651826fbc9dd069e27026f1c36925f651244db4da58eba25ac240847f090611a4218867f0cf20944127910b1b4a27644c389dd13aa27b431a877325e6512446c89b710921ea484787bb09224efc4914da58d1225ac23f867f0efa1d7421887a9090611fc240875d221636943dd8491148618d41278773144e0f9c6f18773089e0f9c99b83071f1536964d48a3d140e36945104df385e6113c99b4da5889e08546b1c63d1a5f0bcc99b4a5988264bfa501c58d226d280633f86790dda483420980bb28e126762c293a092d7094c12a845b088a1b8c4f98087049e212e1878d90905f19fc33c86ec8fb704841a147a389e63ad20eac251049e07523bdc25304aa115ca4d9497088919de39084652935178e2418e2c8b57115c2a9c719293510160ce911687ab0d7c4f943a1816e51c21ccc7771be50df631d81a514b10bae228941a839f0cbc3db418184aa093c2a981810eba073c23083a6839f073c4ec82eb0732154c0e789d920e609544c68e0d05d70d4c4fb41cf83021d741ea923b026e093c1be855303021014175839907aa1d7405e80210056178c1d08231039e16aa2f1c52925fd16ae33f82510d121dec1ec43a18032009c0818217049e) (ReplayFast.packedGroup 6 0xaac12e8bad1ecd219e6108d4484bb0aac9158ea300e63964742899b029e207443392631e7a14f476a8f6b05c61a5c727830f1e62010412e8ecf070a39962d98f729cb30aac7488f6f1b663cf42908f8f007a1b1c727921f1ed63dcc39b920c82a71b14155815502a63a14751830d007a3ffa659c82510da498a0fcc2ab1966396403a80c301820b8c0fa81f91e6139667a482ab1cb20b8c8a58f611cc717ac2e08c6a9cb33b74155927099670aac13d80791dbe03041718f311cb23b741ec83b315ee32cc7b7854b0aae3d540a18ea2996709ec391832f1cc632cc7aa854d068d398e1558e911e92241471e80790d7e04dc0a48e85008e01b479e8eb71ece145c76f80c105c63cc472c8edd22263e4c4154e5983ea07e67cb8ece80db01e412b827b1b4e12bc2858f670186030434988d105ce07e40368edc920b052c4828e57a1fa291243bc6b504a2052c280907924521b7c7a48061115a3b743ee801b01363b3c0ec81e910ee177c7b047a38d6a0aa42799253115641ac34887a324c6000401c8f091c7a0b4c4688f1c9ca71e4479844b189e61a4425886f710d622d43804e458f2a3cc2019c03302a23a1400d8ece9c8314742948f3d1c7a1a5401c80651c77052c91f4e2d8c4e42cc7d392809c4f119c3d64e0b8d421a7c3d24dfd881e1dfa003c039000e3e4c3ec80989bef13e48eb4df58096459a6f1c65f0a46186a52dc4852752296a6e6cf7920ce34da55fc9cb14210406242843306e60dd4072810094b7121417c83430532119452d80e504364eda52dc465090a0be4a5f90970201077e226885910b64084405900b03be088a4c3c72313c9041e4c39015091a261c10b810714b61db46e69367157e3f9c7cc8ac49b9b1db41a0842326aa29f430193530b623c9a6a8c4491aa1212e42580869b03182c6e645a9889216a26aec635262912e602184b8953f0f9454f4a4580c62912381c0490e05287632e8a1c921314a44844d5985ae472a1c4c4e729c5098e1c48262846718f411949a1887626825eac22f17a9253e352894e9aa30f849d54ce184f63b4a17ec9b505f931261f89202966f00f46ac48a38586228a532c475211d296e4c38467234e085c0838c491592112c9b38b431bce3e6463849878c5e299442c9021203a296c317898694cb2e8c38a8e8b22322e6252dc107070218bc4a8846f0c3a08dc08287c38aea3e643e1821d0436135c079802f13ef130c2a049e58aea3b924c3d4c5173d098623f88ea820f279408389f7130e40546b6826118d231c46248c5b089616a2130cd6d26a6119c0ec91a7084609842d886031e4d261e4f289f70c5e2e8c5cf8715130d279631788f513ca2e8a4fbc6e30c5e2e8c10b86e3020e3e648cf8c7093d3159c63649d98b2a1824536410793b2041c4f2d3a30c5e19147cc85731aa22e742b38d9a820f276437181070c5e2cfc5cf8c6520f60d7c62249d9820e31c431788f517452746322929492ff4ebc42c41078c3e041c2fa8771298a082c46c88db020a04248328857166e514c96284c50aca157c3978b42820f25fc38a86e31d16261c23393a5234e42643ae87150b7e187c2fa8771298a082c46c88db020a041c83287cf10ae514c3cb92c509ce479c35c8565028221e4456927d0dbe043c3468e40930f3a2c3178b9b1fce2e624bfc62f12fe4d145d1497f8c5e25fc83d8ba292ff31a41af8c4892ab226c490d01d298923ce17c90da91bf2994328477b86e606cc894473588ca1c84966455387ee52ca1f1c14d11f9073e33b81ce81eb118c07a41cf8356277c0e789b713fa0d5447689d50356277c4db87db07c6154c4c3825107fe1b0e4f293c28aa710f40c488de86670944129833287c7261c128825312421214199c34506861c8c6ae41d58cfe19e42c883e2839f1b0c33c82510032094c01081cf1e664bfca388f0d0e6a075426d80c11f0e3cb419789d50fb60d142428920839f094c0e789dd030223b41998485285d0cce0e789dd081227640d589df11be1b0c4ea846d091e2164810901d1fce27a49cb898704774024198933c839f073c0d583b1083a08ec0d589df11e627541d8867f04a21a24490877d0ee63c7419681231d4508ee1d8825304aa248410c848908c211120e7c1ab13be104420b89dd11be27649bb8859203a073c0d589df26ee216480e902106d211ac361823b0666275211dc2510fb6154a0e7c1ab13be23b447981cf0476122480989868e6b19fc34483a111da06043be91f913b91b0e0d589df07be0fac36189dd124606041d088ec8d8710040d589de8c3300f46c090ce887b112c226895487ab19fc33c8251049e190c05b83d505d219841f1c58d0dd50f5633f867904a2093c05b861907c507361ea877b087a16ac1cf8251004219dc2ba81cd13a204941a3815f0f7e02ec7a8864126d649442ae4553925a261a245c06d11263dbc8af8f6487ab1dec21885ab073e05341ea8a5b13a2154c3618ce104a23c7c342867f003200ac39a848b1ee210244bf832f033627dc49281751da11b0e1288f1f0cfe1a24118848702461df47528f750d86454a670c39f0b561dec4e8855314b6121485a841c94b71dec1cf814d03b219fc33c8251049e3c7c78589d1016e0ba471f86eb00c600dc04984db1aaa1f5c7b8899b1e96152c8bf491185560b047df477b849e0944154882f21a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac1978f31059207f4a6f807115121f64334820521160a9a197c2d9236d0a9e6d382a6855701742b2815f1c7a3a8c0a18ecf1b4e3d840f482ab15123c2410380591a850c9e2628da709b6148428e8e3d1ec200d40d081e91e3a02543ec87d72116434c26484c70cd21704153c081214648847988f09057a44c2124c05d0aca124a049c2db22ed01c6274895680bb3b3c038807b00e601fc03e8edd1c7a3d2478e800b1e1200d40b181db00ba004c15989031ec2024c79882df236e4ed4363837b1ede05e43fc8892812700d446a82a71ea901c63518ecf1b4e024c78492211e3a09247b0851d00e20b8416f8e3d1e6200d40fe82a71eaa052c6aa8f6f1f0e3dd2153c1fd0a723a140a28d5510763dba038c0931e1201641248f610a3a16846d392211e3a096c7a480711f3e4ed418283271ede0a9c1978f550a7225747428e3d028a20a2197cf1d054e3dbc1828da71db60cba153c2b105660a9a197c0711d2220a42b3808c864f1b1c8db42a79c7a0976a728f308493369c12d82491e91096e28482a68493024c78482491c7a369c9108f1d05663b3c0f4803500c613b48b942499b4e488478e805905c2313c2578521129e37ec4ae8f4908ba3d5427282491f462fbc37982fb259d09266d384af1e923cc41588e9124c23dba049cecf00163c741248f550a72153428c8e851e9209747b080931c7a0b6c026895c81270c3402082bf028a07a403284ed1aae024c9358f730fb23dac845874504b636ec798425d861a01048d58e3d057e051403293d505b23cc40fe83268493002c78e824904ba3d848d58e3d02964f5416c8f3103fa16b47678f31070638f412b8f730756355c5418065040a23047a4425d9d9e002c78e824904ba0aac71e82db009a030a155c5f101120afc0a584ff03d22b0c54482d9041d09762f88ecf0492010426d85210a1238f47a482bf029607a4032907922fa3dbc7b588810e6e0b6432b8a8e849304dc2b291ab1c7a058415f80530a7a34f47b58f490d2e0c3c47041fd83da079c7b085af1d9d07e6798879501c33d842d6806d8f223dca01ec5a11175002e6d3800b1e9200f471e84af1ece092475185571ede0cbc0368137029e12ac742406d81c23cf401e8e3d00163d241248ea30aae3dbc0fc8f551b4e12bc7b3804d0a1601e412b827b03fa01b427e8f60849300f471e800b1e92369c0708f3d095e3d9c0fc8f5505560cb468e8751028620b474288390a7a0d8c1878f6a83f300f471e800b1e92369c0708f3d095e3d9c349854b0a6e3dbc7b5830f04923a8c68e882b11664692070c0e104ba3d52070c0e11d46002c7a482bb01c23a8c01e8e3d00163d2415586bf0ad636cc7428047029e3adc7b3851703f115ae0708ea300163d2401e8e3d1b4e13cc2788f671ec2497c2e988ba8777155c7a442bb8aae3dba12ec0e11d460926005854d1e910386022800b1e920aac03482491d0a09740a180e11ea909761968045055609747aa8d3f1ece0aec2b58d75077515ae0058f49007a38f428b86cb061e4f7c7b542bb80163d2401e8e3d0a2e01e436581051d3909761248e8500d2002c7a482ab01c3152c7b788931056422c72780e084931a74155810d861a04ec0668618807b002c7a48037007a3cf41248f670d960aec27c84f51ec23d54413854d1dba3a8c12e813f021a3a1215dc03d1e7a1a7401b806300163d241558b371d0a0974751854d1eaa052c520425d827e0972124c03d1e7a1a7401b806300163d2427d88d1057609247b7403d80c6002c7a482ab007a3d9c2b588931a3a3dbc434c5571d4515ae01b882b21160a2e6f08e4f05133a1429e8f6a807b00dc03182ab007a0a2c751832d10ca1f643eb908b205a393c1448f6b0cd214f48ab8e848517002c7a4854d0aae3d544828f6e807b002c7a485090d96018c155803d1d4615342ab8f551ede052c27f88931ec220c42d794b90fba3b3c6988edc807b0a2c7b084ff007a3d52145c13f00163d2428486cb006e0aac2d794b91d9e3b7469881db0fb235548458f6f2316393c39b8f6a84bb002c7a482ab0d3a09747278f6b0a7629047aa425d80c62074412902d0fba224c4328f6f09ea09262a58f54821b011419682ab252e0334086881c807b002c7a4854d1d460aac29c8e85007a054e2a58f6e807b1afc873400b855601c472c825d001638f427484e309da3d5479e8f610a723a1441d8f6f112620ac84585ad243e3dca005c25d0d8a01c4155800b1e7a011434e84dd1eaa00f4415908b22ae393c74280e18a763daa01ec8930ad63dbc2a88ea28017097426d8e590d8a01c4155804d007a04dc0a98f5509ca3d842d685af1ee63b3c0208249103a208481687e50ad60a2c751814f00e63a1418680e10016208c0ec80c505c60fc4798403d9cb2097426d804d055600f47aa84e51ec243348a585ad0b5e3b747988f731d9e01040b181dd104500f636280710556095c29b85391ed63a144c6825f007a3ffc40e8ea3205a224c2a88f6e84bb21a412e8e3c90d300dc7368f5510d23a140a281a09cdb00dc734c14b034121a629c88691e7939667b38e591ece1b14155825704f6136c27784e709c213ac71e8f551e7a3d840a98e69009a07f46f08073103a3a8c816856a9cd33d9c7428e5909c214e479e4e598d261b14155899b11521b7a610d2631e792eb668e8ea284bb) (ReplayFast.packedGroup 6 0xd6024825100ee1b348778373005e4f3c6d38fa11e1224247b080031e7a486c0628117020200d47a4938924bd00d626284df0bd631ac66e82591935000e01b8e3d006a3d9c00191ab1e39000e0498003006a3d9c2d78f61006e38f429081fd236617042f58edd00163c2490b8f31056233820fec0351ece00dc71e81f985c204360058f08812700dc71e8da7095e00d47b34037800600d47b385af006e3c2490b8f611e6216cc02ec7931ee500de0018057006a3d9c01b8f491a7a01b201bc2bf000616bc7b084ed00ca131401b805d1dba17040f194da80bb002c78e8003006a3d9c2d78f6121463cc402e8e6480db002c78e405d8d3600dc6a583850586499202cc01b1d0900d600185b31ee600d401ec78f1ec100d62d78003807a3d2401a806d1e1201640018ea300ba3d9c086851f0b5a3dcc0fc8f5509ce024a0fcc95d05ba394a049c05d1ece01b47848059006a000c7518073021a147c0f485ad1ee61a3c01e8f490d72024c36f41e985520b2c12e409380da3c243588035021a147c0018ea300e6016476788ab11521fdc0498277018a030c8f9837b03b2053c76e8e8502c600ec0bc4093806a01b4784803d01263d22086c05d1ece00d47b0806d1e12043424e8070834342ec78e410d83fa3d9a049c2d313363c7201ec0031d4601747b38da7007a3d842aa909b00e31e3c7b9403d9b4e00f201ac0031d4601747b38ecf1b4e38f401a807101263d240868503007a3d82086c54d1c7a3c740318f67059a3d540a580970fae40b42ee82ba812738f40388f1d00ba3d9c767803509de024c7348f54812701747b38ecf006a14dc7b588af028a0432038c05d1ece3b3c01a80931ed601c47a488af029605147aa810d8a723a12038c05d1ece06847b786b501263dac34682cd00da3c240018ea31d9e04342a686df1eaa22b43ee80708343024c7b5805d1ece01b478480031d463b3c44082d11e620eec16684ef0d72233ca6f409380da3c240018ea300ba3d9c0498f6f11020b44798879101c33dd43d08f72812701747b382cd1d9e00d40368f091b4e1ad404987dd115a14dc7aa8501029641e436f8f490d1e492c7b982d11e621e542d68f60812701747b3806d1e123b3c0498071859a00d4280814b20f234c404d8f491dba079c9178f3080db000c751805d1ece3b3c020806d03423dac03888ab2116378429e8e8480e338f47b382c100e203847a440719c7a3d9c160810d0aae01c20d0ce3d00163c747b382c10082095c727882521161f7445580e11e92043493e892b0d6a3b747b78881281e4a12086c5010a9a3d52070c4ef11cd01b60058f1d1ece0b04349804d00da208484588b5115604347b5830f03423d2435c94e901c249f47aa8f3109b60b5c4ae41a19ed6155c8d28f6e821b002c78e82c10d26369c29b8f551a8a3d2436c84d880db0b04145400380ba3d9c0018f090d260b04036810d1c7a142c28d8f491eaa0e248b48d44821b01b426d80031e1201747b3805f027e35240d0828880e33dbc35a927c80db000c784800b1e3a01747b382c11d9e0104038832906623dbc0868f6b1c9e422c455806d1c7a04fc0d0406d80ba3d9c6d390f71e6203847a48f85213601b2070c6b924fa13ac07041a180ba3d9c0018f0905823b3c0208e4f104a1f740058f1d10ca34c416385031dba3d2468f8f60821b000c784805d1ece0b04349853d021a3a12038c0711c7a04fc0d08f6b0a7a1d4474241a18582393c1878d7480e3002c78e82c11b4e01340d08e850a7a01c47b58f491c9e0c3c7c28821213620e47b98363026e534c72941a185821a4c0864071858214f47b58e4f103a434c0f44003820a01747b38ecf0006000401d80351d0a38f40d08f1d065a3474418887900e23d240f4c3890a723d520d0c6b100b204146d382d300ee343c2b68f7b1e923dac3698f6f1a3207a445f84db29b1000e3588059020a01747b38da7000638f40d082d300ee343c7bd8f490da601ac7b781e909b6479c36088751d0a47442b68d191ed507a616994cf29de4c9a0d0c0031c7a041402e8f671e3a0cb468e882b10621f8c43c80711e920e247aa85370a723dac742813b019a28ea038c05d1ece3c7415a86b100b2369c26c850b0da20d1c0fc807905ba3e8c13a827728da314c5f782fb072a4b3a001c05d1ece3b3c6d3813f059a01c40f381db03d23cc476e8f6100063c7468e88310fba53b4a658f5509de43a42a48f4880070f24168922f01020a7c8c98f4906521acc277800280e30b346d38a151e3a01c40d08f492496141c16881fd9c8a3d820d0c07109b60b3494787d721a6017c8f34071859a4a3c3eb90d3142a3c7409f8da700e23d2445783891ed6024e29b8f5480e33e64626405d9d9e369c02e8ea300e23d242578e3d006a04fc0498f1d00160acc784805904b6020c76e81db02c60a146988f310fb20b7c3fb91eb2769024e6d383d080e301747518ecf00e23d5429c8e850076024c78e85391d0a033409d85190d4614dc7b58a3b0fc21f9c45c88251a323dbc93c82a905aa097c78440938a723a14066813b0a321a8c36285371ed60c4451d8fff0fc20aa445c92791a323dba038c05d1d4601ac3518ecf02860924363832700e2024c78e800b139e3c22049c6a3012501c6767805d1d4601ac0a1832704921b1c2b28e3d02be00d427481a11e3a)) (q (ReplayFast.packedGroup 6 0x228201bc033000a38f40018f3d000e3b3c02180371d46017c042886f0fbe4a3c04a82bf09c613e47848f4920d23d82042c037006a00cc0028e3d000e3b3c36680031e7a02147b58a0b03fa136c2918f31041e228c1648a7d1e1220d40ab4085800e3b3c0018f3d0d2a12e201bc0350066001471e80031e7a001c76780431b4e01f4440854d1ede3d242718065012a1f64835915d1ee600dc7b5917d1f5a3c2474280511ef900de35080350d9a232a01ac033000a38f40018f3d000e3b3c0218da71eaa13d403780351e62228c78482c9010a01f444093a71efa3dbc01b805120f205847a48a7d0a26083a042cf55000a01bc01a8f311c7a0b240038ecf00063cf427a88a31e1200cc6d38ea302be017c5618a7d041e08142898d431e9201443c58e8480df3d540a58e3c806b001471e90a31dba01840018f3d09ea00cc0038ecf008602543ec906b000612cc79e4033800a38f40038ecf03ce076c79890a31db900160018f3d000e3b3c02186cd1b4e3e8478480331d0a001475180351d463a147aa813d00063cf4066869d061a357c0ae86190fca0af44358f311a52452c2788f60806b149c5058f6b0626000c79e80431abe1f9c412915504c63dca002c0331d0a000c79e8da71f423c2434e8077279e1b3487780071d9e22047b780051eaa149c5058f6b239e22dc43684b8800b0c340018f3d029200147a4925f0a2e4e248e2403380063cf46d38fa11e121a7403b93cf0d9a43bc24283b1000e3b3c02380350066220419c814f0f123b7c90d80bf1e92136c29481b31ec23b740378084806b149c87d40339d46011c03b93cf0d9a43bc24280071eaa00d40198f490a2e3a241cb40339dba019c0018f3d1b4e3e84784869d0d9a43bc1d88077000e3b3c26284dd010a3d84294890100660312042c5c1214100ce6d38fa11e12001c76786cd1e620824019852922aa3dca01ac04700063cf46d38fa11e121b348778077000e3b3c8518f3125223d2426e82bd1f2d00ce0018f3d09ba0af41b240078d9a09440018da7000e16fc01a80331c7a242403b90ef0092497c7b093cf090a17040b281f50e0634841e7802f0cd6409c17f8627088a03549188378806700d47aa80031e7a369c044803909ea00cc76e8061010a3c2490b895307463cc403e8f7303c2284c34c918f0129021615f80351eaa00cc76e80851e6201840018f3d09ea00e43668da714963a1402780931d4622049d38da106723dbc1e3814b20f2089c8708f49060a2334896409380063cf427a80390282025c3ec906b12e102160018f3d09ea07841618a1a806700d47aa86cd04a2000c79e8da702ca428c04081931e62254c19482c91e1200cc7a488c11ec207b40428ea3003608e4742408580063cf427a803900be050452580991d0a1f5c02787e9238e00ba019cda70102254c78490a31e620b240018f3d006a3d5427a8039011209440328033142620ca02ccf930fb100d600386cd00063cf46d380351c7a00e402c84db0a46143c7b08f490b82019485180811e62254c16481ed1e1237dc04c8f730fb21a8484582490dd9016601a8e3d000e16fc36680031e7a369c5058c4d1ed63d2427180591ec245547b980851dba024c784921712a63cc403e82c902023a8a049c0031e7a00e40f18f31233a024c830824883c7476c161881e810b01647b080070b7e07dc6f18f7480b300d471e80031e7a001c2df8c4d1e92138c3668a0b1ed609446d385c1214602047988953010a0b240f68f091d4649ac02c4035800e16fc484852724be3d848d985c0800f001c90b8f09006a078c71e85271ab1078e0018f3d008a428c76e8061012621bc3ef87cd049246747b084f903c60afc04c424980063cf43a28f6b057e3fb2049c0930e923dd2049c0031e7a467404941fd80063cf43a293ed012736ec7b08d231ee500d60018f3d000e485c784869d008a428c76e80351c7a356426d85171e9201bc77484c6806b3d540018f3d000e485c784869d008a428c76e806109ea0afc71d400780063cf479880351c7a001c04981fd1eaa284c27a82c902be2b0a0fec0931d46001c01a8e3d010b1b3479880031e7a369c16481fd1e9202147c289531e12092427c85a51ec109265058f6b00be000c4078f3c83fb1b345058f6b0203000c79e84e3007221943ec87d72116434c7f691791e1249ec7b74093800e00d471e8f310d9a000c79e8da700fa22049d389531ede0b2478480371eaa15345058f491ed6138c03286bd1fda4354265403780063cf427a814b1a29001e01a8e3d1e6209440018f3d1b4e136c01b8f490a26143c04291b51ec23d544a983b1059207b478480931b66052c7428a3500361f5c76e87fb00c2001c0d7409380063cf434e8e3d03da3a8c02f926e806f00d471e806509b6000c79e8da7006e01f444089531ede3c2435e84cb1f2621ca01bcf31006a38f416484db006e00d471e806509b63cc40018f3d0a463d84263887310f641ac3ef8d231a963dcc1d18f08806f38f403280031e7a00e450991bf012d00d6128807700924f3c19480352366059438184db0a2e00bc09b81171e92032c751806b235a131a01ac077279e0ca436690ef090a369c7d08f0900923cc412880031e7a3b7483783d706e600bc065803509b6149c28b8f551e9201bc01b8ea3019e3a1415e8db2806f131c43a87ed123d) (q (ReplayFast.packedGroup 6 0xe441e386c11b1a0cf4751406d800a0ad47b3406b855200147b38da7059a0ad416082cb1c7a3c747848f3100960c6c1524065855200147b380031e7a0b3415a82c1059638f478e8f091e6200f474288a71f5a3a8c4408f6e807b12747b98da706320a947b780051ece001c0328f550a4a00f2032c0051ece000c2588f3c806b079c7674007800e38f40018f3d000a3d9ca6b803480c715347514037800a3d9c35a8152806b22ac43987d900063cf40038e3d007200147b38691059a47744328f6f1d46155c7a483c300ca1ae46a28f61099648dc7aa85bf03b2186c32f8f74800f000c79e80051ece1a44250800b1e3a01dc01a8f490d7200dc0318007138a4734767804300da21cc4558d4523ba3d547b790fb0da622047ba8e8523260a8c751865f00d6033426585bf0c364d7c10181fb096a2e74837886f0f96315a036c0031e7a018c0058f1d00ee001c8e68ecf0086001444b8f66800f018c0058f1d000a3d9c1698f0905ae3cc43c88f73000e16c47674063800a3d9c0058f1d1ec2018c16b8e4480c73d840198037000a3d9c01a8e631f46391201bc0051ece00dc02ec2c11e1100de0058f1d00ee00147b3800300960b2c0f48f31093a35642de403580163c7403b80051ece00d401b8059858207a40258f08806f002c78e8c4d006a177c01b91b51a1a0164784804b299e37d40928a5b0a8a09c202cc03500163c7403b8037239a3b3c68691b5189a177c02c8e85008e2404798906f23f500de0058f1d05a63c2402e8f5500c63dbc2ab8ea3028600dc441856880c700147b380030f463cf202ec00b1e3a0b4c78480591d0a0b5c798803500ee00147b380031e7a152c0aa8f6f2376477448c8ece80b3000c6d98f3c806b3d8401a800b1e3a0b5c79880050f2a3d9a01acf610066002c78e8c4d00ee46d49c480c4806700147b380031e7a011c0258e85100e3c22005c0051ece0ad40058f49006648ac7514033800a3d9c0018f3d0d22002c7a490891ede00cc2a88f54806700147b380031e7a1a44433400b8066002c751403380063cf40028f670d2234fc0348f5511a2054a005c0051ece1aec0018f3d0d22155c7b788d100023ad2003c0051ece000c79e8cb3058900160028f1d021a002c01a80071c7a000c79e86a50096415c7a480331ec214a402e8ecf00b2080c24e80c50de23dcc03986c722ba3a8c3728f6e80b3001c71e80331ec2448c76e8529001600d400280591e3901760038e3d00663d848918edd0a52002c01a80051e3a485c02ccf3107b20ecc1588c5c806701647679217006501660038e3d006a415c7a4800b000a3c740018f3d217621cc8358aae80673cc401a83a300b9002e01a80071c7a000c79e84db00163d8427884df1eaa3d2436580331e121a94a3685810ddd00d60038e3d000a07e478e400b89b600cc78486a500163eac7a4400b800a3c740058f3100663c2426d80031e7a13747aa82b1000a001c71e804b12ba1a9493c83371e3a3cc48918edd07660f641a38c4a8017001478e810d000e38f48a5813709b60b8c10180051e3a000c79e86a50096448c8cc86f1018a3b747a486c700e613747b78ea31eaa1fc49f68f6a800f001478e80031e7a001c798803509c613e47a48f6100163c2435291b0806b001478e82b3000e3cc40018f3d000a3c7401a806f1d9e021478482df00b2018c49f869500d90216031869d055e24fa037c0071e62001478e9217021901b636a8f6a80b3001478e82b31ede00d40038f31000a3c7403180331e12485c7678e5723c500d60028f1d021a00d476e80071e62001478e806300063cf401c921705be3b3c0ed82b301321f643eb906b205a45745228f731ede0e7436a8e851e9a3daa01ac0071e623d840028f1d11823d2401a80331e121a9416f82b3148a3dbc36390d70daa1bc439f8f6b1c823d5201acf6111823d2400285ed1e39001e0028f1d00c6000c79e8039056e00d400388310fba21e46a680991ec2078476e88c100b100d60018f3d0072001478e84e309f213d47a48f611eaa23042a68edd050a3a8a003c0051e3a000c79e803900da3a8c00382851db9001e0028f1d00c60adc0018f3d007201b404480071e9200d42a58a13012e1f5c3f48f551d4600cc78488c101063d840378ecf127e19a4461406f849e001478e805502ca00bc065832d123d01b60038f49000a3c742ab8a451edd001e0198f09049e001478e82b700c6000c79e8039113234948b78edd06520ec4036887b0fbe001c04c80971d9e076409b805502ca01bc2168b8080df04fc751406d800a068201bd06b006d016685d8f48806f000c61040359e3a3dbc19b91c2806701b4002c0031e7a1b3400282a905b60b5416c8e3d1e123cc401c803309b6138c27c84f51e923d847aa88c10a9a3b7475181e1251e1f6484591ff049248347b9403380063cf400282d51e1201640198ecf00063cf400282db1c7a00e416c8f3105aa3c24154825110ca476c7518edd003636cc742403380063cf400282db1c7a00e416c8f3105aa3c2415481e7010a20943ee928f1d46001c7a4854d1eaa01bc27a88a2800f138ca6f400581263c2401b80350066001471e80031e7a001c7678043027e0afc751854d1e92138c032917d02a20d947b58f311ee61d146dd4093806e001471e8da7028a04fc7428ea300a201f47be40858586) (ReplayFast.packedGroup 6 0x1c649d86e91ada40449a9816d08ce19dc01582511c4e1eac3ae85b10e7a0d1c0258a171262291c4ff8a5507fa18047d940659ada40449a9816d0056053403784670cba19dc10b8251049e0b9420e84850e2a389c3d5875d0f722624025c04b00ee2754503844b08021e7a025c92506a2248a015d0150355009e2d58071004e012c032802b12f219dc21e89150802123c42c8861203a215c042843d122a1004247886110ae216480e86030c6a275c3da88f70e464972042c9150c0619dc4eb92f311ee12144b0402b80ca01c4013804b049e073c425802b08c2412470d81cc805724a400c802b0336073c226824f091e216c40580851442289c317871512da52d2042c1cf049e022c186896d1d7e1c54042408b889a123c42d880b296608843178175128102160ba894680cb01ac038802712ce012c52a862f126209443018635110a4e6457686510ee228b450b889b149e10249cb80371329012e33b808b009607344f6404b8b121ee4978871514021e92013c07100d6012c0328027010a022e1cf87b901290216128824f016e0ba40ea8160804f19dc21e8019004e035c08183a1016e16241ef841725b6057c4b98105010a52cc247861d10b2408480e823713450196025808b00d5012e025806b00ca29544ca8637012e104420b8a2d142e3f64527860b029a23f405b824f00d60944174867714aa02647858eff0bfe291c37487be8133277c4b3845104260c1c99b409787420f8a032c04b00e201ac33f867904a2093c03282e707424efc127814d0cee26c4476898d012a026c3a18e8080cb0f7c20b8065013225e44af8449012d026620b84110d0a19fc33c8689049e02644d486771b8a212c7cc4099889a01941ef809793e6123a032c41107be25844c98a3d029a23ec05b894a809701ac33f867904a21a24127804b277e1044032878100021dcc5214065839a4e42025c07100d6012c33f868900ca1df40008d470cfe1a24032877d000219dc04b877313b9025e04d86770132025a04dc24f0e2a25b204bc019049e009c04b8e70813319dc00c8027061a0c3c38a8e81012f040c1d087db07be28dc48d4095849e3c2c0e7830f0e2a3db2025c96714aa18bc02540938eea0002025c04b149e17d403293991459012e33f8689272e012c516408b8cee06ac0a688fd074210445168417142e0da41278251016e0ba41ef81d502be4b6c0828a4f25fa2654042c06d07a901de1a881ce80e319dc0388471035611dc516407183560604037c47111fa11f423d89950fb627fa035c07100de19dc035406d8c8601b2038c5e300df01bc2d589c280df0534474898504a201bc0e7835113761b0c1998485138101be129824f089611344db80f512a101b62c8913480d726dc4e189fd06a223a43ed89ba80cb19fc128868904aa121c9c88e0480c703dc3248123146101862ba80f70a85017e128824f105e2444785405d87f644ea02cc6490ac100de80e90210c7a00dc11a404b8efa00fe3b98000807b159c3a540398ee2000201bd301157500d62ca86070bd100ce66790c2802319147cc82110ab5002e1488130800f1dc497785fd2195000e03380cd0021000600380051ece000c79e800109f638f42708f4900f213dc7b084db00b1001e0028f6700063cf400084fb1c7a13cc7aa84e11e92152c7b784db006e01e40058f31000e3c24019882b105a22cc8e887911eea3dcc3d08f6b0dee473c74290fb05a6463478e4033800a3d9c0018f3d000213ec71e84f31eaa13847a480071e12012c2a5807909ee3d8426d80330bbe3b742458f1d0db2533c169854d19da3434062854514b63b9a019c0051ece000c79e800109e63d542708f4909b6313478e854d1759001e0058f310002136c0018f3d000a3d9c2798f5509c23d2401b84f71ec213ec71e8da7000e07ec0ff8edd1d9e0b1440e902d22263c749138c4c800f000426d80031e7a00147b384f31eaa13847a484fb1c7a01e43b58e85000a3d9c0018f3d000213cc7aa84e11e92152c7b78691000d002e0028f6700063cf400084fb1c7a13cc7aa84e11e92152c7b7807909ee3d8426d869104061dac742929f1e12001e8ab830d104220e49e980628003000c79e80011c7a00e402e80051ece00cc45488ad21a61f744328ea3000e15442a68f6f1e921ad469c400780ba000471e80031e7a00e401988ad0fba219475188ab20d6002c78e8251000e00147b386911eaa14bc0a588950aae025c04d8e851ede018443b8edd1e62006c01a403380663d8402e80051ece000c79e91dd1ede000471e8039000e1a4436f86b91e9214347aa814b2486017c434403380ba00147b380031e7a47747b780050006000400385f10a6a152c2984001800a3d9c0198f1d0d76017400380031e7a1a4436f808b115622a4751906b13363d242888f552182000446882ba8067017400380051ece000c79e8da700ee00f435986b91e9214547b08033007e3dac25b8f0905a63dec3578070807f00147b38007007a1ae47a485151ec200147b3878f01c100f60018f3d00ba00147b393dd000a3d9c0018f3d007e010c0228e851d9e3c2416983a30ada3dcc7b5803d1ca50176032805d1c79019600282cd1ecd01760028f6700ba01947b5806d1e3a01dc0358f6f055200147b38da70ada1aac025947b1d0a09dc7bd831b062a0b2c36c8f311e92)))) (q (q (ReplayFast.packedGroup 6 0x3dc9094327a0220b0a18dc2c302a20c6a188c64706210c9653282db90920b6a18dc06d11ea29aa16bc5b105ad0c668088942862b006c1204311824608fc51893a505fb038c03741cb8396070448e42a38c8e0a8a161c15112ea01b44bd84a109460bf416186090c1625bc48b85670a0a195443e889e85fb23940a8897509420b067cc81ab043a086c6cb811f05810b4e09281aa82a30544169422da0ca227c32a41e187ee288a070c22d0862046c11e81b703c2038208dc11b022a008215dc489011608f2128d35320b64e941284151a0220542128c0eb01c905460a8891704a216fc15d81d51265094648e82510946094a152c195090e08f40e1815303c2089a0cac11b271d05460ca81a502a225340d38963090e37520a8c195034e06940a882a5033a265c51784871dad0b6617e862c82a31164807819d034a12340a89211062105460a8807f0942128c79a85af1e850b5e2d98f38832b065416982d705b20c4423386330946129c2e58887118e07546b68a1914ba469c3ae83138ee20c4a188c9970dc626ca17ec59901290b660ca86330946129c2e59065113e20dc32842d38b7e0b64169896885b31b8c4c042d78946129c31985cb111e206c958419580da06544bd422780be08a204cc19d0131065631c806d094606544d58215034a094c11342bf88ce121ca0f419580da35b45118a9f147e121c15f890b26a206540c182b1047a4e3c0f080e88563046c15842bf80da075452b901506be27ba151c459090640e2144c27d0781094616b842b05450606206900280db0944036906309421ef433d853d1e7d01b60c0806d05963d4c4b78975129a11f415f418180da094416c82cb232a06040ce89750512419446c9073224a256a128c06d04a225a417e8997062211a450e431387fa1e6a188c251059629447a982bf14910bf6165825114a218e425384a31ea629242fc87710b92419416dc8d915750b6616586390c7a25d40c089a480db084c1288f53094e128c16d86390ee20b9c52482d90bf21724444880b05fa265c52e82510f7201b470f80f1167a42d447f844713c224cc6d28a1885fb128c1288f53149217e412942e78f7a358216dcf510596094452884a10f7a442c2d68f3e85b30b2c1288f53149229442fc82d7894e128c25286390ee2222a16ac7bd0cc50946165825108e20afc8a08a6e844f129c251822685a70a944ba42cb8c0e3d42164c7b925190ac608a805f26a109467a98251133e190c9a485f1054a0ac2128cf531ea2094430a8938858f1ee485a42c385863e6201ac63f006906fe7cc8595043a086c16381bf09ae4b92163c06b00420b1626185b68587086c10e84a1094637e46f584d70583130c010427784ee171455d41cf843219045088133117a073c39994990bc218b215fc5f905450af69c981bb0b2a1f1a049c3b101250aee152893c856f013403c80c084a317c47a982510563181c53042518c76094424f94ae81cb05ec07242af894e129431c885314650aae42c9118854f17f4152c4710545024e3bf80928547129c251877125de18e44464227844e22242e5429f8b1a190c89b428ba6aa25d2144c4a709461dc42e8428588020b3a13bc215094e1294312881b0469095612a8105046e206446d92390aee453213ac1972049098e25185fd04a6085425384a50c7617f4428888904a1097e810881910b2236c9e1878d262504f610a84a7094a189440d8811046e04f4112425d8172056212dc4cf12e909562678d6684a707dc83288d92989094625384a3034a172a127ce8b0eda36fa124c485051e0d14361843f07be383211dd021203a08ea11cc36d1f91089e25284a710a107f62b890f883f312149ac41f78c3e18743b885c883eb11240ba81ed9bbe0882053c4bb0c2e35e46b785410b32165c03480eb014e1b8429a41e98e12009a0f3c3eb07e20f9c5b141e380fe43620f0c1531d5603520edc17b02a5059e10b81670c59075622c8a70839f15c42ae41cd9b6a337a0e4c6410ae2156a0dec14f22c1006600c8abe835700643e1401b8032006a0d0c0190b4d029e00c80a6832700640de418f80321be20c0c0191675059600c83a482ab00641924153803212a2079c01901e5054600c8934829b0064502413180320bf2096c01913f1043600c89ea820300644ed40f58032274a074c0191395039600c87a681c300644df40cd803226e2065c0190d59026e00c89b4813300644d640978032269a04ac0190859022e00c812c810b00644cc40778032262a038c0191a2101be00c81c880d700640c7406980321c12032c0190ec9017e00c898280970064072402f803203a2015c01912ed009e00c868a804300bc00cc0190cfe19e415480270de200843f78d6f105d009e00c8251049e4342010c09500320aa402f4019803201ac013802b0cee19742339353004211a4243848902da4044034931b071e389c3dc875d0b620194015804b0cfe1a243be8931145a180c3b983f11fa101a601387150041019648d8a548033009c00c8021839a197200cc677004e01ac6b6802b029a01bc808806500324bfc20e865d08ce085c24287150f561ee44c493531c4e1d740b6804a803301ac013901126a605b4015814d00de416c33b82510032008417186e9018224ec0a780710e861cdc9b48ea51e3e3dc41a3875d00d2518435f804b21d5) (q (ReplayFast.packedGroup 6 0x5b4745876d20e601b4243836d260a35c481383ad0722034a153c76d08c2415404a81a08397072c50e428b95164b2403641cb890e01b20d7cb0f035e2c343dc800f156a190c10c871525aa168c3d241af961e06bc0078a0f156906be58781af15421eec580828b07021944771800f156a19240e58ad529422bbc88c8859203a4bcc8188af8851711c4226800f156a226c452901d10c64bcc989848f050a446457c876f07be2a2c5128aee83c31c5c32482192826410a0e5c00f156a381c1a88ae2835f2c3c0a88b0108e20e0470f871508c22bbc155901d0f6a1c8c0d785650e9d06be32988a510c644620a8c6e3161d04f623e8215204240741dc884c801f003c571863d042a04f4577815115aa113c1a8834f05e62c3c5808ac508b61eec9f5933715f1054609e8aef001e2b8c11d885902a244645804151a2a22c3a09ec00f15c606bc56a8351161e3854580400f961e003c577813d15aa113c9748b0106b62b140a88af907c21b0c13d87731aa1054614783f70d8504f6088813c801f2c3c0d78ad5027a119c31e800f16020d6c2258ac502f6054457c41afa9422c3a019c271253a00ca0bdc36d081238320a8d2af202e4dda09ec63d08fa04f4580815115de05ec56a835b158a0aac810901d125a1ecc147877315f105ee0a88aef027a2c04550847d08ca2c3c0788717208e2c3406b862f0aa5054670e8b0e827b4b1c3dd8b0e82230be465c406d95f200fe3bf803e8053192c757400f8f763a4c20a84071516370457c400d88fe101c014400982a201b43178213001e003400484a7094a18d49cf81e10f0e235c40a889d0ca60a2c0e581d9054e4cf40bd847d20124ac455d819d0ede0abc9798a39035e11fc2078eeb07ae1ff450f83670fda114442a813d066a0442157c4a7094a01b40a8939f11ae0a9c40a933d0c6a18bc44e82fd0ca50a9e0e5828b02a201b431784a7094a084c31a878703c220441538c3b1b02263c2ff94c1133e05b46f742a7839601b431a81510c5e129c252939f113a194c2b282130f0e17c40f0881111ae530c2ff92f3134a298451c8d872062287c2288e2c83970abc0a8806d0c5e129c252939f113a235ca6192f3127a24bc153847d08f624740e58a11124d0a9e157815100da18bc25384a5042618d43c385ff12724e7c44e94c3054e24f2157c06d0c6a054431784a7094a084c3018786854f194c2b2833085170a9c157806d0c6a054431784a7094a4e7c44e86530aca084c3c3881511ae265c99e817b20121c8c1458a50854f0a9ca18806d0c6a054431784a7094a4e7c44e865303c2204415788ff0ace4e2c52e8a4913c20c6638c8d6e855f01b431a81510c5e129c252939f04261e1c42d88d706310a9e153806d0c6a054431784a7094a4e7c109878710b6235c1578319889a11c4a54878d091d0abe036863502a218bc25384a5273e227432985650426235c51788ff08ee0abc2b38a51064e2922153c06d0c6a054431784a7094a4e7c44e86530aca235c3248123118a11a43da87230ac107860a8806d0c5e084c25384a50c6a1892036c06d0632295c0a881e112860a141b1861d00da0c6452b815103c2250c2388859203a1ed439182a714460fd40fa80d7242629d2153c06d054e023448583658c92048c2ba856086c701b418c8a5702a207844a1847105d6288c745871514e90a9e03689ab0c7a0c6452b815103c2250c22682a714d610041428dcb10b21c8c8109009020a37fc4f28fdf12150a9e03681e112860c641538a56867b1654a1241e180da0c6452b847102a2078430e863d0c7226ac535945112163f7c0468a2307ee52cc160c0d724250786036831914ae054423881e107be0b3c42c901d26264bbc3b7877314d64e2451f41e180da0c6452b815103c227341ff82c1067a2164167433d80da26ac18c8a5703b211c480e931325de1dbc3b98a6b147e072c8c442c180da0c6452b81e1139a0ffc0a8844d08e235cc167819d10b2407498992ef0ede4dfc53541e180da0c6452b84a1067a28fc0f08a0906c6242c7758a2305823f9c535436380da0c641ac8a5683c301b419e8a3f0632295c0a8844d090a0a3c1b1890b011a288c0f083f71356372ca0e87231bd10d8e03681e1005a26aa0f0c28f00da0c6452b8151089a3834361836d03c10cf6036831914ae05441f5877318aa4c4a18cc06d0dc629d20dfc60b1f3218a40df42638e42417a12dc02b247508ae323862c82a3096c0368151045629aa0a8c06d04b605444d5897b04c60c62115c06d04b623d44bd415180da096c4bd846702a208ac4a185fd063629aa18ac4830c8e0c5472a40a581624564052802084ef15bc9d0425b84ee0cf40a885ff12de17d49d184bb00da128425187bf04b63f7219ec27702a217fc4b785f512ea0cf461d937912990d162ca87072502006c859433d84ee05443018916867303ac07e8020866f1a8434f8e26866712eca81427782a223d430185f5202224f2053c583014d05ee25384a5042a214c13b40e1a6a203dc90e817b01c109de23e82768663235c193c7b50e46453218dc6470b2a354a17ed0090aca0b0e391828b820a3b9211fc647023608fc17e8a3082a3054419382c3127a0c6c14589070942128c53786e30e2a29447458471143e1764224885f0dfa21fc2b2850527422982145c15105160b0e47a82c2865f) (ReplayFast.packedGroup 6 0x30e32280c288531c1c03a43d58c8a115c61d83d50e7242e218ac6a321ae453203ac42d002201d421483150f76127c4774315885a00443dd83150ace27a41ab8cc4862b004421687bb0de6191403a8429062a030c04e8e7b1c6a3d3c636911f09de01fc7a04315885a004403a842908ae39ec2508315145112862418c3b272e107c24a40c39a1a22042ad4075802212840618573085a115c00884a10186159406387ff0c8a128c2b187230d02401424a846911de43ec03a85eb0be2195444d901d0fa1128e2ed88ee8187191485b80472192030a250c011085a1c4c71187bb093d0f261e491ef22d9127e322842d08ae1bcc07f80ed0a7207cc01084d707a231b404e849d010211fc8b683cb092910a68958c3b018d01ee88f807b13b10b7e2b98712802310b4008819f88ae4f5a037c5951bae0304021c07500f24b92008c0110ae601bc21686090b2a106432294170086449ca53862c8087106485b8713008e432406040118b2a10b424882a908ae004432290150c5a07cc10e8443010e067c29c8d970d6e1bfc34a911100420c846b584d705a20b7c0218ddb1b32364c6cf86c51d690046a0b806f0c121654216840d083219142148b81224e39ec88f807d00fe17bc34080108853191485b8713008e43340608079094217ba037c42d0f7610b40378457083216547cc8443033e14e435b8ea680df16542168491081a1064214806f093e133c8a284a18d02157a214c4a10b2a10b420684190c8a505c5c091270bce39ec2ab8428894316542168419216e1c4c07f80c100ea01e42f342fb8c8a09040e2809480df115c3238e550482071403780539caa39ec067814d00a63bba037c0b505ba0bec03780cf063d127e5c08a6c893b41c49a192f726f507a688f807b03d109a6373826889270da40ba91c08917140c27b8e4c88b311647b441318c8a04c20c2c1852501020e2ca85e50106427a231c35917810a2e317828a88b313847a5443d898603fc2a343458c1216541a28a6c885b0f5c322871708ca1eb43b48763026304c404d84d5085715cc2ad43e78bfe2bfa1f1c3f712250f768048e1726790f5e75493cc87a30f441eb84e11fe50f5e7a284fb1c650f4679a8f3b09de38c20f9c21b0b39022604481f283cf079c1e843d58af2133c2ad41e783ce10041fb8b6087a3079c5b683fd19990f3e1b683dc87871c7c3868026877713042da43b9809208a21d1c44910850e7638b9046869b19142f391470bc90bee21d916505f50d2e3238489204e09040e2808a85fb0fbca2b41e989ae17aa0e5d2f30ee60f9c95d4165a49200de00287bd0f76342c17e8005048e003c1a587bb08b60d3431781cb08fe103c65193750c6a20249c19081204215940b28c37167211f401b8e0919924e84a63829b06ea07a21a6c7bb17cd0d2e0078247000a1eec17e8be719460a347f1431d85f2414c20686f485fb00143de87bb048e342c3dd82fd0eb2072a17ec7bb039640645f38b830f8a338a123c0050dc6405400783b9000a05440e5c77f078600020c0ce09113505962b38d0881fb0d2c18e8e26800b00148a08d0301fa30dc002800f141a216488c8ce308c206045f383cf059e091c1ef8cf702ca0e8a0c0d015074503f6002800f0c8608642b883a301a3410c39093868197121c50e400587a21c54002800f011a34042b985fb0a7e014c07e8c350196072c397839d225a040c2af80d105fa12140c0834c873b410c4a29099245a0bf20e5c00f06b2331a065d0ab019503f61e880051a02381c0f08cc706a23282065c35f194100be3ab80ca800b0f4400780fd000a00bc0e58715001e15cc2fd853f28f2014c896872f0abe0d7c1b0920528c631120c0d3a1189900be1e887150ae614fc1e887151c4e16cc9a9400587a203f40079015005e0d84002402fa02a1c542fd81e101ae0d641dd8667181900162328715208e035c821857303c21cbc902802f21fe0012017c02f0cce522c9168b9e805f00bc0c040fd87a2003c07e8bd90e2a18d41ea8c9527064e142b2839d0a7d0f5631787150ae6078429f8c2b08fa0e749cc93db214e33a408281090e4615842af8cbd0c52251417c922d090a492c1a6439d8bfe0f5207ec00f0e2a119c80a81cb234e15cc2fd872f0e6214fc07e839d0ace0f521cece8b0056238c1ce43d5897633ea1e8c00f1a0640d41af8ca280db119c10b806c82d305a40e943cf86b233221e3d197048d0e963b98ce887470e8c65141cb83960e921e1c77319ed0eee5ec835917790ee6638835d19450ece3b98c5e874b31ec1ac8c9487470d7c68140fba20e2362072c451044900be7098bf0803b03ec231802f201e007407243a1807e33a21cfc6e7014a1c4207dc46301f50e7666b8c95153631921cbc773191d0e562b3938286731dcc65a43358c6e1f4c59c4167807e2dba004c64304320cd40b3900f04520ce4097824280070024001438f80121d7a1c4c0090f950e1600487c0870700243374379989a0d1a1b1d257042e0cd632085a51ea10cc63918dca85fb00fc67a42afa0c6345c88e80eb01d20aea155c635035d0a2e333813b029219b20e5c35f28c906be301938483031dcc611415188fe0602069d289216101b616c81a0801f06bc0078ab50c6a2c3414581af0c6a2c340078ab503962a840a88b0108e21874318821905d61004577897d08c2))) (q (ReplayFast.packedGroup 6 0x30e45c2844b19ca0fd424687bf07720a3c36144f989f2332a25ec9e50c5a166c066416989120b4c0b441c78a26048c3248575286d04ae3b6923a8033048449b8649142215d42b081c70386157407992510256150425e80188a2f121c0918649047a15d42b081c70386157407994332895141e0ba82590a0e3b02289c4611c2105a63248219024608f42ba862d02d24892288c105130d096e649904d0536096c7c244d78c8a07cc26b450f8aea19140f984d70a1b046408f802101e627da26bc6450aea27942ae943309ae14121ddc7690775142e1a88b5c8a1304140d54507a5363bda265c3f709951416079854286fb10041be44ad8c8a03dc10b85750959140e38d812c884f379c21392f883cb12140f2407b88ce4c7c03d44f986a232920c6c83f0f920bc40c644ed8ede4e22264c43f06e22642202c77f22f6000219fc35b17e5008e2248d9d00460cfc361439d908e21243e488d905e21edc391854e871f02dc1c78bd306d20e745ca8e010fe610145f2439d8ee60da422482150c7a2aec6e888d711b22f9441f884911220674264816d09d90e3e233900f20b6076c08e839d1a660a4439d931a871b25fc2474383816e0e0a1c4c06b040d0e0e2c094ba822b045405b817d040901461bd83511762119c807905b00a2076c14a8355188d0dae1c48383071e0dac1c644ed8c16081a272c36d1be113662bd815e89ab18e4a288d0089530f8488a418d88ca12a20bec17d031a008212ec57b04b9133e20893ca89970ffc62c424d84960934426424f88fa093a0a2c14516f50e7608e8d3305220e72264d33706d24cca263c11f26d90fce58a83f31635008e31e846f0ee60fac1059313020a236446e83471092218c13d8023077908ee11d880889734f0488c44b79af64c4a25ac451266d12ce5b5817b16850f1e3b983c6896311943d68e8b25d512be7f08ff709f2397a1a0c5350d9614b202ec05d0681054e0a98d2c8947187c3ea42278bee18d423b8777044e187c44244338c5e2b82152c4750eea243a113ca33034e128a0a9c17523d103be0f3841d1db102160ca82a5022a0214113805f086603bc0a980e91f1912ae602835b17e902fe05f90e289530c849d687ac894f2bb45c9419786da065c6c18de50812077a1e6c2ff07990406147846710e20d1c1ea83010201129621f84350751128e3bb930c8473088c0b6876d0471128609082a4892728cc249449f8efe00e2249d125181110b63b8926683bb27cc9bb40cf889a18bc31b846f019e194446f81dd10250cf619e8858885305b43b68fba883f112c2248acc84d709ac17743d58e5a49121e6c48522090796147925b10e1033e22683cd019e4f0c40481e514bd0f36806844d019e07ac9e140c5808e03121e4c125278d0ee62118f3306820fe489d439d8e820d1a1ccc1250e5e4a0a1c8c63715d90c7e95f92f2862b11eca1042e981420ba217dc5ff0c062cba168c6030bfe2d62032c0650eb5093e23d8b2883bb07743c2419f8e4e067a0fac3f503e9077e230824e819f18bc0ef40bf819e04dc05f40fd88a2124a028c05101f9024e2df8092856711dc15942cd88ca0e720b2c01102c90ade28582b685870be443842b988de35ca159c1a7073101060208822855b18bc327421188ca1c5c3d641e98c5e113446f41c591ae205499e82c32011070623e81c0833f1cac0cf41c1899e1914810901d046e08d4082819d1c1e489439191030bdd06f63018f62820304040cfc02b0e72389a0a2c35116a5012e025815c81ff4bcc5a440cf99820d4c64c40bf9a760d7c63f40b3828a38ba03dc27900aa01441144043808e0ee2008c1bf085a02cc0084015a7322a12008c01122a210b2008c1bf279a005421680111a1a191424e847f07924ff2008c015002210b42ca8ac90086124405f84cf13b218248a283cd083e3a2c3f5871d07223fa2021c5950c8a033c304914501fe010c03d40ff85720ab43649276819f1bcc06382b8817f1bcc063809c80f7375c05f4015a79a10b422b87b1019e067c216801508ae1254241872100f63be200ac42d033e033c2488419002a191c12081c5012a15bc07f90b2819f10b406784570f61033e0cf842d08ae033c03981bd092a120c39090b8837b10b420c9417224d033e0cf842d08ae06f403e87212832033c85c41bd885a115c9eb819f085a004418284190b2a19147cc82191a26364c1088b8123b217bc3408da2833f067c0de842d08ae0b44390832108863e620cfc19f085906f60088f991b26353c1968ae6829b0b341598fbe802300449e640cf89060bea061d39918c500460df842d002202ce8298f990e42417c07f845705f20c843988481043603643c480970e66392c096933480eb07044ec405380d6083a008c0750ade004200acb8113b1004603a8011085a115c2148053016601cc1ea80bf002a387425040b3885a014c008842900ea115c70e8e7b094201ea029c011085201d42168053018601cc267864508ae30ec059861121ea447c85c855b063e4bb43678415209e17ac21c87030f420ea2061c42900a601cc008842d08ae06f405f942d002a0124191831f094210fc3d083ac80a7004421480c3085a01d40828e7b019e0c540a6809d0c1239ec777805303d21a8c8874315899e184429983151ddd053673d8c531686405407f8603174605343178fcf17e9) (q (ReplayFast.packedGroup 6 0x144953800b00462f6c675821306d2113c23b84d50ee603f465f87f3033a0e741df40fd89aa35fc1c18c66804702240058051254e01f438a858b0706106c11f81bf00461fcc1ad819d18c2147488b8c6e80471dfc8bd8f8b04b20d44628400b80a24a9c044901100fa4ae40058c2d19d611d41b487150b1618f43b98df3197e1ecc6e888d91a022124305859527460efc1de83bb04f6008c20d8c67047e3ed412c83c51f15008e0ce80b70b164d94699820701ce01aa005c0892022014403e81f3065203f4953800b06b6068c0118c6080171c542c5872f024a06fc005855f240a35bc86c41f386a2014465b84b9181d0146044944f03e6022403e8051197e121438a858b2426064c0bf8505023a0a641a383430e521cb421a802b234d08fe6219446830f045c9cd405180a201f438a8187067e0fdc227863d059e372c42c872320424024082858b0a7e157c8c8874c830f01f40c380888467162c05b8411051e456438882e50a0a1b9c009827883e7022403e8351069e319c0c3c58b0e2a4d940c984f902ff0dcc0bf8f8c80a30224a27808920222f6c2388b9500a2061c5df4051a02201445ed41ef8f92211c17e41e5a32e0b3a07ed2a7011201f45df838f01f9061e1fb844f071a104407ec35b174103be32281f301e5022603e86e30112061c0778c9716a22ec4648846b190e44643b9885908260baa077c187011203bc66c8b691796079410c8d1b273903be0f78b79030e2f6c0ba8213011233ac077807d01fa32fc201823281fb1dcc23b8bdb04260da41f2844f05e60c544268847107a31241df80fd1a0206743ae8647048210c48d3423399d611dc1b483e51a020acc119884683df03bc0c3808900fa08fc1fa81ef06d2096c090828504890a5e38a858b0a090916244836908d644647f3877310b22f9442283030489096e1b4828506a22efa0f7c3f517a605d412d812109123f9c88c8cf510ba4e8c122880319e2067430281ee84b70d4465b423f964a2dc41b4846b0426113c88c87730a1621646a8812109124fbc4264233889e20fc99987c881df02240778ded083a36547cc4187830e321c0448c9106d22d446f6846704664e949d9911d047e3282119cc91190e325c25c8c0283470cfc61641878112068c0c381e599b22da46688c1b089624320c3c089034607940d18187046630b20c3d439233e23d467a40ef830e074407741e596f22dc425c8b3283470c44202408980fa098404482970112325c66c81a318ce09645bc83f900f6096a044c08903ca068c2388c8708922d441fa8423056a0e346e48c0283cb068c16d8089064a0794090893706b62e8468d8c6e83cb108c150844b08e20e340f2432586b62d0216dc44b0112068c25082a1084611c41c6833e852f2f6c64b8cd90346319c5bc83f90846141a12dc4231ded07965f98b950a0e306a0e1c47d2042407480492b1020a06749b88f8103c9068e03e83c901134f8c0d180888383121c0ca823d03860572044c07d052e325c66c8b79197e2f6c227817504b64e5c616858101120b0411040898c7a202440690210382200c8048cfd020a1814044815e84b733645ed817508f63404a1d8c2d090e096a14bc297286211c4825807d05b60c946568c0f177e44640ba885903da408406b832c864b0c941a88c8685130a2442c432da012162c9b743258c8a01f488c8859204240741a883dd18050b6e16d8cad1fce331a16dc351056b321c7f38ca0852f142c5a84289a042407432283dc84b733645ed8d010c721dc42fe8153033a048c11e415382ea07bc19b815284673f9c47a8c3483470cbc03ec32d04b6341403e81a304664ce420a8cf918e60fbc665827d080a1274786423380fa068c12d82971a09068e12d8d05170a08cc639832519f20fb423b87730346332c6e08c3913ce100c3f986311a1606743d9800711b2212415a83c0834714bc67c877318e62e141f681a305b60a22196c25b1a0a146c03e432584b6341403e8407170a1364119c07d04b634142928cf920363e742418ccb07e21dcc61c8abb0346236446d884910320f04196823280fb339403e8c7307f61bec12d8d05064a3294227845b26423bdc2078cf9080a30ec61c863d1afe332c240928a80fb096c6828325194a3394227845b08324d3c3d8905100fa332c67c8c392572358a192c25b1a0a149c19286fb170a22c40928c390a46467c6c892068a4f0c946528c73069e332a192cce5170a3294227825b1a0a116c3d88cf90ee611dc1928ccb05e6149c297c8b118710c9654f8d0b08060c9461c452786d208549948a648a4b096c1dc8d048a4744f477381568a43116c7c884948a3b31641b48c60897b049432284bc8a37116c20387b109b30db46e344c781761362251c0b720650cde25188008387070c0794297882a3e4480d41db8aea058426380f280fb02dc03d935320b60b9417781db052e0cdc040807d0dd60834291815e8a33116c3ff44f98aea14fca258c43052a03ca1dcc45b0f61056e05d858502b5096e27c825b1c310a16109847108960a140fa88590612213212dc25b19f20fac652825b19f2112c9f4425b89f2006427c8ca51872096c0bd835b18e5096e61c83b909f2329467283f7089618f47f391191b960ae468588590e460674810901d20122aec082876f0c16458c12d85ea877313e4652848d1d5e) (ReplayFast.packedGroup 6 0x67408282050046027c055843f01aa27d2095c63720420edc8058237296625f40d4812a82b306b4152404b80960564655804b16aa00a48cf8c0682b3012c5aa860302e600a4603847d02de4c745da862f02b105be0258b550052301c301863700222b6c63a938502dd05ce0258b550052301c654919f1956012c5aa8029180e033c0b7c8f5176904ae01d80028133429c8f293da80970a5c3718029052e0264594804b049e35b458c862f03d62d6c0958159a4da14449ed412ba6f20b4204cc04b013201f431b8603263a04dc095847f06da101c5e0862f03021942095c6370c0604ac31791710ca20aac4fd889d08a611f44058223044a204c9ed816f02e6000a095cdc1176d026698e8b890c5e180c31a93990ca2302444e880b1cde1db45fb8fbb08a63faa025c6e3182235b4737804b05a204ac195404b8c6e06bc02586510c5e2f02025c47d0c6e226c44e9021203a202c4b587b325621dbc0ce85bb176e31dc9c58adc80530264025802902b208e4654425190162274a614239987642041964159a06e0a5a014c04b013205640148239116232a211cc8b116ae17545dc862f14ce145c6584029813200a40ac8cae805300a40ac809916be39bc11c94171596003c0ea8a97070234dc2298251113a202c21482228473505c6b682d91136227480e880b178218bc9c582ab18f6101c977842504710b665e08d3719910ac6833938a8053056404c804b005232a20acc1591162026402582971951056637181588557299c63b425194ce2b720d7ca8116324e145a241598132012c3258adf19522d5c0ac82fd18f105663018635270a35b45dc4099835e22c404c804b04a2336a042d45d26a203dc21880850562060c11e912102b1094602c81af84a205940d780110533420424f425181320a641288af28533094404c804b067d09460d782510532116c828429984a202640d78c3b03aa116c241849b006e05141ab8b9884a306bc04c804b0c6a086412882990bea0cda14ccc81270a2f120d7c099009606bc80a8165053211ec1538bcc8533059419c85f7053106be04c82ab05b22bcc5b58635191206bc5e642d98132012c16c81d515d50b6604c82d9055702640258a0f06720aac19fc6e315d50ce63718b6285571b8c64082ab17890cde7cc8cd685b30d4c64441c784320b6208acb27270a2d4a04cc04b0132071c458811485b717d4a3e4115822a51443bf80010ee20e920e3c0990096071c16d8483093230ec0a2803685b711ec0e39417000a0a9e31781eb8ee223e20e3d037031238745ee4099813222c432581c6813307ac04c829703aa1b8c5934099852e0a9ca0b831f0dc6505c31a848308c20864324862d0b261db485a8599006e449411388d917aa1dc4832836d080e173495e8098854f075414b429984321dc4892926711b2187c8329453098a19242b9809b085507ae0f58461043222c40918649062a00a20e3c4610432048c3248315038d01662c582190c92026c02c41eba82e07ac317876d216a410c01b9455085907ae31a862f216a00dc2168649043218b42cc85f1054e15942b79383160d075e2b78344828b17d4317842c80970b6c12e804b05320b6c5aa814526aa2ed20a2c47105b611340f5872306c90166091805880970b6c12e804b05320b6c0a29355179906de2ff81e880970a6416d804b05320b6c0a2858b04324d5458d84010c6a048c3248561062a1c8c2238dca836317d4216404b824620142c09443036206dc025835106aa30f20a2c2db0c92048c2ba855d0ac21b4422682190136075c0a2432d8efe0ce4000432b8c0617d45ad409b8e56437404d8069098214fa18fc6030bea2c8a0cac3eb063d0456243836d272a102c0dc86d7032a0452192c35117650c5601791a684bb51440918649100a06c40db85750aba03cc2b0825d24a10516324812308da12342ba85610e4605140f5c62f0c6a429c6e587d103d6410216dc2db06070a6456d835f18ea05942fa877114a618bc80a8bb485fb1c840f0851285b70d6414c82db05fa00741a88acc85fb0e041a88acd059e059216dc3590532123454182db141e405405f42db92922a62167c2b329850ad67cc80048567226c80e8d5c854317d40024047808e44b214cc48d052f192c83e42858c962b4c30d8f6284b7216c122c80b04830b04a2c423f86b23dda119d139009e01240ab40538c16014a0f9c19302fe03ca0f7c60b0e49075ea2690dd078502be09680ae8347005c00981d6825b04b424584ae825b13c427e84ff1ca102bea5b8e5c814702bc0518020801701f400540fd8026066a07cc43b087e10441e940c98ec60842044c4150a4101f607c87212895002e03e8e1d00150146649812c805b163c0af4023840a02dc884400b811201f40058c870046213c3dd845b019223ac95b87ff18064a941ef846918fa324410a8c4704fa18f41b48773077a212446c87b720222ec4228832b03dd008e0058c87011201f464b802308e20e0c0df8c4719421dc41aa92ef18fa236401687f31092509c64840238016321c64b8c0322320ad442c90210a124022005c07d0dc60224005807d19b2008c60d838306b63162011c00b19b202248088bcb00464a9ca02402380fa002c0448cd920222f2c1a88cad0c7a1c54229823309960ae4361819d053205fc14b400b80fa1b8c044901100fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc328889d1016226c1948137001a0ac414b8c8085632274405889b204218bc194813708a6088ca5a803b25620a760b1824c81eb189c31580f4852f114407294c102ee05c4126d021042a000e23e824d00050a4e0338bdc83d3019c01b8c2e822702e425d8d7704ee14b4073943302260a5a033c29303d2019c14e844d08de0ab405c83f711e10ab62fa85ff037e342214ec00d0bea06fc671429380ce17d40df8be683d3019c01b85f5037e30da033c29300ce07a414e40678c5e019a152cfe717790a7601b826d05270a4c0f4862f001a2f341698fe717cd0a6630b8297a502134c03541e988de18dc32888a510c64f140068bcd03d23222149c037001a30741f18b9684972eac1258bc482570d4422683a302562162142ce0d087e21c2136c1a9182100b605c802c8497424c5cd41e98c6e18bc2378813033a07a41a8835b0096316c26783eb19a508d697988d32229016e02d8e4307a108b625f85bd253a016a085c22d0b9900de085825d04323e64002803708b60ed20efc36907c2445a0d6cd5d1901061e703802882f32a647f38a9c821716fc14c40fb86a22eba05dc5f5001d02ae9cb8004811316bc2514067864a2f02032c0fb1465003604e8189001a18bc033837b00ca00a432581df172d00361bd8065001a17d41bd80650052019c04e8eeb001a18cc181865080cf0dec032800d011217d4033408986f602740c480891dd60194055800d0b7e18bc0bc8351054a2ea2033c37b013a06240448eeb00ca02ac23c800d0c6616fc0ec93db0ca2204c085889b113a06b4810880b030e0d445e780bb296a03740334187813a0624775818717510226044809c804720640114191821243b20c3c37b00ca0034055811788f20a9a066c1dd1845019604e8eeb00ca033412584610eda0a141cc4065813a03341258191022e02dc20b8461216a3a2c56887390e861c3c3bf8439030e01920bccbcf054a2f62033c237046a019c0b181790fea0e1451581ad1499092e04e864b0495045e20b836d051e4564385935b0042045c6b2424ba6723aba0c8cd81013905660df82da819b1db404e819102b2105c1d78ad11bb2129421c837106de09b406680970691068e10782050be252020bec181192904f680e8565064d04ae317828b08de04ac125813c82b302740ac846102fa0644745876d28f60eaca3483ad040610e41b785bd21e6013404b4003a562000c804417d86da102c0be910882b302740df809d0346105483980050bea02740c48415000a18cc20583df053a0a4c14b815915e90a5e14b8d69102e41944e442938c660a4c6208ac0853b1054553415988ea06b40ac861f10250a5e1b0835b159d0a4e319810708de204c46f81ad089630fa0bec36d0e160a4c0be41a3a0e6027414b8d8103223a2c3b682050756068c99d42979dd60272149c21d07990a462d6833e850b1ea43a387ac84d70cdc0b2409d9cde02720efc6e320f906662b382ac830b0a6c1e7409d813a0a5a0b3cf9905f90276371809c81772f3c1118c8a81470cdc0b3409d86f605bc04e80a3050a0b4c16c40a385b20dec0b780d5014602ec2f88599030902ee04e82d90b0a136c7b18199017614a428a851f1ed23d2c79f86b9200e3c2ca3d853e83330dec0b782d90b0a460a08ec3410a6a1bb434f93a0813b192c04e90190f7d02761bd816f05b20354196864b068607445f780a315a6027206ac2ff022e039c06a40a38b0a028c0af8161023a03ca04ec1d117de41f43bf845509023e748868e8b298e1d9c00086ff0e12009c04381df03320e4c17f802104d60a74363809d066e0eca0efc77f00021db40e88bef03be0ccc30d85bd066e39f46678397061a3bfa0efce8b03be03cc08e84c884d70474158406585da0bbc14880d904d60bb401089f513c60a4c8c089a10b3e01921a1c64b05b20dec0b787bf09023e7480c83430aea12f4092844306890d1e9cc8c26868b43cc0af409da1a24a4c04e43438ce219cc28142d9a16a192c83e901905b20cdc01b42b1a56a0d1c14e89a0855b0ac4156433f999e16bc1d54339a60e22720a6c14d1c8d09ae056826a866f16fc24f422388a618bc1114169803205a2196c37b20e605ba195c6950dee4ec4380416f852e40640b78297001a012c0148e151ada2cd4593862f0bea11e440981ad16e50a966b481ad2042226c96294c30c3e1934152416f801a0a5c014919f0dc605ba181c89b203a124a0b7d019044e309a011c8db2249003614b8e15001a01f40b2400d8052012c14b82d9186e003465182fd08f218dc5f3862f02de008c32885ff1b0e3422006c029052e0b640068c3685fb4c74123400d85fa18bc31b828d170619448b8889b001a33da17ec16f263a2f9a011c89d1016226c8108453296a088c06b802285b33a2ca4b8f988037006c10642ab8ae63e64a4b8db084cb035c6bb424f8c062c7a0edc0b703b506be3228575269906a661783511809012e05581a9176a18bc01480ab180e06040558cab037e012a0d4c04b26ce02ac0148c0715b606bc63a8165060632a40d48bb5047318bc0c041af815600a4603804b035e2ed4317938b1012202c80e889d298632ac9798abb09da329a0d7c0ab06be32a40d4d3450095008e0b6802283032554a6140ab8156012a0b9c26509c905be01b90b481573604775832c8047105422a8235046e) (q (ReplayFast.packedGroup 6 0x2de01b8617001a307401e934517ea02dc12c83fb01f6103c77b4081806e00f49a28b970c5e30cc040841927fa17fc23f8346810300dc619800d183a00f49a28bf50de6170c1fd80fb081e3ca200bc03d083200349fe845b08fe120400b8080816f09c489e929b0459020605b82ef05ca1b3483f808101ce531c375401788b6531c13c801703b503ee31a844f172e26bc5fa8c27042609641b492f30ee612d423b823511ae236417a82f70ec220fc424838b077a09fc140836a814f531c25d858509a1006e05c801b1f81027e31b83390ca1022631786370ca2226c80e94c519c501a631a80fa80cf159c33e403d806e019c034809f0112040410b803d020e3e6423391a7000a530c3b892c50bea094c10585650ace13140828109014e531c3b18cbb00ee157a083c159007b019c044803700d2027c0808107014e00f46144107813e019c01b8467234e01a410b82b5113640749798c1f113e1f3c0068c150eba17d43b891250f361e5c60583df07f61b6c5f6828f2779040631a8ab1042e4a3408080a707ce194432a85651f32067c002877104a6082c2628dd282032ac423e889b20424074804933d25de04143918dff0009022632587bf020e040404f806900ce4c6c0bf818b011208a4002853d0a76530c2fa8771258a094c1058567098a041467f92251af105fe08381599136019c034821712420ad2083c037013e30ba080c09f00d22c1204fc067042e01a4080817f020e0564053809f001a00f46414159806e019c10b806902020564237864b0f7e4c6c04480050326248442c4193801a4f146444159801a027c5fc4107820201a40338217006e003444d88a510c6041c7cc815882ff0404034800d159a05fc0334159800a11bc80e800d278a06b2083d11917f104061af8067042e3e640ac863700d2019c002895506a217d41ad8651020e064c77a846f0c6e003411b81051fce2bcc57481010095064e40c88db298905660348067006e00340ac817f842e027a0acc159042e05fc2b38c1d014e305a0bfcf99000a0acc9624159842e2ab404fcf99013d03ee23888de8113062c69a853d045101a69b3806782fe019c0a080890c5e01a4033815900ce0494034803701f505fe044862f00d2019c01b8c99185e18dc0df81591a064724582417d8aea14320acc1bf020a033423e82db27b503362ba8119023e143403584bb0c2e16642db408980ce022406681418ae64f9a073c61704190226066803700d22e3c31b8215001a2eac033812517720d3c5cd8bab024a2ee41798088819b01a45ee40898b164d9405b8bc51756113c38a8fdb266e2f3c208819301120812034c0e7019a01a4317863700ce041423782372042216446483df102a202c806816d0346516406b828b2426003405f94ad15e602c41d1809702262bf2073c0cd006e517c034862f006e039c602825b01ce00dc60280cd155200345fc83a317f605042b38bff1afa0d845f54141806e039c60280690c6a18bc32982451139039e06680690c5e00dc073885b10c2202c42b945926ea035c31a86530aca42cc55981bf0be60012073c037019a003488c835f155903360348067019a18dc082846f046e18bc9c0844d0c6e097a066c03708e2039c2c58069089a019c0df850d054e0334089c1b302fd039e0338037024a09b2034c067020a003403480e70c6e11bc11b902110b20504225835f27860fdc54c40e7806e00345c580e700d3019c0348637020a11bc11b902110b20034092811302834f145d3411386a24464025410fa67a1c8c124406980ce04940894067821e01a401b8067052e2ff2033c03700ce01a40878141047205620a0c63515624e149c1856718521c1c150412b83d6003a087c03700d22e3c0068bab00ce2a7409594910ae62eac5e28a9d0e5e27440028ef5179e4dc45cd86a70496096474a810f028238aa095cbdd00d301a4095828b006e019c0be857328b62a9c85b87130e5e0f54a3c80bd1d3905f6145803706be3012095c17d00d218bc033812b0ae6090431b88091016408480e889d038a402ca5486510b8a003a095c17d00d2019c56c800d15e604ac05f835b15922bf4208828482fb019c01b800d01ce2ab2034c06900ce00340f4817d174e0d645d289d1013d07a65d9817d86be01a20acc1bf0009039e0df809f9fce0012034c03700ce2a4431b800d083e2a9454c8179000a0fdc1988dfe80cf00dc034863500ce027c07d81590c5e06fc0be80e7036f18bc16d8651113a202c16094b482b300dc0338069013e03ec0068bab177206fc5ec8ef5179e1c549098fdb03e6310c14a834f173503ee5c78c0b0c5e11ec0f581bf1855039e38a899c80d3019c2c5809f02b203ec0db80b90976185c6bb827723a614b407380690b2e0a620dbc62f036e08ec12041b7837e18dc238804b054e330c1fb81b681f7027c0df815b01f600341a88fe7174d056e152804a82b300dc04f8471022606fc1538c0d06a23002089c037170e0d445c4409f80ce162ca21815f02ba027c0f9839880cf07a40ad80670be205642ba811283d307a403382930c5e06fc681863712aa194214bc62f037e05f20adc29700ce17c432587bf037e0b6c14e80b90976161429a83411c161bb4267819302b50a762fa83a081bb226c81092b1113a202c3178453044652d406e829c852f019c0f482930c5e) (ReplayFast.packedGroup 6 0x664011808300fa06c4531885b10163de40a28b968363020c01181a9020206c43178b8f0dc62e5a0d8c1a9033218d401181b1094d06a60118083263a0cbc03e81a88333008c041801b03322c4c31781b103570404598419980360cbc59a40238046012c31b819915da020c0118199020206ac8cf8bbc8357020c080819900464c7407b81ab242633220d5c04b00c216a466041998046020c00d810116b601845af411782022c8a011c0830046045c0cc80cf00c218dc371871500fa01d464a8277036d0666030801b0dc601f403a8b4f06a22dda08bc199022e006c01e850f0722338a0ccc1170036143c5c140238132020c011807d028b1b8c0308075175e0d445ec40238132020c0118083020f2f9c080c1ab02023e62011c10700464b7a083c01b164d040610d817c8133020c197808301ee4c749b1864b045216cc6c74083813204045558083020e2fdc371835f1815041e04c81010096020c0b28fe722a2302a07dc72301f5040604186e301320404083803d028a517a0c8cb2d1b9a30520a2c165028a2c4c08e8b8a820f005c0b281010132020c0d8862f22a252840838b8a826b07140b2410181061b8c04c901528bd03ee7cc85731bfe44bc10e807f0269026631b808301f60264025810102ca005c37193a305a206440cc828b0cfa159c5dd419980962d5c5768bb88323012c54b8aed15010406371847d0b7e0a9c080409981f6020c0cc81910dc611e431b80052746026459c881911b61ed40e0c723036705046ff419f802e2dd42ff818a8133005c23c8381294a02620c8c0fb08f206440e2419981f605940c8816508f2071207dc083042e06640c981870dc616fc025919f01f5066610b8199030d0116022832a833308140418217032600f40e084670b7e3b8c38a928d274a469ca63901504f24d4c2d882d71eb63bfc022832b033e3d72041c0830332304423d81f3172e18bc0d981da83e7020c0cc8c11202a076e1a98c04836707ac0b2419981062ae20c0c81911b64bba041c083001b39bc00640838366020c0c08165002e31fc5af86371992075c0e38cc5178218040cc4181830218bc5e08193233e2d7a041c20d03662ce440c88db03b618bc084820b0ede07cc99e87232042226c11685f1051a1654105876f01063e641a6854d1a9d08b632a85650ace071c5f38be30c12020a106c1b3040b2ce440c88db08f24bba0f9c017224a05920edc1b31672206446d933d0e460424105876f29620cd40ed85650be20a34041c6451f323b9404181e9843a04d20edc565002e1c849d082ac838f085c0c341b395ce06cc57941c5870207aa0d9c1b302ca005c0078ad9089e0714547937911ea2c2c552860102ea027a0e2c8f5070107067cc800e836711e40f583810326467c54741af8b522e5a0d1c4ad26a1007600e80168327405400b418b802e2d2c9c28b1e830f3e64123417f813a2a0a017c141005d03be40580e480eb484c03a80ee82df04944e8415b86ce4bea073c37b1162039a096c1210381039e03085bf0036039a030c32f0dc60184096815b00b605bc60a8433178905be030812d02b6016c68d8169a33e2e2a0adc12d030d05661fa8068825b1b8c9aa80611b9a016408ed19f020f3f9c5c7410182b62ee2030c6e3065e006c04e806116c611c41538b1a80c3040400d8fe70bea2cb43b8847d110a1c543178061163d0406a18833681f72d6c7f38b5681cf192ca1887bf083a079c3b88fd4819b336c1e38cd28187192c81a40bd8e2e12c205dc2f90e6901963bb8064817309740b4409b8ae6026a019c649006502de32481c6805b191c0164089889212a2040c5f1025901d608f81ae80db012c656405b83b2027201ec37b02dd00ce9d2806c805b182c15e401b80fa005e01e80170dc606fc6518037005a006c3178017001a530c44d889d203a202ca628bf917fe0994072402d807a06fc00b802d0dc6328a016c02d003625542f9402d806e00f400b86e31809006e00b803d268a1b8c5d94017803601d4019862f002e18dc0eb8d7701ae52d4405889d0ca202ec23e946e8037005c01e802d003500ce0408032805b0334016401b8172185c2c2805b2166106400d84c680b7161425d811c806700f422d80170c2e01d49a284bb298e075c2b7847d17ce07ac3b885f504a6082c26281050a5a14ac2af80bd21ad005e00b803300ea18dc01e805b270a1b8c156405b8c5e11f40f581bf001d00ce040803d268a2f8c01e8033002e01d42ff9345154a159c32a889b2042407459c8bc125e64d5c5ea4033807a4d145f1803d268a003401980890de6016c5d14089807a4d140068bcc802f00f4371801680b7096436e8f00806744f494d8c4304e209cc773803300b6004c3389408802f005c01e8075001a116c3799321016e114c04480e718da18bc2ff809f02da030c23e81eb081e07bc63840e784b20fec7808f0b1dee1b74207849119e60d3c6ce8cc4811302dc37980e70112316a073c62f08fa07ac0df8cdc811317fc36e8f590c16022205bc6f3268a2f345d1934504b20fec5f186dd1f1202dc2ff860b1f4902de5f387711bfa3eba040c6e3007901d601e86e3010202dc01e9345006e2e5c55c862f27162024405901d113a4bcca618c2700ea30da05bc03d268a00dc0068b97183a084c2298635010202e422d80b7269e1ec46088d2f184d))) (q (ReplayFast.packedGroup 6 0x6c3258063025a048420189e70b0a1fcc0ab86270c36375c074406381ae006c0d585bf0f5e1c8c2ba81250abe35dc1bc4003a042000a022c01b0066007458980e708062c8a01dc03300cd006601d801500321b8c0198106807b00ac266403b803a005406a801b0066192c2df803b025a04844f385850fe6189c30d8233058a03a201dc03b00321b8c0344019802a007400c803d0076005400d8033003a01142248a6307ea216480e806300cf04045c9406388e2043c211838c808b00cc0808bd8807b005401d8033003a006408e403b802a006c0198117005300cc00d8061164d005631a803b005200e401e862f0ca2226c44e901d10163de407280d7002a4e1407f8263003900f601c8033007a09ac19b80450dc62f54984889b07362f8c0eb8be6808b18d401986e3022900f60198381290900e600b80110efe00e40114029807618d4019803d005218bc328889d114a202c4318f7901ca035c0319385008a062c1d18b48808b011400e4063950e0e8c5424029807600f40f3841d1b2a0ad4031803b007a09ac0148fe700f9018e01d803d17aa02141f2805b8c963e52014c033070229e40148a9c807b007400b8023007a18bc4e3889d1016039406b8045859a030a01ec01708ca008c019804b0e2e3f9ca0181cb179d00ee31a801d00c60114033862f08a2194444e880b1ef20394a60803b02e200f497486350066016c08a403d8c6a194444d801d0652093401e8a7a813b18d404e4067808a0074974804500b6019c05f845b006600749fb932117662f9c5d1859504b236443c140bf807a01a204ec7710432007450881330c9206740d0862d0aca164c08540698066467c5cb406780c6021202dc31d0039011603186350066016c022862f0ca22274452880b10c63de403380830315019e31786350ca2227440594c101ca3de442b8451042629fc543847112260dfc184842e808b016c031863500660114034809d08923f9c00293a300ce0fd40e08dca80cf00cc0338b20813b01a4031804500b600cc00e807d000a026639781b280fb00cc31a818b003a381c08e406980c6011402d80330c6a01f4002939700d21124238808507ea17645cb82b910c2067442b89d907362f8a042c033164d01f600e806920e600cc0d7835f162d01a60198bdc806f119401b404580660e040228a9c80c7007400b8a77002e016e232801d006f410c06194c70ec601dc01b404588e21124019801d14a601a4853876f07be0fd41f9872303f100ce02286e3008a00cc10b805b045e089c0b3405b842e3e640198045263a091c80a919f003a01140318c0500b605441ae8bf480b7011498e801d00b60a8c031849f048d016e022931d042e3e641238ab9233e00ca022c01d006601f4479805b08ce1c548d3807b298e1d8c03b860326a616c416b8eff1eb601147ae407d8c961efc0198559037900ce00e8033026e044403e8193013a085c0418859203a3e646ae824681070d7c88c8b4680fb085c7cc819300fa1b8c019813726a6027400e8111169601ec23391a70e2a091c2d885f51eb60c3c77f407d83262dec042819316e600cc03e8083166901f609b821700f902160c98467003a02141578b34810b064c00e803302222d4c9ab835d1685020e15180a280fb3bd40c34063a4ae418c9d280eb01d2060c15d403da0e60072019d3550066064c0bf403388ce192c019931d01ee3fe419787bf26c616cc9b44033807a1b8c019403d80664d145474033842e3e641238193006500de38b821105f2384c97540339fce2a1a014c44902b1008e00b801b02c9007600e86e300520074011821900b20ad2014c01d00c2008c041801d141e008a00ec023003a08647cc8cc90066007401b8023005237345e040378046075401e40338046007401b8b5e803b00cc371801d03b2008c10c8f99051a018c00e807d0736008c10c8f9900660754241847b0c6a00a432886210c5e2f9c5f1845b04ee35dc8928721062e235c5d9815b088901f600e802304323e6401981d50052226c44e901d10163de48928be68067008c0318137003a00a410c80331f3200146e6808317ba030c19240338046007403e8063026e08647cc80050bee00cc32a407d8046018c44d901d026e08647cc91250009018e031802300b201f40318083004501f60118a0f00c7007431a802300522bb4011806303aa22c45524063804608647cc803d00c6041c0024063807a008c324801d08f600a41bd85f7224a05e40f588d9024615d4832855d098a07da01ec02300c6030c05f401d807a1b8c03e847b0046086400e862f1f3207ac5c1401d803a2c9c03ec023007a005c840807d026e059461d849e80fb00f400e847b0046086445883811f3204aa01ec03d06b2007401e813700fa008c5bd80838c9208640f0814127b20c5203ec0170046192410c807d0097030c00b403d803a012c31a8023005200f4224808306ca1c8c1fb8dca8107008c54781e1047d00f60148a8701ce048c01e8b7680fb15cc38c809b087a02dc862404b88f6006c09a8016803b008c0ea8023009604dc10c8187004600a47f3801d141e2dea03ac3110109012e0118063141e064c54740338aca00ca01ec07509ad008e041801b004600f40258b290c6a02645768b88807b06a40cc80230106006c01e807d171605144a48c14828b1b8c60e407d8352) (q (ReplayFast.packedGroup 6 0x1a60838067183a190c0348ce30c0e4d22034c06916d6041c0338c1d1a36024c5e680cb19a5019e033807d1ac2041a001c0031bb906ae00184ca8017000c00541a9800607320d0c0031b85067e00189648333000c1bb419580064a9a0c9c00304dd06460018dae8317000c599418780062d420c1c00315f505fe0018ae482f3000c5ae417780062c420b8c003160505be0018cb682d3000c6684167800633c20b2c00319d5056e0018ca082b3000c683415780062f920a9c0031a0105460018d0a828b000c5ca413d8006309209ac003183504b60018c2c8257000c61c412580062ada090c00316f104760018cfc822f000c68241158006321a088c00315e1043e0018b688217000c66c41078006339207fc00316e103de0018b8481eb000c59240ef80062b5a075c003192103a60018c0281cf000c64b40e58006329206ec003168103560018c5881a7000c63040cf80062ec2066c00317b5030e0018be0817f000c5e540bb80062a8a05cc003174102ce0018c72815f000c56340a780062a32051c003177d027e0018cca813b000c65f409980062fa2046c00319f102160018b088107000c64e408188a6188a03ec0030f7a3392034c00319ca18540018f5119c9019e033806919b62bcc1ac8caf06c20d7c62d922d191101a666980cd1b822f348088b6a80cf336c2388067183a01a467192ef11b62064a57804516d501a6001933f19c9019e0018cdb19ca019c99f8ce280cf000c67292a9195e4b645b58d1b06a22f349718c8880c718f412a406187fa054a02dc0b31ce9012e0018404808b000c96c800a807f000c5788ab709722bea01dc0031b7100e60578081007212bc27a8fe480731404a514037804600ce0018dac8057000c64b9275160500a600184cb19b20fec633402380062c0c56b835115c900760018af107ee2c0a00bc003002d006e709828f082209a403b4019a03a4c5a00bc9f106ed0056001808c8023000c7ef400da342000e00680150dc6004400a801d0032005c001801b080601844a48cd6803700740018011002a018400c801700362d8c5b3844d1b9207745b04019803a005400880030036005c030816f18322d9c0678cd6802b005400880b90039005601580190046005400b8003003a004405d8bf908a6116c317801b0c9630641138d37182622744058223044a05b406b94c7024a00a2015c015002e18bc00c8ae10006338a014c575287e512c6bb80f50e12186c01585b88047000c00c8c1d002e18bc0088003019e2b840808cd68033000c008801b16d5005e0018033002200745e6806102de2f2200ac1010023004400a92e90039004600a8017004600640018011005200dc00280330132007201bc635000617dc69b9385113640740d6402996c60d7c5a34023802e18bc0088015000600740b282cf0c5e2d8c570906d0321006600b80110071005e0018033178a000c0198a99002e0d7c5d34017800600cc0088b1b002a00740b2906d02d10046008862f0046094400e8017002a0b3406b80110c5e012c0114011802e0044011803f002a00cc0018bc50046005c00e85f5042200dc3ae8195178500560228003002a180c5b540158052005400c863500064e1464440198076116c31a80290c5e00740b287210bea1dc48238651110a035c6de40158076116c31a8045005218bc001801d02fe299c3018ae90ca20c7400a8aad013a421c00c404b870e07aa022c03b0046005c008803f88ae1ffc24f403b8052000c025803900760d7c66d403b8186322201cc00302fe25245754029800600cc5e64019801e4e1464240158006007419480dd1599000e00186030032040400c801b0146006400d800315a6161400e80150dc617d405d945508b617c40968b3126ae029c9908b3f024a29ca00cc015003a4ba401d800300320594014828d0b2a00e43018635007e2d4c59a938b072a4e0c23e8809027a2dfa01fc1d7294900e610c822a805300cc001803b063e180c01985ff03ae2c8200ac04508e2005400d80290006079c01c80610e2a00fc3178d85296500e600a801b005200e2022c067002900e60f3805a802b00cc001802900720054224863503ce372c02d8723066e05940d98004807300a431a8003006600e40f385f500b60594031402980d200a4022801b000601f438a81011ade2b4a03ec5f5020218bc23882eb00362e0a034c04500cf000c301801b0bea04045bb4045807600a400180450bea00149cb83d72746529414582fa808b00cc31a85f502ca0114031c6032746067c54340458bea0f5c002403b802a000a014c003007600a401fc6030066006c08b4029800617dc014403b8032008c0b28005272e000c019803b0c0617c453c8b13067a020a01dc033049d00662fa8002802b17d40114003807618bc31a8651113a202c0728f791136407422882130006006400a801b003a00fc23b8369214e213439182f10a9e018a01fcb2b0806028a01dc0150032000c019801d008a019c113803f080600ea01fc03f00cf2e34201849f17a1000e00a813700ce18dc10a801d065218bc228809f0ca205dc0b8889b113a000c0774067802a006403386370066467c0808bd12916034a033c01b00662c7400d80331dea045a00cc015003a0ca409b86350032084c31784510ca2226c44e880b01ca53040bb81710006035c7bc901d01aa) (ReplayFast.packedGroup 6 0xf1c092807b2626235c1098717294204441b4818c8047404404689f1001605c405d8213030603bc85a81110342008c1e3812500f6122425a9391000a1dfc0ef8307061206747d88e8d1b5608f200ec08d0132027c005801d024a002c0b88033017611340c183e9007705c40d0807b02ed00ce005817100661d74005818308d60fa40d0800b007601ee31c80b28077002c99785fd0636003a019c467234d007604f8099011a02bc019803b06c20d64065801d027a05bc03d80d28197005409a806b01aa01ee0658944803b11ac38b846500f6095c00e81450172028c065c2670696012a03dc46b0e2e251419180a301ae07d201dc71708ca00540b2812d019a042c109845102ea0da4836809d08e6007412b832106460bc406b833a803b0da41f2845110824d0400e4033802a00cc01d80e306d2032c07380cd089e084c06d817500f5032e1af8126815f032c01d800b03b2005407180e506be02bc09640e581d2505c0ad40e382160d7c08a40cb84221d7406580e2815f2a7c05740e3825a04f40c89353002a05b409a8b4d207a1762065d417009500ee0b2835f01d500ae01d802a8167505c007409f8dc6023204cc08d0dc6002c6e0809902ca07640c1801502d20fd4a0540998462023404a800b1b8205940c18191002a05a402582890bb102563dd808d8132025404680f7013e3704095409f812a023404f809901ee2a7ca0b8150815f505c002409f815e019a04cc00b0126026400a80668133002c0498011012a02340df815106d202641ef8419016618e488b80cb1afe06749088133013d026604a808d0132054400580931466237443180e3012a023408b80150746019a071c09902a2032c071809f09124ff2071c09902a2002c065809322020d6408b40cb812a023477a812a8133038c04f80cb01ca4d9c08b8e010256025404683c7013103960719401013d032e04980e3013e025404694170256005403380cb0902400c6ce809881c7038c0058093021200b409540e3a82e04ac04a914f01190256005809303321efc22d847f012a1252057c015015d032e0088092812b0254057c00b01250256008840d0166002c049819906ae0d7404f80e520860be43d084b0810f467c0e3407b88ee00741d3822080db19d4341406b80da0d64085402d8c1601ac323802d25b901ae9c98129025e01ac9c88439272e4e4c043807b037630ec104816b083602c404a4087825e04a40dd838880f701ec0dd9393021a081a03dd393036a51447008095016230ec032c19302e205fc1aa80ae807b0eb41b68420804f00f4013405f87fa50ea003c06503b216fc246800717aa074404383e90eea017c5cb8d6d083a1dfc779405f8eea0fa4213400780ca024c06592e3091a100482d935301c605b41be8471000e1b6c13684ab051e065c02f807b05d1032e5cb846f030252ba032c0932862024c2df81d900164aa41188bd508e21dfc1f481a702361dc406585fd0c724bbc14f8065000e23645f1828304fa41942e7915309ce15fc0918eba8237069c1f481d90bfa1dd42338093274a16fc3bf848d1ada4474033841d02364c0c7e88ef31d7221142ac865f03a6231c7e58fc5033e1e720bbc471096d024e0bb8f5102ee185454781851572181c54a8b05001e024c57e8487143a346c552409382ee181c049800e830b06ac5478177030a0654007877100024d2c3bf419583562a3c0bb8195030b06ac547818502ee2c14224863d035a2a941fb8fe705720794007819d0ede18fc8b141ad8356404454741ab830a06b40d58b0507ea11bc0d8943b001d06c60bb860702ee18fc0d58b05030a256488c41ab8356003c0c283fd08fa50ec0d6c16d02ea4d4c55241ab820e05da0c2c17700ce06140c48b04832b18fc30782d483131ef485a41858c7a05dc0c28aa5089a062456483ff03ca0ae43b78771033a00d4007418983122b640338185154a0f1c57e836d08121db46954189830a2a941e38afd00ce0d6c564817b06a22b9a0c2c0670eda05dc0338189151e467c13a800e82b704540c3815b153e03aa067c185019e1ee45d941859ac2033a031c60d0aee018a0b9d0730249054e22d87ac824f41cc074401d82ea417400e41058ae2190408241078f7a4a8a082d43503f903e62b8916b0ea90366a3c925103f903262fe8312811701fc10c81e8810f06940d38c2680ef037c06c8443086e021c37f8321212100a63dd928c803b0da40ba87988037006c00e819507d600540c1401d8036061400e80a707ee0054087401d80360f7c014801d035600441fb835f022a0d64036828f090a01dc80f81348053006c00a83ff015e0f7c840812502f605fc014835101dd00a622e8172803705c400d80150051006e00d81070329006e0b88011030a04841ef80c9003601de242828f037250749e580f906ea049c992839f00ed006e80880cd02e2006c07380db1afa0474242828f002a042c228812d0c7a11f40e18809296a088430f816d03de054c3b885f90002243c0ce8abd01f20dd48fa932480370a3c3bd848500360b0c6e79247020a022c3b7820b025903260b88011035a03240c281afa1020482064c09d02e204b46c4881911b6410c06494c50ed204c400241ad806605c20c2c40107fa042c0058107802a05c2065cbc11a362d7a03ec4850ef20612033c10700ce30740348a9519b5)))) (q (q (ReplayFast.packedGroup 6 0x7400881930822009c09b9011002e40ac01b808d00560d64051800308ca1c5c00d90b91d3204ec06a402b826e04b404e8109003a119438b902b0822006c85c8e988023004400e81370052404400b8113005640ac208828f005a1c54025843505fe482c3d680a500a64b9a025c137028221c2015c02b05f202f2016c2f90586119438b8154802f185c30586150096146430a8016800f3d3c0038f36802f04dc00b802d0036016c208801c80b738bc02d814b027e3c9474c85391e4202bc9f040178c2a005a020c0871c71005e00b802b0422023200bc1370c2a01940158017026e00a417c84650f424baa016c615005a04dc032802b05f212c438b8010805b04dc30a860b0036080c0ff8ec103f63b640b18615026e076400280410002171c0168c4d07b2012a020c2a907b63c8c0448f2905c23bdc02090ff1e5d02260598f250ae60232016c615026e080c00d8f22804f022409b802d000a16fc01392c901b2022654a80278112009c09b80dd000a4e5c00e40dd8b7e42040254089a0e604dc044803681b304dc24f800481af06642ba800c81ab11340f640c3812201f406e40a781863d147ac80a71e75030e06b80c301aa3cd206bcf43015a3ce2036c06d0789001e27d800681ab13dc00340918122001a069c605000d034627a8006819713cc00340c989de001a061c4eb000d02ee27480068167139c00340af89c6001a056c4e1000d029e26f800681431374003408f8a02001a043c6dd000d00ae09b802a808f053c02340858c7a070a00fc01f01f9020e0cc800c8103118c5ee407d811e001a03ac0ad0142008201cc0390a6a001a035c00b005101a600384591e7d017e005800c80a30234028801502160d8406a80e300be01a43978e13003901a600a806a80bf005403e810a80a3098400e400f8ee2003a01dc0bf1fce033201ac1151fce039a017c2bf003900a600a800d805235b40064029805240540064029805205c4088800d2022029c1fa8449005e00d40078ff102e500d647a800c805f00dc014c08d00520032003c007006a00bc66a811d058e00ea01fc5a10a7d00ee01a800719fd00be0038035023a00bc028803b0be218543038b7519f618e43b88061033a069c0d2803f1dfa30a201dc007006a3d4408e4035813e2a5401a809f007601d4041919f0596003a01ac09f0f7a00ec0428075006a00bc028924900d211f402f8175010d017e01780510102320c02f8c9a810f467c66e403b80761b8c5bf4075813e1ef403a90b5182d01d604f87bd00762cbc01a802f00a211440ba822124922ffc06d8083156500d604f8075006a2a540428c16806b027c03a8809203a408401d808516ca4ac455d91a3033a1dbc01a8cdc810b062404f4083a662027a03ac09f101a01a4885875d0f9e202480e803b152a01d404194c516f9020e034809f101a00ec3e786e322161d7454a8075101240848d18d0880eb2cbc0648c3080d3041c04f403b80ea01a49518069288a00ea03ac06908b638a400e40698a321ef400e402f805e0d8c04686e3005f001c0348c29005e01d467d919f26ce2dd203ac1a3005d01a6003802f023a16240708074805f001c08e8009185240440438b74800f02bc0418007010a014403480f10b0e1c546d887b927e619040174069800e020c5858c33078e0d6401f8cc5141a21641b0911918da05ec0344085800e020c1648084815f020c00480830432190c2b880d1039e001c7cc80ab0e2a33141a88c9e815715c407c854301b222f2042d0152089001e00391410105001e041857f026e020c0428b7f265a346c003408581064b6c684803b1fce3bac0344083801602141af800b0352020c23280ab1fce05648d394c70ec604c2055c00b010a01f6246801080a3030c055807d1722030c0578bd700a24d2c59080b3233e2f7a059d2a30185014602880c2815f42d40618bc71fce4a8c5ef407d818601f4055c7b917c501f606186430cca15c4061407b8c721dc4200817680a34a8c01d403f82ce00fc2c49143007500fe01f8ce705ce059a01fc167007e32340788cf2807f0d7c57b403b8efe00043b88cee804f1d6400e400d804e42d401d80270dc6003201dc03b024a02ec01f800f003605c43b881e4807f4f34013c095007e009c0888d8b006d00fe0138111012a006c01d812502e211bc05d844d091e216480e90210f7e18f41e394c51b964ac40c180050e46067403e871500a1009e04a803b02e20dec01f80bb012a006c01d812502e211bc226848f10b2407401387bf0c7a53146e580fb0009009e24280bb012a006c01d812502e211bc226848f10b21b0c70193af07960a6c21a8301298e009a01dc03b017602240b8844d003601ec0bb8771015500ee05d808902e2113400d803a8113213c046407387620ca426d82a90dd20a3c73f8e730d760a1c81688a924fa494c7388c431ced008e114900f226601cc121401d811a0074011808900670054371812101fe043c1af8359030e05e482189450eba095c01940998132042c22680be8133112422880cc811306fc0254033811240f41d14023811a1b8c0058183003a029c046817108d6006c01181a1202202ec1e3812500f64c4c46c8849006603bc01b84891c021dfc04c8e1d022102661098369096a0ef4178830b04f64dcc7b54033801605c40c181a1202202ec226801b08d6) (q (ReplayFast.packedGroup 6 0x366a007c055006601a4016804d001d00ce0348057006600fa034c0a7004200cc0344017809a005a022c04500b1017606380018002009a02dc6a9031d016610d80df01e601da01ac001006900de069803680a7028c044404b80aa00c2003c03d0026001a024d355048d008e01180490d0e53349264045803a047c04e4025804a01c2017c051012900b6017802c807b012c029403b80e601ac044402f807a02ec0478f44800f001c01d8044805b3d040168f4e802f00bc00b401b80f200ac00bd13300bd003ea6680868003028402a8015004a006c00b8001001e01f40488771167d005e00d801700aa009405080c7002a01b4023803b800e023c01d401b804a015405080c7002e38c400d86f31c72032c003804f806638fa00dc055004a028406380171a2638c402a8015004a007c71a804b019638e40f1806f00b2026a00bc017009e028402a80250036024c03e80108037005c02d80a1004a01540638d1321d1005e00b801a807b38e40598e32802f015401e8017004a02840638057003e43a4693807d012500f601e8057007f36a4874403d8b5e16b402a805d092e333c01f842308be00f201fc5af00ba125c66785ad00aa009405083ab007d01760508055004a0264211803f80ba031c01f40998b5e16842d6805501521084148845d0752110404c40a9817a005405080050b5e16842d68055004a031c1b680bf075a030c0548c4d029a2d0c5d18d1b18d1030e3a98cce817f10dc04c40a9818602a405f80bb1ccd030e8008fef0192398205fc0b3015102f601286a30de21b1c8c88088814302ac00e80a10aba02e60be80a584360292050c02500aa02840be821b0011028600e815f02ba01e4062404b809602840688e32816b01e491392508163011c29f40af80a2426a015c079005502b62d080988157016c04240a99fea023c72d40a58b320262009c6cb0025028e36380128013166445d40038012000a04fc0ab0005027687c800281333b6c00140238046000a031c063000502565018002811b041400140898392000a043c1fd0005021696980028107450400140739ac2000a038ca93000501be45e800280cb450c0014061a17a000a02fd0850005016e32d800280af196400140558c2a000a028c6410005013e3dc8002808f15c400140358cc2000a019c65f000500c67a880028057000c7a8802b210a00bc0a79251117900be0019363029e07f2015c0030c8200a40fe820121d100a6001864100f201c48744027a292000a012c6130005007e2be8002803b15fc001401ba27e000a00ac6070005004e379805b0dd5000e02f808d0dc6000a005c64500dd000e0018a690119000e046801f05be007c001801500260234014800b026e00ac00d8423003a066c012841d28561cbc70981030ae639ea00fc003002a004c0468029001604dc015801b084600740cd80252272007c20e8027237200bca1589d90e5e384c0028103006a036c039402f811a000c014800b026e00ac00d80150846004c00e801f237215e485b831923f9007609b801d00fa389417194cd01823b2c74780790276050c7628e6b1d8e02b429c8ec2803b04dc2bc86e91d8e052c71280a90292050c7358e8f008e447c38c92048027000c00a801b084600a40158027011a00740098579016a3b1c0a58e248027023409b80030052009c00a801b084600740188013055200ac03e8e2505ba0b8c899804d1d7e3b2c7358ec30d26350494b401d80620aa4027804900ae015400e857900fa38847188e2b01b61a746db401d8092013c73d401b800600a4015813700360234760801d009e012473a8e2f00fa051c2bc8f24803b000c00a81370016006c014802b1d82007c04c91391db200744ec8005034a01ec096401d826e01f46ad400b80160072014c0290316023400580328053023409b86e30066387400d8121021e44641ac885902f24e8c042842300c900363de80948017027c014800b001a121c017802700a24e5c00286390bfa1dc46ea8060805306bc0058029272e00148408fe7021d01ae8ef805b1f0d019600680c7018638ba015c02b004d016e03286e700b615c406b406580ca016c89f406580b61b9c005808280b71a8c34f86a10dce019429f865f00b50196032857100ca1a8c35089bc80cb1a7c35086e700b7054c3df405380a63cda02cc5d72465014e71a80af1e81012e71880bb1e6900f601e8422807f00fc7248fcd0176023c7e391911fa5011671880cb1c7100fe7248fc301a23f3201dc0d11e7500b60648e34800f001c71a4021804200b479d80a11e8900b606580b31e6900ae0ba8050804f002c04f800d002a009c0a294170055009e013801c805700ec0ab4027813e003401380cf019a0d64051922d06c202e2013c02700d602fa013c02d011a0164046802d060a0514013802a806f01f40f8402d813e03341af800c8057027c0668157008a16a407a402782020aaa010cf411e6e02b47a740178dc60046046801114b22d4a008c027164e023400b8b7b0056024c0088b35078e28345b9885900420d445af4011843241cc09180108057005c1af8b7a804f005c5bd9355202a024c1af8b528043005c5bd835b223212ca00bc08d0f7a358404640118ae23b6c082803f1ea1000e00b8137002200dc0468193000605b400e902b0822044c10780b100421c6407685fa8007) (ReplayFast.packedGroup 4 0x18c023808700de4944029807900be013c028805a80431c8405890430b5a00c2009c0130075005e00b80570041005e043812f002e0192010c02100bd008e01b80328003000401140138106004a008c0830021019e04180810065019600094cc80c7000404f405980fa00ca005c00100150016000800480af000415b405180a24372029c00128f1013e09c8032809b0004060404581062f52015c083005500fe0418c2e805f020c033402981062f7200dc083172d003e02380650062003c017801b00a200cc02384c321d200a429e821b012e04e2017c08300a200040188047001e00bc046808b21d100f60278006806b17c403880d28067020c0008092805f005400dc01b000d003e0418053001d00b60238064800f020c003401b80aa006a015c04917cd007600e8ba2804f00743794021800201e4899401f80a216846a9401d80a2007c01a400988fa018a000c02f0002002400e80a500e900760048027004200b400e821d023202d42b04009804200740af807f02c2016400480f2804300cc029801d00560082019c01d00560084015801d010a1d0c2a38085006600ac00e803c8067053ca55402b805a00740158033008a18b2019c5a1004d00b605580268057009c00e8015005602e40af400f8066003c03480ab0b4218b46cc8d9f0166))) (q (ReplayFast.packedGroup 3 0x26004803f0012003c0178449000e006c03d80490012001c47a801a801f00240038d6d0035002e00c8800800f011c0308007089a005403d8004800f00240ec8025007e002c10c8047002e02b4003400b8012076401280d300b2002c01f8219043e011c0098017007202bc2619043016e00c2004c00900960042004c00f03b2009c010802b0012016400e8dc107720112015d19f00550086010919f000900860ec81d701a60164005401d80420072005c015001638da013c02703ae467c024402780b200d40ec801f008601340328079010d007e71b801f0079008602e80270081003e010821f004a00b400780628063) (q (ReplayFast.packedGroup 1 0x402a8010800301cc006802500b2034c00481d90006000400f40038012086400184011f320014003800b0046067450880668007002400380030051) (ReplayFast.packedGroup 0 0x4700c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37789 : (runProg 6 (evenMask 217) (s37789,get4 s37789 0) p37789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h63 h64 h80 h88 h102 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z7807 u64 64),(R u1 Z3 1)⟩,⟨Z607,Z4382,Z607,Z607⟩,⟨(R u60 Z1432 60),Z5216,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2260,Z6594,Z2260,Z2260⟩⟩,⟨⟨(R u65 Z128 65),Z3689,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z945,Z4737,Z945,Z945⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4008,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1083 93),Z4853,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5738,Z1837,Z1837⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R Z7405 u16 16) u80 80),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z491,(R Z4175 u56 56),Z491,Z491⟩,⟨Z1316,Z5042,Z1316,Z1316⟩,⟨(R u103 Z2066 103),Z6238,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z3049 u124 124),Z7498,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4450,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1464 u124 124),Z5248,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z173,Z3762,Z173,Z173⟩,⟨Z984,Z4762,Z984,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5494,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,⟨(R Z1143 u88 88),Z4911,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1860,Z6006,Z1860,Z1860⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7434 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z516,Z4216,Z516,Z516⟩,⟨Z1352,Z5083,Z1352,Z1352⟩,⟨(R u106 Z2164 106),(R (R Z6330 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u126 Z3195 126),Z7537,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4496,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),Z5316,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6801,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z189,Z3825,Z189,Z189⟩,⟨(R u24 Z1002 24),Z4788,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5538 u56 56),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2589 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z360,Z4102,Z360,Z360⟩,⟨Z1193,Z4947,Z1193,Z1193⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z6082,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2874,(R (R Z7453 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z548,Z4266,Z548,Z548⟩,⟨Z1384,(R Z5111 u56 56),Z1384,Z1384⟩,⟨Z2197,Z6406,Z2197,Z2197⟩,⟨Z3317,Z7690,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z907,Z4567,Z907,Z907⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5358,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6862 u64 64),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z270 u38 38),Z3976,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1031,Z4816,Z1031,Z1031⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨Z2660,Z7309,Z2660,Z2660⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4142,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1218 24),Z4979,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6154,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u60 Z2961 60),(R (R Z7472 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z573,Z4327,Z573,Z573⟩,⟨Z1414,Z5152,Z1414,Z1414⟩,⟨Z2230,Z6522,Z2230,Z2230⟩,⟨Z3372,Z7742,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3451,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z614 u80 80),Z4403,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1441,Z5223,Z1441,Z1441⟩,⟨(R u106 Z2270 106),Z6614,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z959,Z4741,Z959,Z959⟩,⟨(R u93 Z1593 93),(R Z5439 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6952,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z308,Z4028,Z308,Z308⟩,⟨(R u24 Z1098 24),Z4863,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1847,(R Z5775 u56 56),Z1847,Z1847⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7409 u16 16) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z497,Z4198,Z497,Z497⟩,⟨Z1327,Z5059,Z1327,Z1327⟩,⟨(R u102 Z2071 102),Z6262,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u60 Z3060 60),Z7516,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R Z4456 u56 56),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1473 29),Z5258,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6770,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z177,Z3793,Z177,Z177⟩,⟨Z989,Z4769,Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z7084,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4070,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨Z1864,Z6030,Z1864,Z1864⟩,⟨Z2817,(R (R Z7438 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z524,Z4234,Z524,Z524⟩,⟨Z1356,Z5090,Z1356,Z1356⟩,⟨(R u106 Z2171 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),Z7549,(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4515,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5323 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z193,Z3860,Z193,Z193⟩,⟨(R u24 Z1006 24),(R Z4795 u56 56),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1788 u39 39),(R Z5573 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4108 u56 56),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1198 u88 88),Z4954,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2008 103),(R Z6098 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2883,(R (R Z7459 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z556,Z4276,Z556,Z556⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨Z2210,Z6422,Z2210,Z2210⟩,⟨Z3321,Z7705,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,Z4674,Z922,Z922⟩,⟨Z1553,(R Z5369 u56 56),Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3986,Z281,Z281⟩,⟨(R Z1038 u88 88),Z4826,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨Z2673,Z7314,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z4986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z6170,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u126 (R u106 Z2989 106) 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u126 (R u106 Z2989 106) 126),(R u126 (R u106 Z2989 106) 126)⟩⟩,⟨⟨Z580,Z4346,Z580,Z580⟩,⟨Z1419,(R Z5183 u56 56),Z1419,Z1419⟩,⟨Z2238,Z6538,Z2238,Z2238⟩,⟨Z3382,Z7750,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z618,(R Z4407 u56 56),Z618,Z618⟩,⟨Z1447,(R Z5231 u56 56),Z1447,Z1447⟩,⟨Z2277,Z6638,Z2277,Z2277⟩⟩,⟨⟨Z160,Z3735,Z160,Z160⟩,⟨Z968,Z4751,Z968,Z968⟩,⟨Z1639,Z5449,Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z7039,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4034 u56 56),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1111 24),(R Z4894 u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1851,Z5962,Z1851,Z1851⟩,⟨(R u102 Z2772 102),(R (R Z7414 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u106 Z501 106),Z4204,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1335,Z5063,Z1335,Z1335⟩,⟨Z2076,(R (R Z6294 u16 16) u80 80),Z2076,Z2076⟩,⟨(R u60 Z3067 60),Z7526,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z724,Z4472,Z724,Z724⟩,⟨(R u93 Z1484 93),Z5271,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z6783 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z181,Z3810,Z181,Z181⟩,⟨(R u24 Z994 24),Z4773,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5521,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2558 113),Z7089,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4078,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1158 24),Z4931,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1868,Z6046,Z1868,Z1868⟩,⟨(R u103 Z2829 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z539,(R Z4238 u56 56),Z539,Z539⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨(R u106 Z2178 106),Z6366,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7566 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4531,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5335,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6842,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1017,Z4802,Z1017,Z1017⟩,⟨(R u103 Z1797 103),Z5593,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z383,Z4126,Z383,Z383⟩,⟨(R u24 Z1203 24),Z4961,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2013 103),Z6114,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2891 u88 88),(R (R Z7463 u16 16) u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z561,(R Z4298 u56 56),Z561,Z561⟩,⟨Z1406,Z5132,Z1406,Z1406⟩,⟨Z2215,Z6442,Z2215,Z2215⟩,⟨Z3337,Z7716,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z930,(R Z4680 u56 56),Z930,Z930⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5404 u56 56),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3992,Z285,Z285⟩,⟨Z1042,Z4833,Z1042,Z1042⟩,⟨Z1829,Z5667,Z1829,Z1829⟩,⟨(R Z2678 u124 124),Z7330,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,⟨(R u93 Z1287 93),Z4997,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6190,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z590 u16 16),Z4352,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1423 60),Z5202,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2242,Z6558,Z2242,Z2242⟩,⟨Z3390,Z7776,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4427,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1456,Z5241,Z1456,Z1456⟩,⟨Z2286,(R Z6670 u64 64),Z2286,Z2286⟩⟩,⟨⟨Z165,Z3756,Z165,Z165⟩,⟨Z979,Z4755,Z979,Z979⟩,⟨(R Z1655 u80 80),(R Z5460 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4052,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1138,Z4907,Z1138,Z1138⟩,⟨Z1856,Z5986,Z1856,Z1856⟩,⟨(R u102 Z2776 102),(R (R Z7419 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u106 Z505 106),Z4212,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1346,Z5075,Z1346,Z1346⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7532,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z749 u16 16),Z4491,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5303 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6787 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z185,Z3818,Z185,Z185⟩,⟨Z998,(R Z4780 u56 56),Z998,Z998⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5528 u56 56),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2578 49),Z7126,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z354,Z4083,Z354,Z354⟩,⟨Z1186,Z4939,Z1186,Z1186⟩,⟨(R u102 Z1963 102),Z6066,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2868,(R (R Z7446 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z544,Z4256,Z544,Z544⟩,⟨Z1376,Z5104,Z1376,Z1376⟩,⟨(R (R u106 Z2185 106) u110 110),Z6386,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u126 Z3304 126),Z7590,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z4536,Z894,Z894⟩,⟨(R u93 Z1529 93),Z5347,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2466,Z6850,Z2466,Z2466⟩⟩,⟨⟨Z255,Z3883,Z255,Z255⟩,⟨Z1024,(R Z4809 u56 56),Z1024,Z1024⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨(R u113 Z2617 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4134,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u24 Z1209 24),Z4969,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2023 103),Z6138,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2933 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4318,Z565,Z565⟩,⟨Z1410,Z5142,Z1410,Z1410⟩,⟨Z2221,Z6502,Z2221,Z2221⟩,⟨Z3352,Z7734,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,Z4733,Z934,Z934⟩,⟨(R u29 Z1567 29),Z5420,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4000,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1070 93),Z4843,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R Z5698 u56 56),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4170,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1304,Z5007,Z1304,Z1304⟩,⟨(R u103 Z2062 103),Z6206,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z3045,Z7491,Z3045,Z3045⟩⟩,⟨⟨Z599,Z4372,Z599,Z599⟩,⟨Z1427,Z5209,Z1427,Z1427⟩,⟨(R u60 Z2250 60),Z6574,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3417,Z7798,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,(R Z7822 u64 64),(R u1 Z4 1)⟩,⟨Z611,Z4398,Z611,Z611⟩,⟨(R u60 Z1433 60),Z5217,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2261 60),(R Z6598 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z954,Z4738,Z954,Z954⟩,⟨(R u93 Z1582 93),Z5433,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z294,Z4010,Z294,Z294⟩,⟨Z1091,Z4854,Z1091,Z1091⟩,⟨Z1838,(R Z5739 u56 56),Z1838,Z1838⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7406 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4176 u56 56),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1321,(R Z5043 u56 56),Z1321,Z1321⟩,⟨(R u102 Z2068 102),Z6242,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7499,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z694 u16 16),Z4451,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1465 u124 124),Z5252,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2305 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z174,Z3763,Z174,Z174⟩,⟨Z985,Z4763,Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5495 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4062,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1144 u88 88),Z4915,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1861,Z6014,Z1861,Z1861⟩,⟨Z2787,(R (R Z7435 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z518,Z4230,Z518,Z518⟩,⟨Z1353,(R Z5084 u56 56),Z1353,Z1353⟩,⟨(R u106 Z2165 106),(R (R Z6334 u16 16) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u126 Z3202 126),(R Z7538 u64 64),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R Z4498 u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),Z5317,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6809,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨Z1003,Z4789,Z1003,Z1003⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5545,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2590 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z363 24),Z4103,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1195 u88 88),(R Z4948 u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z6086,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2877,(R (R Z7454 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z550,Z4270,Z550,Z550⟩,⟨Z1385,Z5115,Z1385,Z1385⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,⟨Z3318,(R Z7696 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,Z4568,Z908,Z908⟩,⟨(R u93 Z1534 93),(R Z5359 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6863,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z275,Z3978,Z275,Z275⟩,⟨Z1035,Z4820,Z1035,Z1035⟩,⟨Z1822,(R Z5639 u56 56),Z1822,Z1822⟩,⟨Z2661,Z7310,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u24 Z1224 24) u56 56),Z4980,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6158,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u126 (R u106 Z2978 106) 126),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u126 (R u106 Z2978 106) 126),(R u126 (R u106 Z2978 106) 126)⟩⟩,⟨⟨Z574,Z4328,Z574,Z574⟩,⟨Z1415,(R Z5153 u56 56),Z1415,Z1415⟩,⟨Z2235,Z6525,Z2235,Z2235⟩,⟨Z3373,(R Z7747 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z615,Z4404,Z615,Z615⟩,⟨Z1442,Z5224,Z1442,Z1442⟩,⟨(R u106 Z2272 106),Z6618,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z148,Z3719,Z148,Z148⟩,⟨Z960,Z4745,Z960,Z960⟩,⟨(R Z1604 u127 127),Z5443,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2521 113),Z6953,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,Z4031,Z314,Z314⟩,⟨(R u24 Z1099 24),(R Z4864 u56 56),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1848,(R Z5853 u56 56),Z1848,Z1848⟩,⟨(R u126 Z2769 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u106 Z498 106),Z4200,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1328,Z5060,Z1328,Z1328⟩,⟨(R u102 Z2072 102),Z6266,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u60 Z3061 60),Z7520,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4469,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1475 29),Z5262,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3794,Z178,Z178⟩,⟨(R u24 Z990 24),Z4770,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5515,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z7085,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4072,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1152 24),Z4925,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1865,Z6034,Z1865,Z1865⟩,⟨(R u103 Z2819 103),(R (R Z7439 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z529,Z4235,Z529,Z529⟩,⟨Z1357,Z5091,Z1357,Z1357⟩,⟨(R u106 Z2172 106),Z6350,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7550,(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4516,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5328,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6839,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R u24 Z1007 24),Z4799,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1789,(R Z5577 u56 56),Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4122,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1199 u88 88),Z4955,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2009 103),Z6102,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2888 u88 88),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z557,Z4292,Z557,Z557⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨Z2211,Z6426,Z2211,Z2211⟩,⟨Z3327,Z7710,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z923,Z4675,Z923,Z923⟩,⟨(R u29 Z1554 29),Z5376,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3988,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1039,Z4827,Z1039,Z1039⟩,⟨Z1826,Z5658,Z1826,Z1826⟩,⟨(R Z2675 u124 124),Z7316,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,⟨(R u29 Z1261 29),(R Z4987 u56 56),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R Z6174 u16 16) u80 80),(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R (R Z2054 u38 38) u39 39) u56 56)⟩,⟨(R u126 Z2990 126),(R (R Z7481 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z581,Z4348,Z581,Z581⟩,⟨(R u60 Z1420 60),Z5193,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2239,Z6542,Z2239,Z2239⟩,⟨Z3384,(R Z7753 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4408 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,Z5235,Z1450,Z1450⟩,⟨(R u106 Z2279 106),Z6658,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z162,Z3737,Z162,Z162⟩,⟨Z969,Z4752,Z969,Z969⟩,⟨Z1645,(R Z5450 u56 56),Z1645,Z1645⟩,⟨(R u49 Z2526 49),Z7054,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4036 u56 56),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1114,Z4904,Z1114,Z1114⟩,⟨Z1852,(R (R Z5970 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2773,(R (R Z7415 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z502,Z4206,Z502,Z502⟩,⟨Z1336,Z5067,Z1336,Z1336⟩,⟨Z2083,(R (R Z6298 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u60 Z3068 60),Z7528,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4474,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5273 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z182,Z3811,Z182,Z182⟩,⟨(R u24 Z995 24),Z4774,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5522,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2575,Z7091,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z346 103),Z4079,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1161,Z4932,Z1161,Z1161⟩,⟨Z1869,Z6050,Z1869,Z1869⟩,⟨(R u103 Z2832 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z541,(R Z4239 u56 56),Z541,Z541⟩,⟨Z1368,(R Z5098 u56 56),Z1368,Z1368⟩,⟨(R u106 Z2182 106),Z6374,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7581,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4532,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5336 u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6847 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1018,Z4803,Z1018,Z1018⟩,⟨(R u103 Z1798 103),(R Z5594 u56 56),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z7206,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z4128,Z386,Z386⟩,⟨(R u24 Z1204 24),(R Z4962 u56 56),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2020 103),Z6118,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2892 u88 88),(R (R Z7464 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z562,(R Z4300 u56 56),Z562,Z562⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨Z2217,(R Z6446 u64 64),Z2217,Z2217⟩,⟨Z3339,(R Z7722 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,(R Z4694 u56 56),Z931,Z931⟩,⟨(R u29 Z1564 29),(R Z5408 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3994,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u29 Z1044 29),(R Z4834 u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R Z5668 u56 56),Z1830,Z1830⟩,⟨(R Z2679 u124 124),Z7351,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z470,Z4166,Z470,Z470⟩,⟨(R u93 Z1292 93),(R Z4998 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6194,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7486 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4354 u56 56),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,Z5203,Z1424,Z1424⟩,⟨Z2247,Z6562,Z2247,Z2247⟩,⟨Z3395,(R Z7781 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4428,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1461 u124 124),Z5242,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2293 u124 124),Z6690,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z166,Z3758,Z166,Z166⟩,⟨Z980,Z4756,Z980,Z980⟩,⟨(R (R Z1656 u80 80) u88 88),Z5467,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z331,Z4054,Z331,Z331⟩,⟨Z1139,Z4908,Z1139,Z1139⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7420 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z506,Z4213,Z506,Z506⟩,⟨Z1347,Z5077,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7533,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z750,Z4492,Z750,Z750⟩,⟨(R u93 Z1490 93),Z5313,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z186,Z3821,Z186,Z186⟩,⟨Z999,Z4784,Z999,Z999⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5532,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2579 49),Z7150,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4084,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1187,Z4941,Z1187,Z1187⟩,⟨(R u102 Z1966 102),Z6070,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2869,(R (R Z7447 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z545,Z4258,Z545,Z545⟩,⟨Z1380,Z5105,Z1380,Z1380⟩,⟨(R (R u106 Z2187 106) u110 110),Z6390,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u126 Z3305 126),Z7605,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,⟨Z904,(R Z4538 u56 56),Z904,Z904⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5348 u56 56),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2467,(R Z6855 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨Z1025,Z4813,Z1025,Z1025⟩,⟨Z1818,(R Z5604 u56 56),Z1818,Z1818⟩,⟨Z2628,(R (R Z7298 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z402 u88 88),Z4135,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u24 Z1212 24),Z4973,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6142,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R Z2942 u125 125),(R (R Z7469 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z567,Z4320,Z567,Z567⟩,⟨Z1411,Z5143,Z1411,Z1411⟩,⟨Z2222,Z6506,Z2222,Z2222⟩,⟨Z3353,Z7735,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,Z4734,Z936,Z936⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5425,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z4002,Z290,Z290⟩,⟨(R u93 Z1076 93),Z4844,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5711,Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,Z4171,Z486,Z486⟩,⟨Z1307,(R Z5008 u56 56),Z1307,Z1307⟩,⟨(R u103 Z2063 103),Z6210,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7492,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z600,Z4373,Z600,Z600⟩,⟨(R u60 Z1428 60),Z5210,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2251,Z6578,Z2251,Z2251⟩,⟨Z3422,Z7799,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3436,(R Z7826 u64 64),(R u1 Z8 1)⟩,⟨(R Z612 u80 80),Z4400,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1434,(R Z5218 u56 56),Z1434,Z1434⟩,⟨(R u60 Z2262 60),Z6602,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z957,Z4739,Z957,Z957⟩,⟨(R u93 Z1590 93),Z5437,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z4012,Z300,Z300⟩,⟨Z1095,(R Z4855 u56 56),Z1095,Z1095⟩,⟨Z1840,(R Z5743 u56 56),Z1840,Z1840⟩,⟨(R u102 Z2763 102),(R (R Z7407 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u106 Z495 106),Z4190,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1322,(R Z5047 u56 56),Z1322,Z1322⟩,⟨(R u102 Z2069 102),Z6254,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u60 Z3054 60),Z7513,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z4452,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),Z5253,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6749 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z175,Z3764,Z175,Z175⟩,⟨Z986,(R Z4764 u56 56),Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5499 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4066,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1145 u88 88),Z4916,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1862,Z6018,Z1862,Z1862⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7436 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z519,Z4231,Z519,Z519⟩,⟨Z1354,Z5088,Z1354,Z1354⟩,⟨(R u106 Z2166 106),(R (R Z6338 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),Z7546,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,(R Z4500 u56 56),Z776,Z776⟩,⟨(R (R u93 Z1499 93) u125 125),Z5321,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6816,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨Z1004,Z4793,Z1004,Z1004⟩,⟨Z1765,(R Z5547 u56 56),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4104,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1196 u88 88),Z4952,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6090,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2878,(R (R Z7455 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z551,Z4273,Z551,Z551⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨Z2199,Z6414,Z2199,Z2199⟩,⟨Z3319,Z7703,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z920,Z4572,Z920,Z920⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5367,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6868 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z276,Z3979,Z276,Z276⟩,⟨(R Z1036 u88 88),Z4821,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1823,(R Z5643 u56 56),Z1823,Z1823⟩,⟨Z2664,Z7311,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u24 Z1226 24) u56 56),Z4981,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨(R u126 Z2979 126),(R (R Z7475 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z575,Z4330,Z575,Z575⟩,⟨Z1416,Z5178,Z1416,Z1416⟩,⟨Z2236,(R Z6530 u64 64),Z2236,Z2236⟩,⟨Z3375,Z7748,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3454,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z616 u80 80),(R Z4405 u56 56),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1444,Z5229,Z1444,Z1444⟩,⟨Z2273,Z6622,Z2273,Z2273⟩⟩,⟨⟨Z158,Z3722,Z158,Z158⟩,⟨Z962,Z4746,Z962,Z962⟩,⟨Z1606,Z5444,Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R Z7036 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z321,Z4032,Z321,Z321⟩,⟨(R u24 Z1107 24),Z4889,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1849,Z5954,Z1849,Z1849⟩,⟨(R u102 Z2770 102),(R (R Z7412 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z499,Z4202,Z499,Z499⟩,⟨Z1329,Z5061,Z1329,Z1329⟩,⟨Z2074,Z6270,Z2074,Z2074⟩,⟨(R u60 Z3062 60),Z7522,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4470,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1477 29),Z5263,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R Z6780 u16 16) u80 80),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩⟩,⟨⟨Z179,Z3799,Z179,Z179⟩,⟨Z991,Z4771,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5516,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z7086,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z4074,Z343,Z343⟩,⟨(R u24 Z1154 24),Z4926,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1866,Z6038,Z1866,Z1866⟩,⟨Z2820,(R (R Z7440 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z531,Z4236,Z531,Z531⟩,⟨Z1358,Z5092,Z1358,Z1358⟩,⟨(R u106 Z2176 106),Z6358,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z7551 u64 64),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4529,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5330,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2446,Z6840,Z2446,Z2446⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1008 24),Z4800,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1791 u39 39),Z5587,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4123,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1200,Z4956,Z1200,Z1200⟩,⟨(R u103 Z2010 103),Z6106,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2889 u88 88),(R (R Z7461 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z559,Z4295,Z559,Z559⟩,⟨Z1396,(R Z5123 u56 56),Z1396,Z1396⟩,⟨Z2212,Z6434,Z2212,Z2212⟩,⟨Z3328,(R Z7711 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,Z4676,Z924,Z924⟩,⟨(R u29 Z1555 29),(R Z5378 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6907,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3990,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1040 u88 88),Z4828,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1827,(R Z5659 u56 56),Z1827,Z1827⟩,⟨(R Z2676 u124 124),Z7318,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z459,Z4150,Z459,Z459⟩,⟨(R u93 Z1281 93),Z4991,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6178,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u126 (R u106 Z2991 106) 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u126 (R u106 Z2991 106) 126),(R u126 (R u106 Z2991 106) 126)⟩⟩,⟨⟨Z585,Z4350,Z585,Z585⟩,⟨Z1421,Z5197,Z1421,Z1421⟩,⟨Z2240,Z6546,Z2240,Z2240⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4424,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,Z5236,Z1451,Z1451⟩,⟨(R u106 Z2281 106),Z6662,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z163,Z3739,Z163,Z163⟩,⟨Z970,Z4753,Z970,Z970⟩,⟨(R (R Z1653 u80 80) u88 88),Z5458,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z4050,Z328,Z328⟩,⟨Z1128,Z4905,Z1128,Z1128⟩,⟨Z1853,Z5974,Z1853,Z1853⟩,⟨(R u126 (R u102 Z2774 102) 126),(R (R Z7416 u16 16) u80 80),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R u106 Z503 106),Z4210,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1344,Z5068,Z1344,Z1344⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6306 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3072 60),Z7529,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4476,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5298,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6785 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z183,Z3813,Z183,Z183⟩,⟨(R u24 Z996 24),Z4778,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1735 u38 38),Z5526,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2576 49),Z7092,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z347,Z4080,Z347,Z347⟩,⟨Z1164,(R Z4933 u56 56),Z1164,Z1164⟩,⟨Z1870,Z6058,Z1870,Z1870⟩,⟨(R Z2835 u127 127),(R (R Z7444 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z542,(R Z4240 u56 56),Z542,Z542⟩,⟨Z1369,Z5102,Z1369,Z1369⟩,⟨(R (R u106 Z2183 106) u110 110),Z6378,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7582,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4534,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5341,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6848,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z244 u101 101),Z3881,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1019,Z4807,Z1019,Z1019⟩,⟨(R u103 Z1808 103),Z5598,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z7208,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z392,Z4130,Z392,Z392⟩,⟨(R u24 Z1206 24),Z4966,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2021 103),Z6130,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2921 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z563,Z4314,Z563,Z563⟩,⟨Z1408,(R Z5134 u56 56),Z1408,Z1408⟩,⟨Z2219,Z6494,Z2219,Z2219⟩,⟨Z3341,(R Z7732 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R Z4695 u56 56),Z932,Z932⟩,⟨(R u29 Z1565 29),Z5418,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z3996,Z287,Z287⟩,⟨(R u29 Z1050 29),Z4838,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨(R Z2680 u124 124),(R (R Z7398 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z471,Z4167,Z471,Z471⟩,⟨(R u93 Z1293 93),Z5002,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6198,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u60 Z3009 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z593,(R Z4356 u56 56),Z593,Z593⟩,⟨Z1425,(R Z5204 u56 56),Z1425,Z1425⟩,⟨(R u60 Z2248 60),(R Z6566 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3412,(R Z7786 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4432,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u124 124),(R Z5243 u56 56),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2297 45),Z6694,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z167,Z3759,Z167,Z167⟩,⟨Z981,Z4757,Z981,Z981⟩,⟨(R (R Z1657 u80 80) u88 88),Z5468,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z332,Z4055,Z332,Z332⟩,⟨Z1140,Z4909,Z1140,Z1140⟩,⟨Z1858,Z5994,Z1858,Z1858⟩,⟨(R u126 Z2778 126),(R (R Z7421 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z512,Z4214,Z512,Z512⟩,⟨Z1348,Z5078,Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7534,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4494,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5314,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6791 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R u24 Z1000 24),Z4785,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u102 Z1751 102),Z5536,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2587 49),(R Z7157 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z357,Z4099,Z357,Z357⟩,⟨Z1191,Z4942,Z1191,Z1191⟩,⟨(R u102 Z1969 102),Z6074,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2871,(R (R Z7451 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z546,Z4262,Z546,Z546⟩,⟨Z1382,Z5109,Z1382,Z1382⟩,⟨(R (R u106 Z2188 106) u110 110),Z6394,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u126 Z3306 126),(R Z7617 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨Z905,(R Z4539 u56 56),Z905,Z905⟩,⟨(R u93 Z1531 93),Z5353,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z6856,Z2469,Z2469⟩⟩,⟨⟨Z264,Z3886,Z264,Z264⟩,⟨Z1029,Z4814,Z1029,Z1029⟩,⟨Z1819,Z5611,Z1819,Z1819⟩,⟨(R u60 Z2648 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4136,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),Z4974,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6146,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2946,(R (R Z7470 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z568,Z4322,Z568,Z568⟩,⟨Z1412,(R Z5144 u56 56),Z1412,Z1412⟩,⟨Z2223,Z6510,Z2223,Z2223⟩,⟨Z3357,(R Z7740 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,Z4735,Z941,Z941⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5426,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2513 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4006,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1077 93),(R Z4845 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z5712,Z1835,Z1835⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7403 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z488,Z4172,Z488,Z488⟩,⟨Z1309,Z5015,Z1309,Z1309⟩,⟨(R u103 Z2064 103),Z6218,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7494,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4374,Z605,Z605⟩,⟨(R u60 Z1429 60),Z5211,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2252 60),Z6586,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3425,Z7801,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R Z7829 u64 64),(R u1 Z9 1)⟩,⟨(R Z613 u80 80),Z4402,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1440,Z5222,Z1440,Z1440⟩,⟨(R u106 Z2269 106),Z6606,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z139,Z3716,Z139,Z139⟩,⟨Z958,Z4740,Z958,Z958⟩,⟨(R u93 Z1591 93),Z5438,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z6951,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z305,Z4027,Z305,Z305⟩,⟨(R u24 Z1096 24),Z4862,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1846,Z5774,Z1846,Z1846⟩,⟨Z2764,(R (R Z7408 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z496,Z4194,Z496,Z496⟩,⟨Z1323,Z5058,Z1323,Z1323⟩,⟨(R u102 Z2070 102),Z6258,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u60 Z3055 60),Z7515,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z714,(R Z4454 u56 56),Z714,Z714⟩,⟨(R u29 Z1469 29),(R Z5254 u56 56),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6766,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z176,Z3774,Z176,Z176⟩,⟨Z988,Z4768,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5509,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z7082,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z340,Z4067,Z340,Z340⟩,⟨(R Z1147 u88 88),(R Z4917 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,(R Z6026 u64 64),Z1863,Z1863⟩,⟨(R u103 Z2816 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z522,Z4232,Z522,Z522⟩,⟨Z1355,Z5089,Z1355,Z1355⟩,⟨(R u106 Z2170 106),(R (R Z6342 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7548,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5322,Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R Z6817 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z192,Z3858,Z192,Z192⟩,⟨Z1005,Z4794,Z1005,Z1005⟩,⟨(R Z1787 u39 39),Z5572,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,(R Z4106 u56 56),Z366,Z366⟩,⟨(R Z1197 u88 88),Z4953,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6094,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2880,(R (R Z7457 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z555,Z4274,Z555,Z555⟩,⟨Z1391,Z5117,Z1391,Z1391⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨Z3320,(R Z7704 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z921,(R Z4576 u56 56),Z921,Z921⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5368,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z6873 u64 64),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R u102 Z277 102),Z3980,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1037 u88 88),(R Z4822 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1824,Z5653,Z1824,Z1824⟩,⟨Z2667,Z7313,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨Z2048,(R Z6166 u64 64),Z2048,Z2048⟩,⟨(R u106 Z2982 106),(R (R Z7477 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z579,Z4332,Z579,Z579⟩,⟨(R u60 Z1417 60),(R Z5179 u56 56),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2237,Z6534,Z2237,Z2237⟩,⟨Z3378,Z7749,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z617 u80 80),(R Z4406 u56 56),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1445,Z5230,Z1445,Z1445⟩,⟨Z2275,Z6630,Z2275,Z2275⟩⟩,⟨⟨Z159,Z3724,Z159,Z159⟩,⟨Z967,(R Z4747 u56 56),Z967,Z967⟩,⟨(R (R Z1629 u16 16) u64 64),Z5448,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4033 u56 56),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1108 24),(R Z4890 u56 56),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,Z5958,Z1850,Z1850⟩,⟨(R u126 Z2771 126),(R (R Z7413 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u106 Z500 106),Z4203,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1330,Z5062,Z1330,Z1330⟩,⟨Z2075,Z6278,Z2075,Z2075⟩,⟨(R u60 Z3066 60),Z7524,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z722 u110 110),Z4471,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5264 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2333 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z180,Z3800,Z180,Z180⟩,⟨Z992,Z4772,Z992,Z992⟩,⟨Z1712,(R Z5517 u56 56),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z7088,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4075,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1155 24),Z4927,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1867,(R (R Z6042 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u103 Z2823 103),(R (R Z7441 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z536,(R Z4237 u56 56),Z536,Z536⟩,⟨Z1359,Z5096,Z1359,Z1359⟩,⟨(R u106 Z2177 106),Z6362,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7555,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4530,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5334,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2457 u16 16),Z6841,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1009,Z4801,Z1009,Z1009⟩,⟨(R u103 Z1796 103),Z5588,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,⟨(R u24 Z1202 24),Z4960,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2011 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2890 u88 88),(R (R Z7462 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z560,Z4296,Z560,Z560⟩,⟨Z1400,Z5127,Z1400,Z1400⟩,⟨Z2214,Z6438,Z2214,Z2214⟩,⟨Z3333,Z7714,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,(R Z4679 u56 56),Z927,Z927⟩,⟨(R u29 Z1556 29),Z5403,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6918,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z284,Z3991,Z284,Z284⟩,⟨(R Z1041 u88 88),Z4832,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨Z2677,Z7323,Z2677,Z2677⟩⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,⟨(R u93 Z1286 93),Z4996,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6182,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2999,(R (R Z7484 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),Z4351,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),Z5198,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2241,Z6554,Z2241,Z2241⟩,⟨Z3388,(R Z7775 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4426,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1453,Z5237,Z1453,Z1453⟩,⟨(R u106 Z2283 106),Z6666,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z164,Z3741,Z164,Z164⟩,⟨Z972,Z4754,Z972,Z972⟩,⟨(R Z1654 u88 88),Z5459,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z4051,Z329,Z329⟩,⟨Z1131,Z4906,Z1131,Z1131⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨(R u126 Z2775 126),(R (R Z7417 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u106 Z504 106),Z4211,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1345,(R Z5069 u56 56),Z1345,Z1345⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7530 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4490,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5299 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z184,Z3816,Z184,Z184⟩,⟨Z997,Z4779,Z997,Z997⟩,⟨(R Z1736 u42 42),Z5527,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),Z7093,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z353,Z4082,Z353,Z353⟩,⟨Z1167,Z4938,Z1167,Z1167⟩,⟨(R u102 Z1962 102),Z6062,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2867,(R (R Z7445 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z543,Z4254,Z543,Z543⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨(R (R u106 Z2184 106) u110 110),Z6382,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7586,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4535,Z883,Z883⟩,⟨(R u93 Z1528 93),Z5342,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6849,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1023,Z4808,Z1023,Z1023⟩,⟨(R u103 Z1809 103),Z5602,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4132,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1207 24),Z4968,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2022 103),Z6134,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4316,Z564,Z564⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2220,Z6498,Z2220,Z2220⟩,⟨Z3351,Z7733,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R Z4696 u56 56),Z933,Z933⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5419,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2509 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3998,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u29 Z1051 29),Z4839,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,(R Z5694 u56 56),Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,Z4168,Z476,Z476⟩,⟨(R u93 Z1299 93),Z5006,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2061 103),Z6202,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u63 Z3018 63),Z7490,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z595,Z4370,Z595,Z595⟩,⟨(R u60 Z1426 60),Z5208,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2249,Z6570,Z2249,Z2249⟩,⟨Z3413,Z7797,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,Z4447,Z671,Z671⟩,⟨(R Z1463 u124 124),Z5247,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2298 45),(R Z6698 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z172,Z3760,Z172,Z172⟩,⟨Z983,Z4758,Z983,Z983⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5469 u56 56),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4056,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1142 u88 88),Z4910,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1859,Z5998,Z1859,Z1859⟩,⟨(R u102 Z2779 102),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z513,Z4215,Z513,Z513⟩,⟨Z1349,Z5082,Z1349,Z1349⟩,⟨(R u109 Z2128 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7536,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4495,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),Z5315,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z188,Z3824,Z188,Z188⟩,⟨(R u24 Z1001 24),Z4786,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 Z1753 106),Z5537,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2588 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4100,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1192,Z4946,Z1192,Z1192⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6078,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2872,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z547,Z4264,Z547,Z547⟩,⟨Z1383,Z5110,Z1383,Z1383⟩,⟨Z2189,(R Z6398 u64 64),Z2189,Z2189⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7622 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,(R Z4540 u56 56),Z906,Z906⟩,⟨(R u93 Z1532 93),Z5357,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2478,Z6857,Z2478,Z2478⟩⟩,⟨⟨Z268,Z3974,Z268,Z268⟩,⟨Z1030,Z4815,Z1030,Z1030⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨(R Z2651 u56 56),Z7307,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4138,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1215 24),(R Z4975 u56 56),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6150,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u60 Z2950 60),(R (R Z7471 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z569,Z4326,Z569,Z569⟩,⟨Z1413,Z5151,Z1413,Z1413⟩,⟨Z2224,Z6518,Z2224,Z2224⟩,⟨Z3359,Z7741,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z944,Z4736,Z944,Z944⟩,⟨(R u93 Z1580 93),(R Z5427 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4007,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1082 93),Z4849,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R Z5713 u56 56),Z1836,Z1836⟩,⟨Z2734,(R (R Z7404 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u106 Z489 106),(R Z4174 u56 56),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1310,(R Z5017 u56 56),Z1310,Z1310⟩,⟨(R u103 Z2065 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7495,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4378,Z606,Z606⟩,⟨(R u60 Z1431 60),Z5212,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2259 60),Z6590,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3427,(R Z7802 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37789 ok37789)
