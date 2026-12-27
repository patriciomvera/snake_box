import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s41458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 7674593214670058078230) (lf 57349)) (node (lf 131403519221927) (lf 963880284506996808) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159822) (lf 8855392013067104190508) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826572574823) (lf 1130517866685792292) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 40133315338247) (lf 3228003) (lf 8707908128071660404772) (lf 40133315338247)) (node (lf 101717107957927) (lf 100059182333968) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 8855256909476329340980) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986896947) (lf 138004547862616) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691175943) (lf 5100822544) (lf 1044949474571255888) (lf 3691175943)) (node (lf 516143) (lf 1135017065582231568) (lf 516143) (lf 516143)) (node (lf 1585320401457348688) (lf 954873077803057216) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 7986683961) (lf 1044909887320686600) (lf 7986683961) (lf 7986683961))) (node (node (lf 31338833174565) (lf 95663954444323) (lf 1153055658179723332) (lf 31338833174565)) (node (lf 44535120437257) (lf 109956263641128) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 9372081013107238862932) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 828759097989333006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3547567) (lf 7231871364596804927524) (lf 1597575)) (node (lf 11879694508) (lf 10939531340) (lf 11879694508) (lf 11879694508)) (node (lf 12396716465226405969936) (lf 9297969756748374245422) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114734831) (lf 138001998282822) (lf 17114734831) (lf 17114734831))) (node (node (lf 9597722763) (lf 3285391) (lf 140749300875302) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 963864884028997648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1080962874132234292) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300533) (lf 1130538762775740532) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1810573) (lf 138546787147792) (lf 140753864360052) (lf 1810573)) (node (lf 614467) (lf 1144031961552699408) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 117654187327552) (lf 1892547) (lf 1892547)) (node (lf 2056435) (lf 738667310608580620) (lf 2056435) (lf 2056435))) (node (node (lf 3154485291) (lf 98962489499700) (lf 140751447720016) (lf 3154485291)) (node (lf 128106595147913) (lf 1135023662652096552) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582820) (lf 1130511267736879112) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375377) (lf 9076689875064563744782) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 7231952429390097743908) (lf 4630814725)) (node (lf 1482805) (lf 116561319559252) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 1144009971319963694) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657386792662171752) (lf 1130534360702631992) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973579) (lf 3375485) (lf 936839987864404006) (lf 1140973579)) (node (lf 12416639157) (lf 819754091852234768) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 9372080995515052818484) (lf 1827027) (lf 1827027)) (node (lf 8523800691) (lf 6789149491433807593480) (lf 8523800691) (lf 8523800691))) (node (node (lf 29140078370853) (lf 10939531304) (lf 9076734934150581715000) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 810743593928343592) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 7896161336625625464904) (lf 7852564549) (lf 7852564549)) (node (lf 1139548161054703836) (lf 1153051256375050252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11068316684945203691532) (lf 1144021519950659638) (lf 1153051262549065832) (lf 11068316684945203691532)) (node (lf 1663115) (lf 8855220876281263800364) (lf 1663115) (lf 1663115)) (node (lf 62129722712141) (lf 1130517865075179532) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473695) (lf 1062939679260966932) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617434119) (lf 3178841) (lf 8560181053094384680996) (lf 2617434119)) (node (lf 134152566751396) (lf 131948912312355) (lf 134152566751396) (lf 134152566751396)) (node (lf 134155184283858) (lf 9371900848231422787630) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507057856689) (lf 138001997561926) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1225023080250834952) (lf 131952334995523) (lf 1071957878195994680) (lf 1225023080250834952)) (node (lf 2056363) (lf 1080963973643681808) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 1080963973643862070) (lf 2072797) (lf 2072797)) (node (lf 135805995245751) (lf 8707691939896383438856) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1026919682161262724) (lf 1080971124496269356) (lf 891820484265033796) (lf 1026919682161262724)) (node (lf 14430036103) (lf 100059853537320) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1135024762163740748) (lf 7047274535) (lf 7047274535)) (node (lf 9408965512754617893054) (lf 7231862345302922264590) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1062946280693907596) (lf 13087014976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966988999) (lf 94563100786732) (lf 14966988999) (lf 14966988999)) (node (lf 139104396091627) (lf 137999849668628) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522857) (lf 1108015258624950292) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 1098975076168925206) (lf 155655)) (node (lf 96218744414351) (lf 1080973874818842696) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 9298122878036193493036) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573222) (lf 1130511269750145062) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 1153049058962374692) (lf 9740205138888510980100)) (node (lf 101717107859607) (lf 116553870016528) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 98961147297844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 17181925464) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 117653515821072) (lf 127555160834136) (lf 12282159251)) (node (lf 17114325175) (lf 6443073552) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 1144024264971190336) (lf 827459) (lf 827459)) (node (lf 7047159865) (lf 9003056017858387312648) (lf 7047159865) (lf 7047159865))) (node (node (lf 57728185999399) (lf 1080959579020197934) (lf 1044943972181147718) (lf 57728185999399)) (node (lf 57730333810761) (lf 1080973869248479272) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274537) (lf 9298239994716249522262) (lf 7047274537) (lf 7047274537)) (node (lf 3514795) (lf 1044931880103510030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8560036937906308562980) (lf 1335443)) (node (lf 1466419) (lf 131948912148547) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 819750794793762862) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 138004279984232) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 3408241) (lf 8707691956389057855526) (lf 13624270987)) (node (lf 1515577) (lf 1144008871808172048) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 8855392017465150701620) (lf 778333) (lf 778333)) (node (lf 134706483601589) (lf 5534662808028219293704) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 157236471513102) (lf 139651063988240) (lf 8560172056890246201400) (lf 157236471513102)) (node (lf 1663171) (lf 1135039055815114768) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 131948912312384) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347548) (lf 8707610877302113878028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 90068884478223274941366282) (lf 1144021519816441908) (lf 1153049061915164752) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 131948912312360) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033566408) (lf 1130531058946473992) (lf 131957033566408) (lf 131957033566408)) (node (lf 3490065) (lf 1107963581578280974) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3539277) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 64325255864357) (lf 1135023667417153620) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 900815589428756526) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 891820486613844036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239495) (lf 3473789) (lf 1153035864956862502) (lf 3154239495)) (node (lf 499755) (lf 954862082686615568) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 963870381587300406) (lf 2056403) (lf 2056403)) (node (lf 8523800663) (lf 1153012773199069192) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 138549404860456) (lf 1107986671322464312) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 95662612267048) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 9371900862525073948744) (lf 16443580645) (lf 16443580645)) (node (lf 115457101795695841518534718) (lf 6051207674188580175886) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11068532865973856010252) (lf 10939367488) (lf 1153055660864077932) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 810742496027377708) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 1130537656284774412) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195173) (lf 96768163627028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 936838888352776228) (lf 10134560903)) (node (lf 31339772698647) (lf 138546787385379) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 9371909855430677545006) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419314385) (lf 1130537660177088582) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161207443) (lf 107214061027344) (lf 891820490170613828) (lf 14161207443)) (node (lf 8389140541) (lf 5100797968) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 9298113876334496874550) (lf 794719) (lf 794719)) (node (lf 135805189939383) (lf 7674728314962298044424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811084653856798556166) (lf 810743593928343587) (lf 936856480538820676) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 100062001020968) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 139646433230924) (lf 7986798663) (lf 7986798663)) (node (lf 17249059068) (lf 8560027918612425900046) (lf 17249059068) (lf 17249059068))) (node (node (lf 25841409253391) (lf 131954482479168) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966988943) (lf 1080958476085624876) (lf 14966988943) (lf 14966988943)) (node (lf 132507057823917) (lf 138002668584980) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391789) (lf 792723704437309462) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1153030366324899862) (lf 1106053)) (node (lf 131403384938639) (lf 116553870311459) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1144008871808598060) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584177088541540398) (lf 1130531060959739942) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9740205152083120300036) (lf 3359083) (lf 828759099599945766) (lf 9740205152083120300036)) (node (lf 135801968418983) (lf 139646432772112) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 1080962874132135988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 6442737680) (lf 135251742343256) (lf 14429905047)) (node (lf 1441187619047702584) (lf 963886874261880848) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 131948912148544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1693418338057388088) (lf 6051171644292049518604) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 57727112224777) (lf 1144021519413788718) (lf 1153049061244076102) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 117653516156968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584161865) (lf 1144046255204073568) (lf 7584161865) (lf 7584161865)) (node (lf 3211529) (lf 7674674275065304383502) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3211591) (lf 882802294994272292) (lf 872488965)) (node (lf 92487031301390908245950482) (lf 138551552344140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 9371765740242601426990) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 138005219508342) (lf 16040911023) (lf 16040911023))) (node (node (lf 42332338626571) (lf 3424627) (lf 7305793449980110340134) (lf 42332338626571)) (node (lf 35737953558569) (lf 900815587817930768) (lf 35737953558569) (lf 35737953558569)) (node (lf 778315) (lf 8855401024664405458996) (lf 778315) (lf 778315)) (node (lf 134705544077493) (lf 792723703497785352) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 10939269160) (lf 891813887195267128) (lf 319523)) (node (lf 55531042086981) (lf 819749693805658152) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1144046255204073536) (lf 1876069) (lf 1876069)) (node (lf 114852565098911132447113276) (lf 140749300662284) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745452171) (lf 100060658950198) (lf 1153056758496673872) (lf 11745452171)) (node (lf 1044945627757707400) (lf 6641611587432091074604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261412394) (lf 1130538755527983112) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227925) (lf 747687700647411732) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3293521) (lf 9076626836764408348708) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 117658683703382) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 963865983540887598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 138001863344196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 95667109314694) (lf 3383707) (lf 9076861025044543668262) (lf 95667109314694)) (node (lf 1007679) (lf 1135006070465789968) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 1144014369366474806) (lf 6510321749) (lf 6510321749)) (node (lf 7986667575) (lf 936845488643768328) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 1153049060304551992) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 1135002771930857512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 1144024264971386952) (lf 15906676933) (lf 15906676933)) (node (lf 141304358887647) (lf 7305586271203111387150) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 130303739125925) (lf 116561319460928) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 819749694476828716) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1130504671069667342) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211559) (lf 127555160834068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 9002947946860493013028) (lf 11208351879)) (node (lf 65424633258007) (lf 139648916504672) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151174) (lf 9298239972726016966702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464107210014928) (lf 138002668650576) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1243022085866012676) (lf 100066497314832) (lf 140750643134532) (lf 1243022085866012676)) (node (lf 1564735) (lf 131948912050192) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 9298122883533751631926) (lf 1827031) (lf 1827031)) (node (lf 1112522164304265398) (lf 7674737322161552801800) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005875364007) (lf 95668450885678) (lf 1153035866970128452) (lf 127005875364007)) (node (lf 48933703852103) (lf 109955995140136) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 963886874932985940) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 792724803412082702) (lf 3162371) (lf 3162371))) (node (node (lf 11142112669538808283150) (lf 139648916504640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681615) (lf 954857684640301100) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167084) (lf 138004682096660) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359023) (lf 7674584207470803320854) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1153055655092715542) (lf 1597573)) (node (lf 8781505959783715651726) (lf 117653516156963) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843385361) (lf 810743595539005486) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090799) (lf 140754334040102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1138699) (lf 3309933) (lf 96768164036646) (lf 1138699)) (node (lf 135802505322647) (lf 94562295316496) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348809) (lf 900818887963639860) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415221) (lf 1130538762238869612) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1515671) (lf 131952334995472) (lf 140753059053672) (lf 1515671)) (node (lf 175926223011896) (lf 1144030862041055248) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 116554675683392) (lf 1876163) (lf 1876163)) (node (lf 1007731) (lf 792723703766220812) (lf 1007731) (lf 1007731))) (node (node (lf 10920940888539839889416) (lf 98966985867316) (lf 1062963868517204048) (lf 10920940888539839889416)) (node (lf 128106595147973) (lf 139646433067048) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 137997836255240) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391755) (lf 7674737325460087685134) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1044931881579905060) (lf 1409392645)) (node (lf 12282388627) (lf 963886879429279828) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 963865983540789294) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 1130517868027969592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988683) (lf 3449251) (lf 8707755006783841157158) (lf 11610988683)) (node (lf 4362543157) (lf 95663954444304) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 1135006070466150452) (lf 1827037) (lf 1827037)) (node (lf 1103514964915290292) (lf 8560027915313891016712) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 116559171977256) (lf 936849883469054008) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 963864884028997672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 109957605851208) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131228) (lf 140746884317196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 24741897609229) (lf 107214598307894) (lf 1108019656671527000) (lf 24741897609229)) (node (lf 7181279307) (lf 783720898263105580) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1130494775330652172) (lf 16040943787) (lf 16040943787)) (node (lf 3277079) (lf 891802890870751252) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 882795692824231972) (lf 4764803079)) (node (lf 134702591025317) (lf 1135024764781297750) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1144009971320061998) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363505) (lf 1130537660042870852) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 44531361882121) (lf 3506559) (lf 936849889374634040) (lf 44531361882121)) (node (lf 1564843) (lf 100060658843664) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 9371846809433940754486) (lf 8389369941) (lf 8389369941)) (node (lf 69826975162455) (lf 140749300629512) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229436549) (lf 107213927055404) (lf 9076897063737167347768) (lf 125906229436549)) (node (lf 13490512007) (lf 98961147199528) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1135023662652096588) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099734106334) (lf 9076473702282449567758) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 130304007577741) (lf 117660831105088) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 7896026213243641315372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 1130533258372415502) (lf 68726792233005) (lf 68726792233005)) (node (lf 3326247) (lf 1098979471933243412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 1071946878650351652) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 1144052854756982908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 819754093328646196) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818464106941382832) (lf 1130537660848177232) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1243039680132456452) (lf 4496818192) (lf 1098987172541661254) (lf 1243039680132456452)) (node (lf 8523358271) (lf 954873077803057168) (lf 8523358271) (lf 8523358271)) (node (lf 53332555800657) (lf 1144014369366736950) (lf 53332555800657) (lf 53332555800657)) (node (lf 7986913369) (lf 936823495189987336) (lf 7986913369) (lf 7986913369))) (node (node (lf 1035927981531652258) (lf 95668450983982) (lf 140750642413636) (lf 1035927981531652258)) (node (lf 48933166964745) (lf 6442975272) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1080980466318442580) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 747675609374965774) (lf 3260675) (lf 3260675))) (node (node (lf 97318524510375) (lf 109956263641155) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845455) (lf 1135001672419475500) (lf 16040845455) (lf 16040845455)) (node (lf 1135039063399366828) (lf 1130512368188047382) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3277107) (lf 9076536757075279380502) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 891809493309505558) (lf 90117)) (node (lf 105015240155279) (lf 109957605818403) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065127054) (lf 9298113870836938735660) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856897071) (lf 140754334023716) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 22541129293829) (lf 3260771) (lf 8781695104366632828964) (lf 22541129293829)) (node (lf 135802102669491) (lf 4295294992) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068439) (lf 9297978767246163886132) (lf 135804653068439) (lf 135804653068439)) (node (lf 111830139851395719213236274) (lf 138004682096728) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838659591) (lf 13086851088) (lf 1098992670099800144) (lf 5838659591)) (node (lf 8523341871) (lf 1144024264971190288) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 109957605818432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 7852597337) (lf 1098953083654438920) (lf 7852597337) (lf 7852597337))) (node (node (lf 22542605918217) (lf 95668451147822) (lf 936857580050448454) (lf 22542605918217)) (node (lf 57730333745221) (lf 954873077803057192) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 1080981565830070358) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3416479) (lf 882802293517877262) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3178821) (lf 7305658340891777351716) (lf 1204363)) (node (lf 131953275027628) (lf 6443073603) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716473473078722576) (lf 9371756733043346669614) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735727) (lf 138002669371472) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11476770955) (lf 3309935) (lf 7305739406784581795878) (lf 11476770955)) (node (lf 9076626847213796245654) (lf 94564442800144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1135006070465986612) (lf 5973385289) (lf 5973385289)) (node (lf 68727329169461) (lf 140753863925876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1802380) (lf 139646432731152) (lf 140753998577782) (lf 1802380)) (node (lf 680003) (lf 131948912312336) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1080981565829988416) (lf 1892515) (lf 1892515)) (node (lf 2056427) (lf 8560027917512914272268) (lf 2056427) (lf 2056427))) (node (node (lf 3020251147) (lf 107214464090164) (lf 8707908152260916215888) (lf 3020251147)) (node (lf 128107132035269) (lf 1144030862041055272) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 1130512367248523272) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408145) (lf 936826793724870670) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 7305739405685070168100) (lf 9463472261)) (node (lf 64324987412517) (lf 1080980466318344259) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369429) (lf 900815588086579246) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657386792662171728) (lf 1130537659237564472) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1140973575) (lf 3391869) (lf 8560226090190170095654) (lf 1140973575)) (node (lf 12416630964) (lf 98960341893136) (lf 12416630964) (lf 12416630964)) (node (lf 1827019) (lf 900819985864589366) (lf 1827019) (lf 1827019)) (node (lf 7986896983) (lf 7674593206973476683784) (lf 7986896983) (lf 7986896983))) (node (node (lf 24741763391493) (lf 6442999848) (lf 1153035866164822072) (lf 24741763391493)) (node (lf 954873085387358340) (lf 819750793317302312) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 954873078608461896) (lf 7852564517) (lf 7852564517)) (node (lf 2089087) (lf 1153055654421626892) (lf 2089087) (lf 2089087))) (node (node (lf 11068532865973856059428) (lf 109955995140131) (lf 1153055660595642472) (lf 11068532865973856059428)) (node (lf 44535388921925) (lf 9297942734051098345516) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478797) (lf 137998105247756) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490079) (lf 1098968476816801812) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3211609) (lf 9002902910864219226148) (lf 4764917767)) (node (lf 134152768102564) (lf 131952334995552) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098999269653364932) (lf 963865984212058158) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347153) (lf 1130531063107223622) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1543675923) (lf 10939072528) (lf 1098979475960266808) (lf 1543675923)) (node (lf 137451705614506) (lf 1135007169977434128) (lf 137451705614506) (lf 137451705614506)) (node (lf 1826911) (lf 1135007169977614390) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 9002839845076273135624) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 1135001675037114412) (lf 8560181070686570725444) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 900819985864507432) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 1144031961552699468) (lf 7986864231) (lf 7986864231)) (node (lf 141304359002353) (lf 7305649321597894688782) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1062944631225090188) (lf 131948912050211) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730823) (lf 954857684640202796) (lf 16040730823) (lf 16040730823)) (node (lf 132507057873069) (lf 16845766676) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244331) (lf 140753326931988) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548871) (lf 3277113) (lf 140749300744214) (lf 548871)) (node (lf 131403384971431) (lf 1135017068199903304) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 9371909854331165917228) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834670) (lf 1130512369261789222) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 9076861023945032040484) (lf 79791760605864921497911300)) (node (lf 135802102669479) (lf 117653515862032) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 954862082686713908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 1130533264412213352) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 117658683621392) (lf 129754184122456) (lf 14429642899)) (node (lf 17114325167) (lf 131948912148496) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 116553870311488) (lf 876647) (lf 876647)) (node (lf 1693418338862825560) (lf 1153049057083326472) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 57727112241161) (lf 1135002774548742190) (lf 1107994367903858758) (lf 57727112241161)) (node (lf 48933703852041) (lf 1135017065582231592) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161893) (lf 9372026971011221946454) (lf 7584161893) (lf 7584161893)) (node (lf 3547567) (lf 1107982274886811662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3293509) (lf 9076545771971115532324) (lf 1597587)) (node (lf 3691421747) (lf 131954482479180) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 7822239238048180518958) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 138004548419692) (lf 16040943791) (lf 16040943791))) (node (node (lf 909820592747806859) (lf 3457393) (lf 8781478932684030279718) (lf 909820592747806859)) (node (lf 35737953558581) (lf 810743593928343568) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 9298113875234985246772) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 792711608869699592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081174635397134) (lf 94568939094056) (lf 9002893914660080746552) (lf 1288081174635397134)) (node (lf 1728707) (lf 1144046255204073488) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 138546787385408) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 828759097855115276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745468587) (lf 100066497396790) (lf 9076861048134287851600) (lf 11745468587)) (node (lf 1044949476249747652) (lf 138546787385384) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1130533257969762312) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 9076842997451894620174) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 8707691955289546227748) (lf 13221601413)) (node (lf 64325255864341) (lf 1144030864524427348) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 8855337970971087274030) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363565) (lf 1130512371275055172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 1044926379995103270) (lf 9961448974183116652550)) (node (lf 1007677) (lf 963869282075574288) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 100062001102902) (lf 2056395) (lf 2056395)) (node (lf 8523800631) (lf 828759097586679816) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528357404677) (lf 138551552344104) (lf 140749837107256) (lf 55528357404677)) (node (lf 1630279) (lf 963865983540641832) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8855401035659521736776) (lf 15638241477) (lf 15638241477)) (node (lf 141304358953199) (lf 6124994650483552600078) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 97318390292645) (lf 5100822592) (lf 1153056760375722092) (lf 97318390292645)) (node (lf 59928820162629) (lf 7896017206044386557996) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662989) (lf 1130538755796418572) (lf 62129722662989) (lf 62129722662989)) (node (lf 3260709) (lf 891803990382395412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 8560226089090658467876) (lf 11208302727)) (node (lf 65424767508519) (lf 138549404860512) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 1080959575597514798) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419314353) (lf 1130538759688732742) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 115460667523219) (lf 98959536447504) (lf 936856486444400708) (lf 115460667523219)) (node (lf 4094074925) (lf 116553870213136) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 9371900852629469298742) (lf 8523604055) (lf 8523604055)) (node (lf 1144050111280365782) (lf 882780299661443080) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811120682653817520134) (lf 810743601377476654) (lf 8560226106682844512324) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 1080963973643681832) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 1135039055815114828) (lf 7986798631) (lf 7986798631)) (node (lf 141304291885296) (lf 9002749776382260445198) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 61026049810471) (lf 138549404860480) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040730767) (lf 1135001672419377196) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 16845045780) (lf 139104396091565) (lf 139104396091565)) (node (lf 3457325) (lf 6789140491931134230550) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1107967979624792086) (lf 1138821)) (node (lf 7010555477762724118670) (lf 116559171977292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 6715425586424339398702) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584176538450182190) (lf 1130533259983028262) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 13490004103) (lf 3178861) (lf 882802295128490022) (lf 13490004103)) (node (lf 135801968418967) (lf 783720896249823248) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 1135006070465888308) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 140754334580840) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 10939531280) (lf 17181311064) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 116554675683344) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 138546787221568) (lf 1892581) (lf 1892581)) (node (lf 1693417238545760312) (lf 738667307118788620) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 57728185999369) (lf 819754099167117364) (lf 9076861042636729712710) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 6443073576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584161833) (lf 1144052852273938528) (lf 7584161833) (lf 7584161833)) (node (lf 3260681) (lf 828740402667782158) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 891809494249029668) (lf 1409359877)) (node (lf 12282405043) (lf 139648916504652) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 900815587818078254) (lf 16309199059) (lf 16309199059)) (node (lf 17114718383) (lf 17181925552) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217707533) (lf 3506547) (lf 7674737338654227218470) (lf 42334217707533)) (node (lf 4362543159) (lf 95662612267024) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 9298122882434240004148) (lf 1007711) (lf 1007711)) (node (lf 1135041812513980628) (lf 6789140484234552836104) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 352291) (lf 109964249595944) (lf 8560181064089500958776) (lf 352291)) (node (lf 46734412128261) (lf 94562295316520) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 1144052852273938496) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719085) (lf 1153022669072302092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15772016811) (lf 963870381587324982) (lf 1099005860212703320) (lf 15772016811)) (node (lf 1044949476249747592) (lf 6715398563727063498796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 140754333794312) (lf 16040960235) (lf 16040960235)) (node (lf 3277077) (lf 96768029392916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 1153022670682914852) (lf 1006706695)) (node (lf 101716973740197) (lf 117654187327555) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 95663954690094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 1130531062973005892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9346855575561) (lf 3408255) (lf 1153056755678101542) (lf 9346855575561)) (node (lf 417835) (lf 1144013269854748688) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 900819986133090358) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260759) (lf 96766150770696) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 9076861034940148318264) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1144009971319816232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 963886874261880908) (lf 15906676901) (lf 15906676901)) (node (lf 141304358887615) (lf 7674521152677973508110) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 130303739125901) (lf 117653516058659) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 7379517379178834346028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 1130511268139532302) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227943) (lf 134152230699028) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 9076734923155465437220) (lf 13355835527)) (node (lf 65424633159703) (lf 139646433230915) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 9372026949020989390894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445818464107210014896) (lf 1130531063778312272) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243039678052057092) (lf 100060054863888) (lf 936857585956028486) (lf 1243039678052057092)) (node (lf 4362592311) (lf 138546787123216) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 9371909859828724056118) (lf 17114587351) (lf 17114587351)) (node (lf 1144050110474928310) (lf 891787498916200456) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 127005338427527) (lf 95662008434734) (lf 1044942872669519940) (lf 127005338427527)) (node (lf 57729796874311) (lf 5100797992) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 8855401042256591503444) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 6789149494732342476814) (lf 3187075) (lf 3187075))) (node (node (lf 11142328850567594852390) (lf 139646432993344) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040845511) (lf 963864884029259820) (lf 16040845511) (lf 16040845511)) (node (lf 1080994218402152620) (lf 138005084798996) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408175) (lf 738672808166719510) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1153056754604359702) (lf 1138823)) (node (lf 8781505959783715618958) (lf 117658683621452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192721) (lf 7822230230848925761582) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 101166881923128) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1006739467) (lf 3162479) (lf 1044931881714122790) (lf 1006739467)) (node (lf 135801968320663) (lf 900814488306286608) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 954862082686812212) (lf 6510288983) (lf 6510288983)) (node (lf 8389566549) (lf 140754334613612) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416376969) (lf 131948912074768) (lf 1108015262517346412) (lf 12416376969)) (node (lf 1597507) (lf 117654187327504) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1080980466318344256) (lf 1876131) (lf 1876131)) (node (lf 1007723) (lf 6789140486433576091660) (lf 1007723) (lf 1007723))) (node (node (lf 10920940896786378440712) (lf 98961147322420) (lf 1071971067906162768) (lf 10920940896786378440712)) (node (lf 110514274869385) (lf 963886874261880872) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 1130494775062216712) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195149) (lf 891790797451083790) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 1098975077108449316) (lf 4630618117)) (node (lf 16308953267) (lf 963886874261880899) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 95663954591790) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 138001058037816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11610988677) (lf 3539321) (lf 9002902911963730853926) (lf 11610988677)) (node (lf 3825639465) (lf 1080959575597105168) (lf 3825639465) (lf 3825639465)) (node (lf 1810643) (lf 1144013269855109172) (lf 1810643) (lf 1810643)) (node (lf 9298262528114529304756) (lf 8707601867903835865096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1400995) (lf 116561319460904) (lf 8560226100085774745656) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 94564442800168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1080973869248512072) (lf 7852630117) (lf 7852630117)) (node (lf 1153060609606975724) (lf 8707908114877520871436) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 59926403964965) (lf 1135007172595253302) (lf 140753863868504) (lf 59926403964965)) (node (lf 5167996939) (lf 7822203208151649861676) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 138000521592844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359007) (lf 936838887815544852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 8560172045895129923620) (lf 1543626759)) (node (lf 101167217918116) (lf 1135024762163740739) (lf 101167217918116) (lf 101167217918116)) (node (lf 134705007206597) (lf 954858784957300782) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507191877809) (lf 1130538759554515012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1224988445433233416) (lf 3539327) (lf 101166881636408) (lf 1224988445433233416)) (node (lf 2056383) (lf 954863182198259728) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 954863182198439990) (lf 8389369933) (lf 8389369933)) (node (lf 69826975031351) (lf 7231952413996934955016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 810742502000967812) (lf 94568939520044) (lf 1153055657374416952) (lf 810742502000967812)) (node (lf 127008023060679) (lf 954862082686615592) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1144030862041055308) (lf 1892455) (lf 1892455)) (node (lf 9445881521099734106302) (lf 6125057700878335901710) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 130303739076749) (lf 6442975267) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 819749696624312364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630988) (lf 1130537656418992142) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424553) (lf 140749836845076) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1098968476817227812) (lf 7305658333200028598407)) (node (lf 93696104703966975552176150) (lf 1144052852273938499) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211661586583) (lf 7822239241346715402292) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818463007429755056) (lf 1130538760359821392) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1237015) (lf 13086752784) (lf 1107994371796418630) (lf 1237015)) (node (lf 4228309039) (lf 963880277192015888) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 9372026953419035902006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7986913337) (lf 8560226073697495678984) (lf 7986913337) (lf 7986913337))) (node (node (lf 1035923583015338118) (lf 107214061273134) (lf 1153049061109858372) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 131948912050216) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1135023662652194900) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 8560036925811680657422) (lf 3285391) (lf 3285391))) (node (node (lf 97318524510351) (lf 109964249628744) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159878) (lf 1144008871808434220) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1957999) (lf 137998776336406) (lf 1957999) (lf 1957999)) (node (lf 3309875) (lf 1153011674626949142) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 936845489583292438) (lf 155653)) (node (lf 131404458762415) (lf 109957605818435) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978770662473870) (lf 963864884700430380) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826572574767) (lf 138000521805862) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 40134926016521) (lf 3309923) (lf 9003056033251550101540) (lf 40134926016521)) (node (lf 105015777091751) (lf 109955994943504) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 9371765743541136310324) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 138005084799064) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 116559171977232) (lf 1107999869354557520) (lf 5838921751)) (node (lf 1040447) (lf 116553870311440) (lf 1040447) (lf 1040447)) (node (lf 1585320401323098192) (lf 1080973869248479296) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 7852597305) (lf 140746615881736) (lf 7852597305) (lf 7852597305))) (node (node (lf 57727112241189) (lf 95663954616366) (lf 8560226107782356140102) (lf 57727112241189)) (node (lf 48933166948361) (lf 963880277192015912) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 1135024762163822678) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 891809492772634638) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7674593222366639472676) (lf 1335435)) (node (lf 16107577518) (lf 13087014988) (lf 16107577518) (lf 16107577518)) (node (lf 16174948553) (lf 819750793988456494) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 11812167768) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3342703) (lf 7674674288259443916838) (lf 13624254603)) (node (lf 9076653869361651826838) (lf 1080958476085461008) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 1144013269854945332) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 140754334679156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 157234323701774) (lf 139648916504592) (lf 7305793459875714990136) (lf 157234323701774)) (node (lf 1614019) (lf 138546787385360) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1135024762163740736) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 8707601870102859120652) (lf 2072701) (lf 2072701))) (node (node (lf 3154468875) (lf 1135006070465912884) (lf 9003056057440805912656) (lf 3154468875)) (node (lf 114912455598217) (lf 117654187327528) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 1130517864806744072) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440913) (lf 9076734911060837531662) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 7674674287159932289060) (lf 11074084997)) (node (lf 64324987412501) (lf 1080980471888609364) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 7822320302841473335342) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662138960) (lf 1130538758749208632) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3154255887) (lf 3416479) (lf 9002947947960004640806) (lf 3154255887)) (node (lf 516157) (lf 900818886352863248) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 100060658925622) (lf 2056415) (lf 2056415)) (node (lf 7986896951) (lf 747672310840082440) (lf 7986896951) (lf 7986896951))) (node (node (lf 55528894308389) (lf 131952334995496) (lf 1044936275599753272) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 95661806960680) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 8855392028460266979400) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902398014) (lf 738668406630416398) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11068532857727317475340) (lf 109964249595968) (lf 9076870070726705397868) (lf 11068532857727317475340)) (node (lf 59928820162635) (lf 9371729710346070769708) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478765) (lf 1130531059214909452) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522847) (lf 1107975676205760532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 9076689887159191650340) (lf 4765048839)) (node (lf 1499191) (lf 131948912312387) (lf 1499191) (lf 1499191)) (node (lf 134155184283844) (lf 8855401021365870575662) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419347121) (lf 1130533262130511942) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3422740499) (lf 94568939094032) (lf 1107986675215024184) (lf 3422740499)) (node (lf 4362575925) (lf 1144014369366392848) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1144014369366573110) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 1153022668803866632) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 1144008874291871788) (lf 9002902928456405270596) (lf 1368103)) (node (lf 8486466154191170060422) (lf 100060658843688) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 131948912312396) (lf 7449927751) (lf 7449927751)) (node (lf 141304291885296) (lf 7674584203072756809742) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1062946280693858444) (lf 131952334995520) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027382927) (lf 963864884029161516) (lf 14027382927) (lf 14027382927)) (node (lf 139104127639725) (lf 138001057775636) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326251) (lf 140753863868436) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 9002839852772854530070) (lf 548883)) (node (lf 105015105872015) (lf 1135017065582231619) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388905489) (lf 1080958476085887020) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503521126143666995246) (lf 1130517866820010022) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 1153051257985663012) (lf 9740205152082650513412)) (node (lf 135802102669463) (lf 6442778640) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 963869282075672628) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 117653516083216) (lf 130853695766616) (lf 12282159239)) (node (lf 139650796011694) (lf 138546787221520) (lf 139650796011694) (lf 139650796011694)) (node (lf 843843) (lf 117653516156992) (lf 843843) (lf 843843)) (node (lf 1693418338862825528) (lf 9076861008551869251592) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31338833158153) (lf 1135002771931029550) (lf 140750776631366) (lf 31338833158153)) (node (lf 57729796874249) (lf 1144024264971190312) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258153) (lf 9372081014206750490710) (lf 7047258153) (lf 7047258153)) (node (lf 3383707) (lf 140749300678670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1153012775078117412) (lf 7158066364012550996100)) (node (lf 3691405331) (lf 138549404860492) (lf 3691405331) (lf 3691405331)) (node (lf 7718215763) (lf 819750796135940142) (lf 7718215763) (lf 7718215763)) (node (lf 17114718439) (lf 138004682637422) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 3482023) (lf 9002839861568947552294) (lf 1155085)) (node (lf 31339772813353) (lf 819750793317302288) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 9371900851529957670964) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 96766150213640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1335331) (lf 95668450738216) (lf 1153029269094957112) (lf 1335331)) (node (lf 1613893) (lf 1144052852273938448) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 139646433230912) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 96766419206156) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11611234443) (lf 100060054945846) (lf 1153051260938453072) (lf 11611234443)) (node (lf 936859236700815496) (lf 139646433230888) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742763) (lf 1130534357481406472) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 9076861011850404134926) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 8781478931584518651940) (lf 13221798021)) (node (lf 64324987297813) (lf 1144030862041055299) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9298059828740921819182) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 936856482887630916) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745222795) (lf 3539325) (lf 140748629147686) (lf 11745222795)) (node (lf 516147) (lf 98962489376784) (lf 516147) (lf 516147)) (node (lf 1126021967398977738) (lf 1080963973643763766) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 7986798679) (lf 882802293115224072) (lf 7986798679) (lf 7986798679))) (node (node (lf 88253503491431971867082756) (lf 139648916504616) (lf 8707908139066776682552) (lf 88253503491431971867082756)) (node (lf 12027736550504451858498) (lf 95663954444328) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 1080973869248675912) (lf 15638241445) (lf 15638241445)) (node (lf 141304358953183) (lf 792716007318929422) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 97318390292621) (lf 13086851136) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 810742497369554988) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722662957) (lf 1130494775464869902) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326245) (lf 101166881374228) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 8707800041680603316260) (lf 13355786375)) (node (lf 65424767508503) (lf 138546787385411) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 1135002771931267118) (lf 65426915254295) (lf 65426915254295)) (node (lf 132506789224625) (lf 140754334302278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801122323) (lf 98966985670672) (lf 107763951403076) (lf 46732801122323)) (node (lf 8389107765) (lf 117653516058640) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 963870382258569270) (lf 778327) (lf 778327)) (node (lf 1144050111280365750) (lf 8560172030501967134728) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88859811120685952352403462) (lf 819750800632234030) (lf 8707800059272789360708) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1135007169977434152) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1144046255204073548) (lf 6912794663) (lf 6912794663)) (node (lf 17249059056) (lf 9076536752677232869390) (lf 17249059056) (lf 17249059056))) (node (node (lf 61026049810447) (lf 138546787147840) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040681671) (lf 1144008871808335916) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590573) (lf 138004279394324) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506477) (lf 7231862349700968775702) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 140747555405846) (lf 1204357)) (node (lf 8781505959783715651750) (lf 116553870311491) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 810743594733699118) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 1130534359494672422) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13490004101) (lf 3195245) (lf 891809494383247398) (lf 13490004101)) (node (lf 105015642742935) (lf 810742494416699408) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 1144013269854847028) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566579) (lf 1130534364192292972) (lf 8389566579) (lf 8389566579))) (node (node (lf 963870385950048390) (lf 6442999824) (lf 1099005864239333480) (lf 963870385950048390)) (node (lf 175926223028284) (lf 1080980466318344208) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 139646433067072) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 6051207673089068548108) (lf 1024123) (lf 1024123))) (node (node (lf 10920724715757726105608) (lf 98966985769012) (lf 1153056757825585222) (lf 10920724715757726105608)) (node (lf 99135754527527676485861384) (lf 131948912148520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1130480481410842632) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293449) (lf 8560117990604973473806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 936845490522816548) (lf 2483101701)) (node (lf 12148170899) (lf 139646433067075) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 95662612414510) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 1130511270958104632) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 891803991590617126) (lf 9887652990688889487364)) (node (lf 3825655849) (lf 954858784151683088) (lf 3825655849) (lf 3825655849)) (node (lf 680011) (lf 9371909858729212428340) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 7674584199774221926408) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 5100601379) (lf 9076689898154307928120) (lf 417827)) (node (lf 97926681115943860034904130) (lf 900814488306286632) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 954873077803089992) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719069) (lf 936825694213242892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8633859947400709554314) (lf 100066497658934) (lf 1108015258624950360) (lf 8633859947400709554314)) (node (lf 1044949476249731208) (lf 783720897457799212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1130481581190922252) (lf 15906726091) (lf 15906726091)) (node (lf 3162391) (lf 828752495148040212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 7305793448880598712356) (lf 1543577607)) (node (lf 134702591025331) (lf 117660831187030) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974708232082422267924) (lf 1080959575597350958) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074417) (lf 1130533261996294212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44531361898509) (lf 3441023) (lf 882806693846089784) (lf 44531361898509)) (node (lf 11585104751533025017898) (lf 100059853537296) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8389402717) (lf 7896107283534492270646) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260727) (lf 1044931879700856840) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413499013) (lf 819749701120606252) (lf 1153051259327840312) (lf 99517413499013)) (node (lf 14430052551) (lf 98960341893160) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 116554675683404) (lf 16443547845) (lf 16443547845)) (node (lf 140204310388959) (lf 675618015336906766) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 97318390243469) (lf 117658683621440) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 819749695282135084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 1130512367651176462) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260711) (lf 17181310996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 1153035864822644772) (lf 11208417415)) (node (lf 93694038668630720082395158) (lf 139651063988320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 9372080992216517935150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8892402629997261095088) (lf 1130533262801600592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243039680132456466) (lf 4295254032) (lf 108863463030854) (lf 1243039680132456466)) (node (lf 4362592303) (lf 139646432968720) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 1080963973644025910) (lf 2089183) (lf 2089183)) (node (lf 9372058511608756486326) (lf 8560181037701221892104) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005875298439) (lf 107214061174830) (lf 1062957271447437380) (lf 127005875298439)) (node (lf 44535120453641) (lf 116553870213160) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 9298122900026426048596) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 7305658328797149446158) (lf 3195139) (lf 3195139))) (node (node (lf 11142328850567594852366) (lf 139651063988288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966907023) (lf 94564443062316) (lf 14966907023) (lf 14966907023)) (node (lf 1135039063399415980) (lf 138005219033108) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3457327) (lf 8560027923010472411158) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 792724804888477732) (lf 1204359)) (node (lf 8781505959233624260750) (lf 117653516156995) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078755400) (lf 810743596881182766) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194343) (lf 138001058758712) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033287691) (lf 3211631) (lf 1098975077242667046) (lf 5033287691)) (node (lf 7010591510958326464662) (lf 94563100622864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 963869282075770932) (lf 5973401673) (lf 5973401673)) (node (lf 8389566517) (lf 1130537662861443182) (lf 8389566517) (lf 8389566517))) (node (node (lf 1515657) (lf 138546786885648) (lf 140753327489132) (lf 1515657)) (node (lf 565315) (lf 1080981565829988368) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1135023662652096576) (lf 1925351) (lf 1925351)) (node (lf 2072827) (lf 7305649320498383061004) (lf 2072827) (lf 2072827))) (node (node (lf 10920940896786378424328) (lf 963869282075697204) (lf 1098992666073038928) (lf 10920940896786378424328)) (node (lf 128107132035271) (lf 116554675683368) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 138000521560072) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162383) (lf 8560181040999756775438) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 1107982276363206692) (lf 2483200005)) (node (lf 16308920467) (lf 963886881576763476) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 1080959575597252654) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856913489) (lf 1130531062167699512) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567463469188) (lf 3187075) (lf 9076689888258703278118) (lf 94567463469188)) (node (lf 4362543145) (lf 1135002771930857488) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 9298239976024551850036) (lf 1810635) (lf 1810635)) (node (lf 1135041811574325428) (lf 1153011673687425032) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1466531) (lf 117658683621416) (lf 8707800052675719594040) (lf 1466531)) (node (lf 125908377215173) (lf 1135001672419213352) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1135017065582264392) (lf 7315693637) (lf 7315693637)) (node (lf 1153060609606975708) (lf 9003074034455920082956) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 59926403964941) (lf 1135007169977540662) (lf 140753998102616) (lf 59926403964941)) (node (lf 12175328511995280900106) (lf 7895990184446622285868) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1941613) (lf 1130511268005314572) (lf 1941613) (lf 1941613)) (node (lf 3408159) (lf 90165859352596) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 7674737337554715590692) (lf 2617368583)) (node (lf 1098979476296319140) (lf 1144031964036055126) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269653364932) (lf 8855392014166615818286) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347177) (lf 140754334285892) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1225023080250851340) (lf 117660831105059) (lf 1044936280431722552) (lf 1225023080250851340)) (node (lf 1466539) (lf 963870381587218448) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 963870381587398710) (lf 16980353237) (lf 16980353237)) (node (lf 140204310421719) (lf 7305739390291907379208) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1026919682631049378) (lf 94564442988588) (lf 1153056756886061112) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 98962489376808) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 117654187327564) (lf 7449944167) (lf 7449944167)) (node (lf 9445881521099733975230) (lf 792723703900438542) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 792728653582860428) (lf 10939531328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027415751) (lf 9297978762848117375020) (lf 14027415751) (lf 14027415751)) (node (lf 110016824881924623630630956) (lf 140754333843470) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457321) (lf 1062957271447273492) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1107975676206186532) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 1144052856904466556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 7896026217641687826484) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 140754334384208) (lf 1990771) (lf 1990771))) (node (node (lf 3691175955) (lf 109962102112272) (lf 140750777352262) (lf 3691175955)) (node (lf 516151) (lf 109957605818384) (lf 516151) (lf 516151)) (node (lf 12986944728738600517712) (lf 9372080996614564446262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7986815065) (lf 9002947931467330224136) (lf 7986815065) (lf 7986815065))) (node (node (lf 1035927981061849222) (lf 954858784151683107) (lf 9076861041537218084932) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 138546787123240) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1144030862041153620) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 9076545759876487626766) (lf 3293443) (lf 3293443))) (node (node (lf 105015240155303) (lf 954873083104755784) (lf 105015240155303) (lf 105015240155303)) (node (lf 999913480043151502) (lf 7896161321232462676012) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 69826572574827) (lf 1130531059885998102) (lf 69826572574827) (lf 69826572574827)) (node (lf 3326259) (lf 792724803948953622) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 96767090294806) (lf 548869)) (node (lf 131403519221903) (lf 1080973869248479299) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 8855401020266358947884) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 1130504672680280102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9740061023700435124228) (lf 3342691) (lf 9076843009546522525732) (lf 9740061023700435124228)) (node (lf 135802505339063) (lf 5100601360) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 900818886352961588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 138005219033176) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777044238822162438) (lf 116561319460880) (lf 140751448440912) (lf 10256777044238822162438)) (node (lf 12819292335) (lf 117653516156944) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1135017065582231616) (lf 843877) (lf 843877)) (node (lf 7852466233) (lf 8707908112678497615880) (lf 7852466233) (lf 7852466233))) (node (node (lf 31338833174537) (lf 107214061436974) (lf 1153035867104346182) (lf 31338833174537)) (node (lf 57729259970569) (lf 109957605818408) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161895) (lf 1144031961552781398) (lf 7584161895) (lf 7584161895)) (node (lf 3482023) (lf 96766553423886) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3227973) (lf 747687704002871332) (lf 1597579)) (node (lf 16107577516) (lf 131952334995532) (lf 16107577516) (lf 16107577516)) (node (lf 16107839688) (lf 7379517380278345973806) (lf 16107839688) (lf 16107839688)) (node (lf 17114718443) (lf 16845766744) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 3375473) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 1135001672419213328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 954862083492184116) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576181) (lf 140754334695542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 157236471513110) (lf 139646432993296) (lf 882806687940509752) (lf 157236471513110)) (node (lf 1630403) (lf 139646433230864) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1144031961552699456) (lf 1925315) (lf 1925315)) (node (lf 68727329366077) (lf 9076536751577721241612) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7181033515) (lf 1144013272338382900) (lf 9076843033735778336848) (lf 7181033515)) (node (lf 128106595131529) (lf 1135024762163740712) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 137997836812296) (lf 131957033582792) (lf 131957033582792)) (node (lf 3457297) (lf 1044913185855569934) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 828752497295687716) (lf 13221568645)) (node (lf 31339638464533) (lf 1135023662652096579) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076821) (lf 7896107279136445759534) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657386792527921232) (lf 140754334187576) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3154239499) (lf 3441021) (lf 9076734924254977064998) (lf 3154239499)) (node (lf 499763) (lf 98961147199504) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 954863182198341686) (lf 1728715) (lf 1728715)) (node (lf 8523800679) (lf 8560036922513145774088) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528088969221) (lf 131954482479144) (lf 1098979471933505592) (lf 55528088969221)) (node (lf 8412670170696942895236) (lf 900815587817930792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 9298113886230101524552) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544365527102) (lf 96766552866830) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11068532865973856059404) (lf 5100797987) (lf 9076897092324469669996) (lf 11068532865973856059404)) (node (lf 44535388921869) (lf 810742495222071340) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564993069) (lf 1130533258238197772) (lf 59930564993069) (lf 59930564993069)) (node (lf 3178789) (lf 140748494503956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 1153030367264423972) (lf 9597689991)) (node (lf 31339772796951) (lf 131954482479200) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 9298122879135705120814) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 1130534361642156102) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 95668450738192) (lf 140749837828152) (lf 12013723795)) (node (lf 4362575917) (lf 109955995140112) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 954863183003811894) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 1144021519279570988) (lf 1153030369411907652) (lf 30239724216359)) (node (lf 1646665) (lf 954863182198259752) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 138546787385420) (lf 7449927719) (lf 7449927719)) (node (lf 141304291885296) (lf 738668410120208398) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1433647) (lf 131948912074816) (lf 1433647) (lf 1433647)) (node (lf 16040845521) (lf 94564442964012) (lf 16040845521) (lf 16040845521)) (node (lf 139104396091621) (lf 138001997414420) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375405) (lf 6125057705276382412822) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 7674737329858134196246) (lf 77978150488493595035746308)) (node (lf 131404458746023) (lf 1144024269602144328) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 1135001672419639340) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573166) (lf 137999850078246) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 9740205152083120300038) (lf 3342697) (lf 1153055656032239652) (lf 9740205152083120300038)) (node (lf 100617327796375) (lf 138546786926608) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553853078) (lf 98962489475124) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16309182643) (lf 1130537662458789992) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 117660831105040) (lf 134152230699096) (lf 14429642887)) (node (lf 1441187619047702584) (lf 139646433067024) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876611) (lf 6443073600) (lf 876611) (lf 876611)) (node (lf 1693418338862694456) (lf 1153055654153191432) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 57728185999397) (lf 1144009973803499566) (lf 9076843028238220197958) (lf 57728185999397)) (node (lf 57730333745161) (lf 116553870311464) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 1135039055815114848) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178761) (lf 7305739393590442262542) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3162439) (lf 828759099465728036) (lf 1089541)) (node (lf 7717969971) (lf 138546787221571) (lf 7717969971) (lf 7717969971)) (node (lf 5704933395) (lf 9297978763947629002798) (lf 5704933395) (lf 5704933395)) (node (lf 140203773452463) (lf 138005085290612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740152582155) (lf 3539313) (lf 1153022670817132582) (lf 24740152582155)) (node (lf 3825655861) (lf 95661806960656) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 963869282746941492) (lf 778323) (lf 778323)) (node (lf 139104664330421) (lf 6125057697579801018376) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 100066497314856) (lf 7674737348549831868472) (lf 303139)) (node (lf 46734412161093) (lf 810742494416699432) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1135039055815114816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 1062946278478807052) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15772000427) (lf 100066497495094) (lf 1153055658985029712) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 1144052852273938472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960523) (lf 1130537656016338952) (lf 7449960523) (lf 7449960523)) (node (lf 3195157) (lf 738672804676943892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 882795696314450053) (lf 3244369) (lf 9002839860469435924516) (lf 882795696314450053)) (node (lf 93091568025198314593337380) (lf 1144030866671910996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 954858784151928878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 1130517868833275972) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11745222791) (lf 3359103) (lf 1153049059096592422) (lf 11745222791)) (node (lf 516139) (lf 1080962874132037648) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 1135007169977516086) (lf 1810525) (lf 1810525)) (node (lf 7986798647) (lf 891809492369981448) (lf 7986798647) (lf 7986798647))) (node (node (lf 88255274378863047984037892) (lf 139651063988264) (lf 9003056044246666379320) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 1080959575597105192) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 1135017065582428232) (lf 16443613413) (lf 16443613413)) (node (lf 141304358953151) (lf 6789077437138304417806) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 95119232770189) (lf 116553870237760) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 9297969755648862617644) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 138000521609230) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162407) (lf 11811880980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 8781587017975575740452) (lf 10134610055)) (node (lf 30239992635415) (lf 138551552344160) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1144009971320225838) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419117745) (lf 114357464399952) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801122309) (lf 98960543219728) (lf 1044942877501489220) (lf 46732801122309)) (node (lf 8389107757) (lf 6442975248) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 8855401025763917086774) (lf 1040479) (lf 1040479)) (node (lf 1144050111280234678) (lf 1153029265873731592) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100617059360903) (lf 95661806960675) (lf 8781587035567761784900) (lf 100617059360903)) (node (lf 40136939708425) (lf 1144014369366392872) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1144052852273938508) (lf 16040927463) (lf 16040927463)) (node (lf 17249042672) (lf 1153011674090078222) (lf 17249042672) (lf 17249042672))) (node (node (lf 61026049777679) (lf 138551552344128) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 900814489917128748) (lf 13624729743) (lf 13624729743)) (node (lf 1135039063399416036) (lf 138004547862548) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522861) (lf 7305649325995941199894) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 9076861016248450646038) (lf 1335429)) (node (lf 8781442908838841073806) (lf 116561319460940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 7379508373079091216430) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 1130537658029604902) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960357789828) (lf 3244397) (lf 936845490657034278) (lf 109960357789828)) (node (lf 135802505322663) (lf 819749693805658128) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 7822320306140008218676) (lf 5973401685) (lf 5973401685)) (node (lf 7852679253) (lf 1130537662727225452) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237129) (lf 13087014928) (lf 1108013063494090856) (lf 1237129)) (node (lf 175926223028280) (lf 1135023662652096528) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 963886874261880896) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 6125057699778824273932) (lf 1040507) (lf 1040507))) (node (node (lf 10920940896786378440740) (lf 98960543318068) (lf 1044949469739286608) (lf 10920940896786378440740)) (node (lf 114912455614661) (lf 138546787221544) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 1130481580922486792) (lf 7047028777) (lf 7047028777)) (node (lf 3326217) (lf 9076626824669780443150) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 96768029818916) (lf 4630585349)) (node (lf 16308936883) (lf 139651063988300) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 954858784151830574) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 1130512370469748792) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8560181054193896308774) (lf 81000834017446539126980612)) (node (lf 35737953542185) (lf 963865983540641808) (lf 35737953542185) (lf 35737953542185)) (node (lf 12765696389844770111562) (lf 1080962874132398132) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1135041812513849524) (lf 738665111585325064) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1351843) (lf 13086851112) (lf 1153030368606601272) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 954857684640038952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 963880277192048712) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653533) (lf 1153035863212032012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1417261) (lf 100062001127478) (lf 140753326932056) (lf 1417261)) (node (lf 1663051) (lf 7379481350381815316524) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 137998104690700) (lf 15906726059) (lf 15906726059)) (node (lf 3211543) (lf 882795691481792532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 7674728330355460833316) (lf 2617319431)) (node (lf 134702322573477) (lf 1080981571400237142) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 1135002771931103278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419363537) (lf 1130534361507938372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 44531361898505) (lf 3473791) (lf 891813893100847160) (lf 44531361898505)) (node (lf 1564851) (lf 900819985864507408) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 900819987475267638) (lf 6241820749) (lf 6241820749)) (node (lf 65428660084791) (lf 1098975075229401096) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125906229502117) (lf 94568939257900) (lf 9003083065844430651448) (lf 125906229502117)) (node (lf 15503794375) (lf 900818886352863272) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1080980466318344268) (lf 16443547813) (lf 16443547813)) (node (lf 140204310388927) (lf 8559964868217642598414) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 130304007577765) (lf 117653516083264) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 7822239236948668891180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930162339885) (lf 1130531059349127182) (lf 59930162339885) (lf 59930162339885)) (node (lf 3309863) (lf 1044936275599491092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 1044925280483475492) (lf 13355901063)) (node (lf 93696104730989123407855654) (lf 1144046257687216240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 7379517383576880857140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445818464107209818288) (lf 1130534362313244752) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182981059645083369476) (lf 10939269136) (lf 1044943977013116998) (lf 10182981059645083369476)) (node (lf 532543) (lf 109956263641104) (lf 532543) (lf 532543)) (node (lf 53332690018385) (lf 1135007169977778230) (lf 53332690018385) (lf 53332690018385)) (node (lf 7986913385) (lf 1153030365385375752) (lf 7986913385) (lf 7986913385))) (node (node (lf 819750800901554310) (lf 95662612267043) (lf 1107993268392230980) (lf 819750800901554310)) (node (lf 57730333745223) (lf 117653516058664) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 9371909876321398472788) (lf 16577847527) (lf 16577847527)) (node (lf 3219847) (lf 7674593210272011567118) (lf 3219847) (lf 3219847))) (node (node (lf 11142328850567594819598) (lf 109956263641123) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040648847) (lf 1080958476085723180) (lf 16040648847) (lf 16040648847)) (node (lf 1135037413930598572) (lf 17181925396) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3506479) (lf 9002749780780306956310) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 6789149506826970382372) (lf 1335431)) (node (lf 132503030849709) (lf 117660831105100) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396644407632368042000) (lf 8855247898978539700270) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507192058031) (lf 138001864065092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9814001136676590682123) (lf 3244399) (lf 1107982276497424422) (lf 9814001136676590682123)) (node (lf 9076653869361651925158) (lf 954857684640038928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 98962489573428) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852433461) (lf 1130538762373087342) (lf 7852433461) (lf 7852433461))) (node (node (lf 12349259912) (lf 138549404860432) (lf 140753461706862) (lf 12349259912)) (node (lf 581699) (lf 1135024762163740688) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1144030862041055296) (lf 1990887) (lf 1990887)) (node (lf 2089211) (lf 7674584201973245181964) (lf 2089211) (lf 2089211))) (node (node (lf 1400875) (lf 98966986031156) (lf 1107999865461997648) (lf 1400875)) (node (lf 114912455614601) (lf 1080980466318344232) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110461640) (lf 1130504670667014152) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244303) (lf 9002902898769591320590) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 140749300858916) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 116554675683395) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1135002771931004974) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1130533261190987832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 3219847) (lf 1153030367398641702) (lf 1171471)) (node (lf 11511056563710617616424) (lf 1144009971319816208) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056413) (lf 9372026952319524274228) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 792724803009429512) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 117660831105064) (lf 8781587028970692018232) (lf 1351717)) (node (lf 117111478853765) (lf 1144008871808172072) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 1144024264971223112) (lf 7315693605) (lf 7315693605)) (node (lf 1153060609606910172) (lf 9076861010750892507148) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 59926403915789) (lf 1144014369366499382) (lf 9076861061328427384936) (lf 59926403915789)) (node (lf 1925323) (lf 783720899605282860) (lf 1925323) (lf 1925323)) (node (lf 68727060930667) (lf 1130512367516958732) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440927) (lf 1044925280483049492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 891802892078989348) (lf 4764852231)) (node (lf 134152768102578) (lf 1144031966183538774) (lf 134152768102578) (lf 134152768102578)) (node (lf 120960574963908) (lf 9298113871936450363438) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507057856721) (lf 1130517868967493702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023080250851336) (lf 13087014947) (lf 1062950678941237304) (lf 1225023080250851336)) (node (lf 2056371) (lf 100062001020944) (lf 2056371) (lf 2056371)) (node (lf 1810645) (lf 100062001201206) (lf 1810645) (lf 1810645)) (node (lf 140204310421687) (lf 8560117987306438590472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1026915284114751620) (lf 107213927219244) (lf 7674737355146901635140) (lf 1026915284114751620)) (node (lf 15503909063) (lf 1135006070465789992) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 1080981565829988428) (lf 7047274567) (lf 7047274567)) (node (lf 9445881521099197104318) (lf 6789140487533087719438) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1062946280693907620) (lf 6442999872) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027415695) (lf 900814488306450476) (lf 14027415695) (lf 14027415695)) (node (lf 110016382146554406048989228) (lf 137998775795732) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506473) (lf 17180590100) (lf 3506473) (lf 3506473)))) (node (node (node (lf 22541129293831) (lf 3195235) (lf 140748494929956) (lf 22541129293831)) (node (lf 93696104730988573316399126) (lf 98959536488464) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 819754094670823476) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 138004279394392) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659603) (lf 10939367440) (lf 114361021169744) (lf 5838659603)) (node (lf 8523341879) (lf 1080973869248479248) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 109956263641152) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 7986815033) (lf 1153035862943596552) (lf 7986815033) (lf 7986815033))) (node (node (lf 8486322024707295297670) (lf 954870335063883822) (lf 1153051260133146692) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 139646432968744) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 9372026969911710318676) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 1153012773601722382) (lf 3326211) (lf 3326211))) (node (node (lf 97318524477583) (lf 954873085252239432) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 954857685445673004) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856929839) (lf 1130537656955863062) (lf 62129856929839) (lf 62129856929839)) (node (lf 3375413) (lf 7305658333195195957270) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p41458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c04080091f3243cc85981ff00a23ea48c28119225d0026040805700b2014c3bd8f75212a0144004845b0016034405390b505261c0414c90bc88b70c1c0fd90b50527002c7058701217a0a4c171445988b2116c266400b8232428a004c08100ae01643bd90950232428c00590b50e021c2438390bd216e42ec2b8866d0a92167c00483a321611dee040805900a63dcc7c2877b05120a6c7c78fa10dfe1bec7ce8f9f0cda15d47bd477b81023dcc09c877a9ee7020402c80511ee63e440ff80d10046046408a829b00a244c47d4c1390aea05ea7c8cf730102016408c90d721ea1c24380870721ee43ec87c857505361f327b9c08100b23dcc09c808100b2014408c811121ae492c87a4f7383fe04e408c811122690826053820901a1020604080d900ae04647c88f73214a430438087090e0e431c86190c9218a15f43358f7b8a9216827bcc23b05c53dce08c808100ae014c02883e51ee63de438087091efa3dec2428fa5864e0e742b983649f4708cc14f4f918102036402b80531ee20f9484b428f85d20c52040d23f05360a24147808101b2014c7d48f911f4a1c047d14fa98b0204e40288fa783fe05ea7cac7771f953e2e7c5913922761bf48a04f8b9f16465c38091a69f171c2437f919e851f0364040828f05120a6c86c91050e0243fa147c08101b2493a040c581027201440bd80811f16014c028923f051e0f942c0832702220d941cb8dd324813e4e09c817c8103160409c805102f61604028832701020d941ce83e500120a6c14480531f263e527cbc44b0eee209419d4f959f563ea43848f9681030d5408880809f273e547d386ff1f253e5638086fd1f291d8638f87609f17014c2c0832700a23e2c1b2811924293e2e1aa81191f15202e450880aa25f44bc384918286930c941a4525384ae0b8a3bdc05900a6014408c877aa4a315441a45249917e1eba91ec8bd1135463e1ee83e108f6133285fc559009a0d127e5c7af01e13e6e436882a9e9719b4112447d87ca3d2a005c05700b2014408c8fcb00163e6c0688023004a0f041f48115226a382c85a90a30e1242dc3368701217a42fc23e876f23171384266513580a205fc2bf8575226344c48c491330e02463a3e4c8bf0f9144c68c591310dfa44d28c5c7090dfe462a7cdc05700b2014c0288f751f363e3c09c817f0aea1c247ce400b80ae014c0288327245a0f947bc8f730e123dec1ce800a9f97015c02c805300a23f2c84a90d721ea04e40bf85750e1243da7e5d22d07ca3dc23e6c6850de11e063848f5481cf1e043e64009a47a036402b80590232002407392491f9642ca924c0d900ae0144193923f214a430438490c30ae60d942428701218d48fe028924c81cf0cb406c805700a601f402883ad06aa49247bb8e0d040607ec08a80e705c5002608c923d00ae016400480811f9642d48518709216e42e633684269f9701640298051027207fc3bdcf8f1f361c2491f8f9c8103046402b805300a20c9c1f2924d1ee63de43848f7b001715cc1b284850e023df2004c119247a10941968081015a015c02c807d00a2002c004800124a249247e590b5089603cc3d9877b10520cdc19d83d10a8a42e481181d7044d494602b805300a20f941aa839d022a039c09184bf24823dcc7bc87091ef549060fe81f905c548f606c805500b2014c91e80d92482493e02b805900a243cc84b924d8272486a920c11900ae016402892411f16425486b90f50272492e384923f21ed4896912833a9f17015c0298051064e0f947b88f811f0e16041b284850e023e2a920c11900a6490490ac3e5073a3e047c387091f11219645088648f7748543dd4f539ea607fc8005249827205f42ba8581076148d691a87baa48f17ec10c5245824612fc171478d8f761e34921c86f0a014906196805700b201f4028909502720ec491fc57502f948f6802923ba0060f947a652398afe05f291bc13902fd48d6468886ea46706ac10c5231a42e1402917c71f09ea18cc3af522d827216040bf522b8ec634aa914c5370a7a191a232c4df08c9489e2708122a44b03dc414922391421eca44bc8b5112d488634286b2a427484c253521f8e3a1cfa90ec8bf1049486e2c0817ca433225c45a882690b3234442c47e9918a1fa290bd1dd10e1485646888c090bb21e442e485b8f0a216a909c825117e218a8e8c51123a2208a3adc71f0eb5484641288bf1115483e34e82ed0e5948362c98141207122ae4558642919f200c45c88c68fff233c46887fea41706ac10a45a98a261bb22d3c5a70a2616a2904c5770dd922ae46788d1114d1e1e3c388aaa40f474c4605205854e480e16e821ca40304ec09e82e2a3ff06ac0f051fd8b2619128fdc7870f4e03728fcd1eb06211ea640e80dd0f131e243d451f7902e20064628800a3eb0ca419584cca3e7125c2158452915322a432351f1846647be0d582e2a3db1c5415c869d06221cac8f5d1dd102d47a61158278a3cf1f1c8f2c8bd0f9d478e18c831690fb236c40fc3110f171e2c40f47738ee621f428847f5915a1fd23f8c8d10fe147862188460a3bf190c39788a99152477646288c2a3b70bdc18a812923b320548ebc8d10f75475646c87c390f21f0a8e9c8d1119d474645e887ca39f0c5418cc8cf11a2205218bc319058a0c5a282c4e905ee049a281c5050952140a8e6c3bf07f5) (ReplayFast.packedGroup 6 0x15c2b59254811f16cc2f94001811e000404852f18732167a977c28b02f94bb618e803706754ba697485a0a5d71a1439986b2a5d3197483a52d58de20a6c7f8434fa0d60d3c83492d5204a015c04792e78f2222fc41292e707324b8c82b52e78ae64b8c82b92e58a961692971c31d006e4b8619d844b1f754b7e32a85a6a5bb04c42b9816b0ace41bc328874b0b3e0d5437552d5a0d215cc09c92d5208a0a647f8817d00aa0994145808f20e61e3c23688bd0f6a4b6e08380e31f754b660d982e2a33f467c41252d7806e4ac296ad0690e0e41d4838854925a240d2969c5630c190d3e1a7906aa5a315d433585a08f3304c42b6816a813f1e6404f52cf863e04c42b6816b06a60994966c4670de1495e82e906900b241cc92b92a2869f41741a7902500b2023c963c797102620e48dc52bb8b5641ba1a7d05d00b241a40478797102620e495190730aea04e41a78ff1053605f2951c31f0ad211a41a9434f863e11ac1a7527384023ea2859c05124e63ad4036806900d6019c82e8ff1204a42cc7b292a306ee41a2951d2bb20d204c418f846b06a620dc43687d7111a05a42cc81ef0c6e4a8a939d27300fa4b1c0c5902500f21614008802120d20ecc3819071259715541a252c7a58e4b261c79068a58f41b402892c900f201dc8128ff10ac23eec01992c6a54741bc9519074a5934acc82e855f00a24b16957808ca57b22f43c7808ca4e749cc82b8eb5070e014495e8079204a062c96252c7811a41d43cb8795102621b444787d70b3218dc31c92a320dd4b1601b831d011a3e5e8348fbb1f2e1e42961c1cd05c54af695e9045023241742af927320ae3ad41c3803700a23fc4960c31d20d23eec235844b06a60cec95fd21d10614af63849068a4e7415c939803f1f7549ce82b806d20ba01ac81280691fe242cc836805124e64aee0c4811d20894ae643687d6a4cf499c411527386da49cc098836d063a166431b863920de41d495187d10fb222fc409887f104a20e419c8353253e170423390730a2215dc3a5867d0dd54a8e098816b254605a4132907303ce15dc3a5925f0a4a18d295bc011003614cc83692b583b202f2959c0331f754ac618e854108920cea957c797255b204c41c9158891f0c7c1a7448d891a130424752ab8862122a954c6850aaa14ba953c44b06754a9601b808ca54709cc94a52a1a50e20d294fc56908de0d4a94ec86d0f290a962be806d06c90a8e15182d705494a6e0219262a53315242d2500f825e403a94bc6b3046e17e294ac13125194a4e45a879ea52304c40c38169251f4854046528d8ac201840b5528b8262038c134816b020e4a263ea928791421ee2942c71709ce0c143a29283a3aa049a940c4f106aa121a90dc079243549fe26f8460a4fb13d43108758a45f0c2c9174bcf85d20b941738bcea4f712fc25c83090eb91af609b804902b51ade17b84e91f9517e635e85170d6d17d62fc85150be949e638a84db01663e7c2ec81c724ef23243f5c8ad0fd549d634e869f1a3902a620183fb015203423f7c8210fdd49ce44488bd105e46e2938c6850d6949be34285550d6949b6183829ca27f15442fc513da27644fc31c913ca4d7466c8cb8639233149a6409888ea4cf22f44179158a167157c2b090b2a4cb02840685263814202f2379c71f0e3a1da2377c6ef0a3e1bca0bfc1390afe05fa930d10322021c0c87f48079172201a92fc5770e961bb23c0c6ed0dd60a6c244443388661a423bdc77b0f01497609d81ad0059496e3a58634a4b3456492bd131011d44d602c9134a4ab09ac0b5524f803e14ba8dcc56d22b30c7c1a84753840a1d4c31a5149a2b21c143819148a2b3456438491b8a49b081c112524b863e01941a9523f84660b8a91dc1390af614ba90ad1e50f1d477e0339002a34f469c568869b1591469e34e869f162d467e45f8790a2834794444485190da214289cd0b1109544d618f8351011644c6417912f917a1e3a88bce2f21f71bdc71848559172215287cc71523bd431e31980d107f9431629787210d16133285ec56f0b4142ee16a881511a22032461c2f506211e0e461878310e213fa45bc70f0f0b1e1445b50b789aa1ca285ac31d06710d3618f834ca16322f4417414f825e053a395c7150e551ca638a8728a14b1c54176872aa0231c848085095863a14dc1bf8338a0231a1c266500f848e14e401e8150a00706ac05380d0a0031abc39e4fff882203727e5c4ad09fd3eae38f84f30dce1d72147c2f5051d3e8635586a50a5d3e7e17785d90e5d3e7617484d509ca3e6628084ad862a0f6e43b887910390f561ea84ad07b53e4623a8f8f90b61efa7c2c3bf0e4613d4313875f05b216ea39fc71d0e7a1cfc342854f0a5d3dd609b80450aae09640b04f738f221dde00787770ee93d5605280bc9ea714043a38f51a3a621ba3c0d10921ba1c0488b477b8ef6436c37f91108ef71c2437e90e488fb0c2c3b0429982720a240be400b8a72053a004c00900aa002c02c80571ffe400c0298f5103fe036480782992021116e184875a853319bc112400b8012036402a805700a60144005900520023d4c149c1390b0205ea005c00900aa015c029847d0b0204e4028817b0016002402a805300a207fc92680811eae1e047a7828b1eb21bf47aa40818cda0e742d3400b8012015402c80532475002606c805700b2)) (q (ReplayFast.packedGroup 6 0x1984837906d0aca226c2d5883710da031498352e19fe23ad4834846b1f764b1e01992e0a57b4174963806b204a15b482280691fe209a418f805125794b869708088a5d3141c8ac52e18f2e204c41c848ea58f3ad482e8051023e01d48129045030e4b1a959c54b0a92415c97b90708133026475a906b023a411483492b320694b6e09c921aa58312e424352bda0d211ac1a9883511421ee496d4347864a0d1a95dc0cb252620ca959c7070e0241d48389073254719ac92ac549244b15c42d051d1898e130c243512f85ba084a3dac825117e019497a4509807e112c071833b020e208c14cc8bd0f69026683582990132142481a85730a6249523bac26902d515a6192804b068914262b48775204a061c822905d00b241a42849073254611a408c88351f763fc445080e304e61ee40834509a06a016404c85310a12141c2b892fd0b4241b429d90710d0a04647f8846b06a620dc41a886d1142228c3dc81191fe215c497c8fbb0dda038c13281069f2b079c3064775a0ba40d402c912e8ad3417495980590132141c96240998ad201fc04180991e3e034c98490351eca40940988187208a1dd42b992e520ae41a418e922504ca4aec839856b1f2a079c103816d20de1f448e888bf0b422094330833907a241b27cac31d044a198483683d1067248647ca52bb82624bf4971906d10560f4443688990fae3e540f3820702da159c8374f95844a088431b8655036e41bc3d9c5ab0bbd1dd604c8f1f206a15a49849025030e4114098808300fe41742b6877504ca1ecc0f3816d0fb2204c41c92bc8eeb0c7c1618241023241a47dd8ff108d6038c1a98f95106102662b4808300fe4ba48128187208a40d404c87752575474618e85490a8e41c4836867f256216ac8e852bba0d24094839856b25ca415c18e8131244a09943d981e702da1f4445f92e0a44b0c741618241023241a47dd8ff101c6112c91247b3a57608923bac56901324b9482b831d0ae64ba48129035030e4114041807f1c024bf4836906925c620ac414886d114222143eb88a30f661dd47b2860b0b42089c2a49071089219f4161824102323eec9808ff08cfb0a0c14392c28c1704c431b865520de159c0f785ab0cfa05b430582650e861bb23bad06925ca415c098926503ce081c837856702da0994161824102323eec7f880e3089603da04cc56925d2020c03f905d204a15b418f9035030e4114098811920d23eec7f880e308d64b041a99057106220dc41a854b009622fc43688a110fe1dd445187b9001e041c04c826504e64ad4839906d0ae219f42d092f90dd94c360718106a603038c07b52e9827215d40bd817d060e40d40fc906925d23804980930b85020b8a980d0730e024112974c575027205ec0fc817d1c020a5a897d27320de15d409c817b03ce01f482e9301225e1594974906ca60f228c30645698ad2015c029930720493e5e95d85a68ad34acc2b48f9720b94c0e193854b00964c0a984c0d3260f40d49668f649f2f02349729057063a3e5a970c82525c14b360ff8fa88ad34acc2b452bd80b246e295cd2b9106d15a6966907300b24af42b452e9906e16ac43688a30c1a18dc973c5a10b4e152c1d645698ad24562966d2cd204a4ba482e92e7064e00bc01b90570a964c0e1cc8344a5cf41a402b92e6a5e3152c97852fb88f21332973d2e701194ba6966902500ae4b1e963805725a14b5627884cca5a34acc04652cfa3724af695e882ea59b15c4700813902f605f41489241206944be939906f113715948ac434fa25e226a14cd06b053214c481a834f0ae6495697285a120ae198429e906c869f0d3c967902524aa4172956d2ad0fb14956839805720d24a8c41788bd0f1e015c97d434f869e4b3c8129035030e411402b85310a12141c2b892fd0b4a41b429d853d20e2415c1cc906920ba49543e68467259a0d4a967c57525a241a292cc0592545495e34482e2869f495c2b9834f0a624ba214bc291052e0b8a92bd05d00b2141c92c434fa0da14f482b92e520ba0d3c2b89256869f0164836853b20e241a40008797102620e495190730d0a142428387970f2a204c43688390fae0d4c967846708d64b548124299a0d60a641a752f780aa4c0a14cc2990a8e4bdc2b992e8a5ef0a6497e907325ee4172982c8bf10fe1442980c54725d14bf62a3857125d10a6614c857320d24b9482b8037260a409402b92fd0b4215249809070a60b0a64834857325a14b962b9839925c94b4609c817b206a07fc7b2805325a2152c2a4905720e24c0e01b9301a562467c04452d1a5a241d297fc5a725fb4aec81a479f8006032a14cd05d0f3e411414c857120e64bde02c906925464b3641788bd0f1e4bea14cd06d20d240d402c92f7053240942b692550262016496692fba566022297cc7430c6e195483785ab0c114b3618f87910f2e22fc409887f107219f49668352a4ab099402c92551fe20a3497bd073254620bc45e878f011200dc82b854b25e5495602c831f08d649541a952f5906246e2979c5a1257719ac83a467d8a2e19f42d085110caa4aea14cc059063e04e42ba829902fa3fc4132828b20e64a7c2379255905e20d445e88a10f1e1ee40448005020d1e7e82e8059063e061c8129035027215d40bd927303fe079c8378f650aca0d444178833117a22d43c7879f0196000c04440918262) (q (ReplayFast.packedGroup 6 0x1c7480047318e2a1cc20a9c12f02a50536097814c82a304bc0a84335863a0cd219bc31d066d05b6098816c86a70c7c1a94169826205a23a4c7170e911d1638b874490d31c54907472d8e2a1cb2397c7150e5d1d1e38b874690430e0c8124809904220223f0c8210fc11f1641087c48f5720843d5484790f221da409c879108d1f9640987e48ef3204c3bc477f90261dfa1dec86d07791df6436877c906f21b441b4845915a211241dc8ad10751f7645687dc8f4f22b43d348679172219a401c8b910051f6e45c87da8ff723143fd47f9918a1fe204fc8c5013d210646288408b6323442d847fd91a21ff2402c8d110091f8e45087e2835322d40d4484f916a213a3cdc8bf0f351dc645e87708d0722cc341486791621a0a2d8c8910b6114464438510907b2214288481191061442407c8810a2112de43584b68ffb219c25b47fb90d212da1dec83d07790b5640882d48ff3203c16a42318ff608c23f2c7fd04611f8e3fc823083531f8c0d447798fca06a2007c779001d1dc63b8800e8efb1df4007477f8efe003a3ccc05f113501960328798854b0c9c152521b86f24962219c721086547c638f927ca37301948dc500f831e403a8cfc32524a1082603882088d231c8434841b5827606d23acc71f0eb11d7638f875c8ebf1c7c3af417b827205ea0bcc13902f1058e09b816282c304dc0b0415d826e05720afc13702bd05de09c817686870c941a145bb8e4616ea39ec71d0e791cee38e873a8e731c7439c4365864e0d9211fc13d047d10f6195843c82b704dc0ad47418e3a1d021a2c32506890d061928340853701d414d514189ea467a85fc57d251542ce03892cc9f570c247d5507580f248b2839c325217d41c616e82d9053d41be016852102f541b621884869f4f01ac09c8fa6a0d312f4200505d808e0c9c965505780d6025a822c6250ce940d60308131261a4a24946482f870620ba812c03f105d3fc62a885689f770c1c8f84f6580d61e5a3ecc8130fb11dd60c487749e3f12ec9604339807602cc19c4eb581a208849328225014e19940f1488f8aee4ada3d7d1410b310266987811d01310a6e09c829b24710a0e26384908133026475a8283032641143d7805925de4172429c4f109151ebe1418eb50132064c822818b204a1ebc03c879720e61bf4834482583ce032a3d7c0991d6a0a0c0c9904502321eba3dcc139051615fc0bc47af9fe21ebc7dd417d827205f40bd828124811ebe04c8eb520ba0a0c0c590250272064c82290350f5e01c43dc9073051615fc98481788f73026475a8283031640940388f6500220dec23792c701a642cc78f47af9d6a038c04c905d06f60c7c141818b204a04e40c99045206a1e5c839929f08de20d445087b9020e0994983817c8f2f04e496e42839d6a026496482828f2b113c242c87106a3231442942839d6a1e5c81280571d6a41a41a8879508ce026437e870320e641c483a84851fe20a0c7dd47978f2a4c3c90d906885071a1404c803325f60a0c07187910f2e099445f881324be20943d7888f20de15744179057252a41b429986390b314a562aa92eb0e6610fc937824101ed20be18e8537254d1e561a884671d6a026482e831f0abe01641a992e1105d0d4698790691d6a026437e870320e641c498890250ac2015c3ca8ff1051a1f342be905d063e3eec1a892fa8f2b026437e90730e0641c4988902500ae4b4404c9311204a15843cb8795102621b441c87d7252a09943e6857d20ba4bde18f92f6a62315fc14587cca61f41a4822870901310cee18e833a82d704c40b54775826215843ba530984020ffa983c1770af607fc1ff53018abe4aba1a8c79710260d4295bc74b0dd54ad6069808a86a320e41a850b3a06a026400d92b7256a42ca97fc54f25d54bf62af91588507015497d828326194b8e09c92e2a437026409c921b05161bf483952fb8066023297cc0cd00594bde2358352a5df015c977813920494bce09c829b24354bbe02b8055204a3fc4971c28924354b762bf92eea57b074c17152698f2e49a42cc519f8c6611f2835d19f011911fe23f92fa81330264835836725fd4ace3c78086a5170c9c03b848506c91e7e3cf80869f2f158c7a9c5ab10ff1834288889d117e21fa700c0612515227e2738f52912b19542d14403917e22521ffc3ff0986100a415c0cb0f3b22f43ce480d8a22220430487d1916a227a3e7c7d910262292305c4f523e90a1e468880d05a90a0e3dc88a10f2502668358099257a1f3c0398f6500da3ad403b8ff100f240942b9805120d240d497290571f2e0d74141907304e611b4979831d0a6214247dd4283863a0a0c330906d0a7a4b8c4158825117e21b43e8889d110a182a141ce010b42145c95986f101a60a0c1438f1f2586089a3e7c07900da3ad403b8051204a41140c38ff104d240d43e7856b0ace41cc837865520d24bdc82b8037011a1e443ca88bf10da20943eb92b120e241d42a4868525b94bde2b992f08f9f061c134813102d61f3c970c8bd0f1e4b4295ec099257a047497052f581c6112c01f80f6a5c341ac9708098a5cf1a1437552e1a57a04649709025257a01447f88eb520ba15b418f906908d60d4c41a88a10f7220c445f87af1f7600cc071810704ca0b0c12080f0a5c3014403a807125c14aee95d889aa5c33d942ba905d25ce18dc97090350caa) (ReplayFast.packedGroup 6 0x4874427928710ca0a941d383a106ce026408e81171f6e107c21186370cd6198419b8f6308390cde25084111f8e00fc19b4423813211a421184a70892112c7da8fc30e0215249128fc48847128420d8ff51ae5107e04c9051083e108c1e5863708d2129c1ff844b217a151c7e0446988d611a47d785711e421682828c49b09422c447fac8911142117a7f5c2a507423e7c08e90429f7f0c7c02e813101c600fc06087769f3f1c1c380906320ca4a8c83347cf854a1f3c04c4f63879642323e7c367023a045c7b187cf237220cc41a87d1250e3e7c954904711663fca7cfc05d11a23efc7fa8f9f20913efe2b6805d0e121c0c7f58fb5209e414c23580e31fde041c826826503de499a7b1d0292272409a3e7c117023a0d9c02e87cf1e474aa482390771fe63d8c94f4f15a56e41823e7c11d11a20174098811706ce3c4c8308ff520923efc1cd857d0e0e09a482d9085211241443428fef1e461bc437590831e2a1d0c2b381ef0c221f3c0b64f1391a2017438487030ac2410c7da904f20a60e6c2be86851fde410478986eb209a20842c9874303de4a2a84ac3cb21293d8e1348f6299ab3354210529fa0be0e6c82c52958e864a2e411923d0c21499e377863d0e86184289cc709203d107e8dc9139083d3fde32a90bc9fdb112c19b4fb7823a045c7fb8fed1f6e4946235930ca10f0c2417150558cb208927cfcfbf08d63e7a3bac0610ee9414601f809b079a3fe2800c0e3007e20842258829244603ca7fcc31d01c6112c3b88823066d3fde7f6826920813c5631b90830c7642040ec8f1504453fbe342888e9f7342c48dc4f13a092158482390411f6a3c4c410857d10461c0c8f2904f02d61a1413286f09ec71bfc83e856102d61c148f2907b20fe2224342920f111e18f483c4f5ba57e3c9e01d90009a97150419d4c97916640ba284c62507fd0dce2b885a4854b0a941b985090086045c64b8f491ece3d8c2358063023a3d1482b8f5f1eb609a42b6930d25420d4a64bcd4b054a0dcc2848043022e047482b8c971e4e3fa481b805f08d6123c41a9287205e40747d98f9f84d24c32793c2a51a964b7c1ff4f218a9615247f68ff7007e4ac264bd033192e21e41ff4f15860e3c5264bd0431f72417c2a5854920aa11941318c9720c5352e6a5806b0a123c76021809688d33fcc2348ff89a97047415283730a12045c6a58f491e8a3d7c7b48f5b1ece4b047b14f1988d638026a5c09907fe3c647f590431f6a4124823901f237211ac4188afb243a03144108c47208218947f88d4b0c7e412a78ccf191e3a40a438490269e3b016c1348f1d255206248308fbf237211ac41a928726193c76134905d20c21c2482f4f199fe61c247fa48b384d24172152c06d112a0a9408e88b31e27234482348b391a23e7a1b9c09911663c4c1b94f159e2a087278bc57125cd3c5616e829c86e702641b9854b07fe21e494a4f138a12010c03680969e234a6423048bd917a40ba284cf17022e026445985091e223d847a48f67079a3c4c7b1846b1a6d3c4e036889525163da2284c509253e026478b88b3022e0ffc44888a108be3c4c82c8f2101aa0f3457b4f13a53e3c54789846b1a6e2bec06a84131e3219546a54f13a0aa3c747898fb89e2b3c547f68faf1e270f342258d348a13026408b8f1711661424793805b023a0ffc44888a108be3c4c7f7905f20b241dc790803b2002157c9334f1381aa3c6478e8f13205701ac45c4fef91663c9c7f7846b15f53fbe82a8fb908962be2793cf151fea3fbc7f6855f00be00ec933900099ab213c413450981323c5c459811700da0a9444d811d05464944284907720fa1bfc823450980b6335428480d51e4d3356843902904e63352284d02b20823ed4828901f063a14dc1398508a0574a9c8108fb120560c7429b826d0a1311b428452a784d22b5a928cff51fd61bfc7fc48b3916601b444a925120b20dfc83b4f179e2e011c7b392a7251a3da2953c11d0e123d7a945c2a50dfa3db278bc047251a3c5a66ac46d19a93c5e953928b008e045c04c83ff2572415c78b4ffb88d6123c41a9287261a3eca78bc11d1e2603547fd4f139e2a3c8c78b8f131e363c84960c18904d211ac81a4ffb95f62bf47fd8fe708d6409a7fdc05f237220e43ec8ffb08d6411c3ba90769ff73fcc2348ffb1ff24a143a58b02a5730474830905f256f1c2482152a9a08e41dc0c49026a54f01b402383650a260d12468c8d120a21bf48244f279e4e1bfc78d529f80da225294ad03306e240da945d28b2523011c946c54b06894a2e04c928900da0dca944c047012d49f6943800ea40b0c1c9025279879a42d292fd2e921694966908920ea4a30e241be905aa473483c29b803f1116487419d522d87821002907c5370b3141768dc9025a5720192800c3cd2129325e225824b192d22fe45f91b89f3f41dc37f907c91a31c043849086918b1a4429748a18982131c1fe43739142417c1b99076917f20e43ec8168917b40e40c4901c9173080445ac57b02f522ce459905f06d24162459c37d06e24152448c4b9112122c607888ada446003a450c38906e2418244dc58106c922562b98364912312f41fe47818afe1e02443c39b20b9221602b929086730c7419c488385de49e2440c723099921e62b7889490ef0c9495447538cb21d4a005c12f001521b638a8f9e90d7)))) (q (q (ReplayFast.packedGroup 6 0x464c02f879910664a4c7908f3f01363dbc8d580d50196079c0bb8265022e20d480b4f6fa36a0174868806b1ec245f47f08f211e7e00e40318fad2056471445691930f3220c490e844b105e0cec8df85310aea0ea47b4c66d0b453d8602383a5012d3c860318fad00ba434481591c5115a464c3cc8831243a01ac7f08043012e3c841d483a5237e46d4410917c9e4301748688063205622b41ff4cd58ab2057a41ac0631f5a0174868902b238a22b48c98799106a4a1c7f080e300be041c468c46b236922b602e90d100d622b479f8043012e0e848da8f6f237d22b602e90d125b609940358fe100c63eb404d8039115a0e7c44d809708ce011c022811122fa422c80b831d025e016c071927d020d22b602e90d1205647147f080631f5a46ac06a88ad07360e848be91b5237e20841e6863d19a922b6035889b09e2045c468848a8f8f07540af405d822e1f1c8df91b5115a3f8480b805d232601b42b983a11f5e0d9404b917d09e20114225848b211610c45c1811d0302454a02ecfe1236a22b40318fad00ba15b4152846b106a4a1c98682691e411f1e8da87c7031206148a98f6921151f1e8da8f6100c63eb47f088ad0f8e422c8da8f699eea1c0c8e347c78ac2017401e85390f8e002c0db8f69111247940b481e704413da62cc8637044d1f1e2b087c70f92479444581690b32079c7b3c63704493d7e022815a915b0d9c8da88ad237e0ddc1c1919322fa01b494448ada36a3d7c8d5836700c63eb402e81311fc219b47b4917d06d6464c0368573012e168c02280430a92422c79f91c7049a026c7b3803f063a038c45692f49ed30d9c9484f5f86ce46d41c4837d237e4a448be4f5b89e2121a7a2c65923953c6603683a1012d018e7f080671e323d148be8faf237e011c04b839b232646d47af8367022e405c031846b054a20d4943930d04ca04748a9818921a207fc0bb4f459e8a3c827a4c44b0f6a0cea7a2cfb106ce3c640338e991e92422c0228f69237e3d147af81891e7e43447d381ff0a2616040bb815f02c2464c11981cb05c60a5480b822500c610948ac8f5b23553da60228fb106ce42cc1d083a90a9a43448da91932356057c2b681d51e7e0f347f0843b1ed2208a7d8cf1900ce025c022908b023a454c7a4c18f030246fc85990d09e33019c8da8fe11e9246fc7d7917d007e3c64022908b0a8a04748a9824702a21f2c91192f51ecd3c66033809706ce3c627d7c047074e025a7a4cf631e413c660338f49237e42cc86880970742464c8da856d023a045c8a990171e323f827a4cf5f1e9246d27afc55b0ac23e9c8684f499e8a3d7c7a491aa9ebf3d7c8c98067073e025a7afc55f1ebd3dbe3848f209ed7454c7b1c70923693d167b78f6b23563d8c050804300ce025c1b38faf211614e47a2917d0736464c2af859911123ee48688f6d83fe03427a2cfaf2116019c021809706ce3dbc7b591ab1ec63d147b690d10ab63e9a7d7c0431f3f02847cf4f6f8142010c7b7908b1f3f075405e4f6f831e3c827b5c06700863dac04b4f6d808214e42cc888b0f92053c0db929a9ed70fac8e2855d06ce0e7c1d2919322fa46d47afcf5f1ed342c41528f67822e405a7afc8231ebd3d8e88d80670c7a471410392649ec31c248a94f458ac23d847a2920e9ec3222c90e91b51ebf20847f04f499e7e108c7a2c6370c7a4714926911a9e4304748a94d738ac2062c0b448b580ae062c97d443b807e3fb2108c2111169108e92c8f26866f10ec34680ea854b018c97b429185220a9419b83ff20563d72152c291054a0e6c7b083a11ed23d9c08b8f4520023d22148c337052201ac2ba8f9304ca0a941d08367023a045c211805f07fe17ec9398f211ff63fa2211c3a10b0a108c8218f9f206521362db8d72883f00ec1e6841e909713fc3fd8870883f1084426884b243a42c492f429185220cdc81c841f206d0a46148834b066e01ac45c83fe992f08cc12d4291823a0a42219c23b08650a461489033052240dc19b8581054a0e6c1488c9720713c8e0d9852e992f0cdc035817b03ce026479187090e0618cc64b4f158982234626384008523047419b806b117204e415288d10846417c82383270b024b6c37f8705012a045c83e907b20fe0a4434286eb0e9a100426383c101d600b2468c33700d604e415280991e2a2344193839b0b024b6c979829102f6079c79190490e0e421484486850dd61d3420084c7078203ac04a802c9e471c24381904d20823ed464b855d0c7a4a544104f21a06e22e483c4f138b7235ce05181b4992f2344973904e8f9f04240164423a0be0e8483b441f8e121bf48178f6520790cde19b8f5d066e40741528367022e325c08e833701323fa418f87cf074e0e842b691b9206220c441988351072487442788650fb2108c7d98fbf083d325e1528099066e047408b87cf074240ca3e7c367117a1f3c7f48c9720391f3e80e836700ba3c8c789903888d315bc2a386490b410cde19b811d1ebe3d9c38487070e023da47b58f6d25463dba19bc2a506ce1f3c1d083a7066e408c813902100be045c7f3846b091e20c441a9249250e047480f8fb125ea0abc9864337854a1f3c1d383a106ce0cdc82f9059063e15b48dc883110721f64211c05d0262047408b90471fe63ef413480e3007e05b40638776866f017415283671fd646e44188833106a) (q (ReplayFast.packedGroup 6 0xe74336805d1e1a000c79f8031116602dc95887d3238e1e442a487c90b46053c2b983391f52464a1cec565211622fc1ce91aa917f0d9c02e8f0d00063cfc01888b3016e471406c808b0f22487445f8fbf22f922fe2a29278873b0d9c1ce456580ba3c340018f3f006202dc7b485650ab615cc8c988b300ba4b1478645658a9a22fc8d5866d0b4622fc8d58f69073b017478680031e7e00c445980b7238a0e748c9856525893ea68e2856500ba3c340018f3f006202dc89a48bf9f5245f402e8f0d00063cfc05b88be9f533da42a680031e7e02dc8e2805d1e1a3ea47dc91ab01b22a147dfc39923263dee2b28f7a9f7319b41d185a29f533da40018f3f016e0174786855b0ae6464c7bd91ab074642e27bdc03101b244d27b4c54d1ed13c8611982a0917f03641e68a868fa701747868031011a021c1c0836f01a646ac040cfeb2325000e02e8f0d000600bc01a8fc52115000e001866d116602dc8e2805d1e1a02048688567117e1e3c04683670f3e464c2b983e50b463eb42a681ef21161f4c0b448bfa38a159c00188b3016e4794858816903de3eb41f291930f3e4562040c0030cda22cc05b91c500ba3c348598fad117e02343c790b10f32020245fc3670b4d22ce02e8f0d00ae014c86890b31f5920ae02e8f0d0faf3da41c2843a8fa7017478680350fae4a740468367236a0e148be804b25191e7e02e8f0d1e420dbc025917c800746ac05b91c500ba3c34415879f21a215d48598fad00a6035c7dc91b500021e443c7921d21621e743cc919300f23ea40f380cb00061f4c8e392b122fa0e6454247d39f8e3dea3cfc0b7238a017478680570ace22cc7d680d703de05a43e987d725264a743cf48b3a38a159c02e8f0d22a602dc0508fb9117e22cc8c9807307323fb2459d1c50ace01747868057016e45644598839202e1f64037816903ce034245fc0a100ba3c3402b91531f7e3fec03780d12326079c45f4ffb81420174786807326063fb68be803701a23f9e0f388849f7f05948a99017054609a45b14fb980ba3c347a5c38b236920ae8d5882b238a01747868e991fce075484580351e9643442ba90b31ff63eb48c980d71f7d3d2e02e8f0d235620ac7f381d5211600d40db80b7238a015c2b3808d00ba3c3402b80350f221e3c3e491e5029a05ac1208265058520ae02e8f0d07023da421dc54b22f905f62b3805701ae054e0f7808b242a05a205bd1c500ba3c3474c80b70022054c8df8fed08763cfc024908b03060634868911b22a615d40be443ba236054c8df802f00220174786882b21a2060c2b3908b009a45f47f0843b23263d2c41590d10876464c2b3805d1e1a015c7dc4f4b80ba3c340c1908b0a9a015c00a8e9901b2034c8d58fad0cda3d2c11381e7040606ac0aa82e30b42147c11f8265255a05b221dc05d1e1a10ec06c80d323563fae1f28fac88770174786805701121e443c7921d0f3a3fac7d683e523560f3421d91b49fd701747868057013607bc065482b80ba3c348598fa91f5a079c029809b01a60224415878e82a70044009805d1e1a062c0c890d12236422c026804922fa3cfc1c38153232601747868feb1eda3eb20a9c05d1e1a446c0c991530316434474c9000816f471402e8f0d1d32054c79f80b71fda46fc0c5819306f643448a9911b2042464a7f6cfed2116153488d8f69a36a0d9c02e8f0d06f20e2c8c991ab0ae63da27f6c05d1e1a3a640c88183031a46fc868911b22a615d47f691931ff701e40be4fed80ba3c341bc91b4816f017478680311d323fec8c98fed1f5a014c06980890f221e3c3cd879d016e46fc0c5819321a2454c88d902180f240062c0817c816f017478680d30136014c05b908b0306434403c88251f5102de2b9805d1e1a00c42a6815f036e02dc800917d079a46ac1ce85a30cda446a800c39906893fb602e8f0d006240048df8fed223646ac85980d921a2060c02b8187211602248a9854d0f22058490e8259238e4b948be92b123694006039805d1e1a062c868911b03fe0a4a7fdc05d1e1a3a647e191ab1fd63eb47f691bf0316064c0c890d122a6446c845807103fe05dc0bd8281050a144c7fac15f1fe7072c1714fed80ba3c3474c911b216643440c181872116454c2a6816102be072c12982e304063d2a7f5c03101a63efa7e1c56500b200c406c8fb99f7245620a9d1c500ba3c3474c8fc3211606440c1818d006a46fc868911b22a642cc2ba8fad1fd606dc0be807923263c843cc88310f923efc06b91ab0cda08940b785a1058614c412081529e430174786836706de3c827dfc0531f7d3fae02e8f0d1f86422c88d8191237e3f9e1138fc78cd6472a7e1c05d1e1a3f9c8a98fc321a2062c7e34fe780ba3c340c98fc7a23646fc7e2c1d51edd3f0e74c911b1f8307540af86bd0a261454129817d2482006c0bc81b5050a0b8a7dfc7991f7344c40444fb7879a2e027dac55702c13ece119830705413ec625c848a9f5f042c0754fa7808a01ac4564f6f8a9a057a7a4c03f1e9120b621892d481cf20b407381509ec3112c19d405d80ba446a790d28d22f922b62ba854d106b3e4c0bd81611f76057a031c55902c1017602e90d100d6018c41a8f6122fa46d41c1836b237e02060409192906b46ac8da806300ba4344035838906fa46fc7d7917c80c70174868902b238a01ac0318fad115a) (ReplayFast.packedGroup 6 0x14c06b80870f221e6c0db81d51e7e026c05a439d816e141c7f0805d1e1a02048a9800921a2061c0198fad00a6209488d8611011a22143c881e70f361f2411181b7029a0e74845479f902a0c520a6c2470299184641280b70a62000c1b38fb9237e15bc2d140b79fc20174786808122a60024868818700663eb402980b7237e18443eb808c8c23002486880b7237e18448d5911b1fc2209402e8f0d0102454c0198fad00a61e443c7879b0f9247948078d732116079c11181b7073b075479f809b01a602d205bc6112356446c7f0882500ba3c340409153001243440c380331f5a02dc3c791e5044a079c41540b780ba3c340298003073a02340698f3f0f3e02da415c00921a2017478681871f5a014c00181690ada02da412c0030cb6446a308cfe100ba3c340409153001243440c380331f5a014c00180d7010e4a7444686110c6e446c32a91bf0ac20e342cc461180ba3c347a5808122a60024868805d1e1a061c7f080331f5a014c06b80870f1e1e4430891bf000615bc858921d2372464c8da8f6125e245f2308c05d1e1a3f84019800921a202048a981871f5a014c06b80870f1e47946b9911b03ce0892040c05d1e1a3f84019800921a23eb40298081237e062c2b0911b236a0e3c45a87910f1e4a7490e91e5111a20bc6b9917d03ce18447b385988c2314c429c85352116471c026879c868f15641a340818012434402e8f0d104a422c0c180331f5a014c040808d0c22446a040d11b0102184641591b48103000c32a8791243a46d402e8f0d00660204298854b0c212096001863d8a9a3fdc88d46119ec245f22dcc689047d123e02583428013002488d443b8ab2053e02683488197157c1bd80350a7222fa004c0030af601747868e99040200240bd81790036032c32a91bf032606448a9908b050a0a0417181cb0b7206d2065c003040215ec0bc80cb0a2a18d427a830920aa1d72065c003040215ec0bd801102f201747868e99010246fc0c9819122a6422c14282811fe9020685e80028013000c2bd8fad001246fc939865500f201d48c99017019602043c790b1232601747868fad00a6234424740cb80ba3c341b3836f0876168a004c0031f5a0174786800901020e341bd91ab016f0f8c8c9408180ba3c340298f6b1e7e020484580350119020602e8f0d03aa01240af8559254a45f2004c05d1e1a3eb402980088017149428a86b880130174786878f2162000c100857b02f601e48c9837b25f9000e02e8f0d238a02dc3088f3f1f6e032c80b911b0012002c86880031f5a3dac7b1878f22a642c49718fa88007020400191bf238a02dc7db8825211614e42ae80090b3218f48d58fc1029d02068e280b7000646fc7db88252116002429c855d0b3218f48d5805d1e1a014c02c808080133edc3088f3f016e0174786888d253a002402e8f0d016e184479f8fb7111a4a747b58fad1112471400191bf104a422c29c8f6d1f7e46aa005c05d1e1a471405b80571f6e184479f8003237e20948458539006215742cc8637029e1e443c787c923ca002c0db8f689ec7000c7b191be9ed700c402992b4904b46d44128f6a9f531e648c94f6b9f6e184479f80b700ba3c340a78009801200020a7cfb700ba3c343088f3f006202dc04640cb9f6e017478686111e7e00c405b8055011a000c8df8f6b0196422c00191bf0f2248743088f3f029e46ac793917d009a017478691c5016e3edc02a8f6d0a6a471c298879c904b3ea4412917c9f531e4490e8fb700ba3c343088f3f0062000c8df85371ec23f82412c003237e156402687090e06454c8e3879d84b205821a3c04d068d053e3c7879d2162479402e8f0d00aa3edc3088f3f016e47147e08fad0f32026c069814f232643447d48581104a05ea7e0c78f1f7f42c47db91c5000646fc2ae83e522b2464a065c05d1e1a01547db86111e7e471400191bf0aba02dc29c8f6d2356032c8c992af016e3edc02e8f0d0c223cfc02a803101193db6018855d01b218f445fd2690115032e02e8f0d0c223cfc7b68003237e14e402e8f0d00aa3edc3088f3f006247142ae80b701161e443c7929d0f921e74446800b0b3206dc88d863707ca3eb404d88bf01953ee602e87d71e193ede02e8f0d00061f5c8df4fa9800646fc8e2805d1e1a01e403990d111663eb27b6c0d31fd5184600191bf00ba3c3430887d7871e46d2308d11b00ba3c3430880531f5a028402b90d100a23db2308c003237e184484585390fae47142ae80b700ba3c340468791253a1f24446800b0b3206dc31b822722353da600191bf00ba3c346b988bf83ce088a308c7d7016e017478688bf1f5a014c04688bf1f5a184488d48bf80923e7c88d461180ba3c340298049000646fc8e2878f23ca184486888b383de35ca3ebc05d0c1e3c323e9c3970ad1184600191bf1d3207540af8fc10aae454c38291c68c1f00cc7f040038006446a2b2c54b074615a22a2c5490b3d142e307850b0c210e7602e80871e19054e2a290b4829f159c01880d302a5000e05b80031e7e0174786814f23560e748da838b0aca152c8e28fc3232615cc7e385a28acb46ac79f805d1e1a45f41c08fb6829f053c8da433986de45620a7c05d1e1a1f5c02e8f0d00063cfc01888b3016e053c8be854b1f72156c2b992c52325053e02e8f0d00063cfc01888b3016e41ac2b2908b0a8a))) (q (ReplayFast.packedGroup 6 0x1de60998778835304cc0d443bd86420ef2970c4ef26a5352e17f8d4a9e3b01b478e41538082054a83cc55725c1136626c9078a5af0e1496b439d807e0e72868c2ef21a147b617491eca14b47e48525149a2921bdc37f86fd228d33560268cd4a6bb138439e489b80f2226a9adc30523ae474c9acc4ef26a6049c35f80fb09154d5e269840f0a0145de8bb81c0a6ab23343c5828ea6a70c143a253518d5e097a6a5c4eb1a954d3e173830ea69b13bc8eb91d3024e09b43a2534b89ce13fa9a4c2351f714d1e3b7922ea68b12fc0914dc39b8613329a1cfbb04493e467c88126a6830ac418b533f8252183c06f533d89fe4cee7a88744a0cf12ac25482f90d92419c3a24fb9842a08640508fb8a6730ba47a25337880e037299ac41301b93cfe06e87a10f46475c4208f3f025105fe038817ea6674ccc681532ba6561002999cae7265a0bc41858c3315ce031427481290f821e9c06e80ad23ae21bc2809331899e048a997c78d02514cb62088cfea657499403983faa6530c2c311875a84fb153c979427b84fa0b3413d4d7380ae35ca78ec39f1e394c9e1ab8d508f5f1ebc0b4532580960ec2991c06707f94c861ce824d01cd493e010924ea63f1a14297531d8a6e42d2918d2310e5d4c660249318a613151c9845207809a481a98dc04b075d4c662a981db02bd21e643c8404a62f0eac04b520783ae481a19cc059104642c419c5315817e0ff23cec79d08c14c4e2778128a62314cc0c58598a61f4764189429380f20a4a986c7eb10353dee1ba8f7a816b11ac05a530b864e0fea984c65d0b414c1e31282149ed313bc7b453038222047a043c791010d4bde29285f68197016406552f38b6648ea978c18701194bbe28e85f6a5d713a495b52e980aa4c32973c32708094b8e17b831290d7137443552e184b20572558cab5093e2ac296fc32b064e122296ec43108bd4b560d88218a5a3179c2f0852ea59f1a9c356852ea59b139c45f8f5109fd4b2e27284e71a4d4b2628f85130d7122fe17f88bea58f140c06e92c18f5621ea95fc08501c14ae626384c309154ade09481c9a46a13fa0e2c1c90592071295ad1d323ae0c1492981290bf602fc20252b189e20a0c20252af886213c41aa928109124ab635f80fb250946168b58efb06de4612954d0d521b60e1476552a787020dfc78552a3a2e23bbc1c6917aa543138490f529fa52e096a94ac2e72235404627883610809086e319821784360b6410b443da02210f2949c62325194966373925898ef0ae41598c769fc30ae47f052918f1612da946c30b0ebd4a2e18883190e894a263f881f0a4fb15fc0bc527989aa21a2939c1a1110549b621c80eaa4d301c40bb5267a5b60ffa92fc60524a5496608882a0a4a70c142778746a49b164c88c517d857645f2923d0df0e66438a055c3c10155481e2a9815ea397153c04dc09b0be5471e26d872ea38b1a2c21e4e998e1e3a643a251bf817e491a8dad03f223a46ae2a9815c919f233c127519387ae12c427d517d8282070c8bbc2d3049d456611582af049d454e26884a109f544e62ab85530e8122fe27388bea26b164c88451318942114a88dc1a1038d43462ec84db0e6121b626d886c86c70d8c1ff50b9892e1a6c387408f8a9e023a846c1650d7e0a8a845c16f24d942163be883ca1071b7c372907d8bd2178c2974ffb89d63fea83dc2f90e8941e617686a30e59419e4178474a0cb18143a350638466097a830c59321b90f0e3fe88550786113a82fd1eb0e59416e8fc872ca0b31afc07d82a2a0ab13bc4685051a3d61cba826c22b1ec70bb47b1872c82570bf427681050da204ac13c9047900e1efa821c555068940f60bc90750c5a0ffa819c57b02f140c69828830a0571b2c3a28e990e19408e8e98746a02f08e421a80eaa003060c84d4fffa3ba1cb27fdc6c90e893fd62c986469fdb16f43974f6d88263db27f5c43109113f8634f870e9f8f0d7c2974fc582ce09da7e0c6cb1f7f164c3864fb980e200b27dbc60511553eb62e787289f5317ac90f48cb9196211c27d4f6d8b9e22ae45587469ed7126c2814f69860a1d148ea81289ecf404435c4f63919e09427a5c8d323ba21a27a2c4d90d361cb279fc4b107ad3c36903872c9d331e1446a4495865e12548bb4d4b8db61d12468c2ff117f1b2c3a2488584560a1a42ec57502f120be42e88d89057204c46548258aae05723ebc8c9108a0f5a3cdc0fb0d7e0a82329c54d02b918f605980c502523ffc307c7a70f810d4e183930b043902d602b83790ada0234898835280bb1534004c04502bd000e02e8f0d0c1e000c00483f72326017478683eb23560dd405a4507a47e1ae205ad11b0c7a002485990d10a0e02d4001805d1e1a0fdc96791928a0f000c004805d0a0e3c3231ec00900060174786863d0a0f0164283463d8012000c283805d1e1a183c02e8f0d237e0dec2af92af016a01740468f0c8c23194c2d1450787ee464a1cec44d1a95084600980a724a6058205ac0090006017478680b721a2060c05a908a816f01c410840b580060174786818b0c7a46fa04dc5250d710206024815e80133f8402e8f0d0102454c00490d1030e00cc7d68053016e141c1ce91ab01ae021c3c8878f0f9247940b4911b03ce02d411181b70136053484540b59e8a000a04dc05d1e1a3f84019800921a202048a981871f5a) (q (ReplayFast.packedGroup 6 0x9820e8c1d113ba0cdc2f18f7d0c9e075c33386650cc213d48f8875f05ae04741d983b504c2420e1ab88769efb178c4ee89e1084a3df432e93c12106332c61d8b7902ce4ea408e83b306aa0a4c69086d1213d420e31084f50612420c3b053c18c4213d41859233278211f29d4cccb187627745bc87b902ce047484d909907660ed4381835710ee42727bec621084a13d4917875f0cf230ec184859b199605e49d48b78866f074415487150e3e4ebc61d833716f213d42128621060203149e193c908020ffc68783b706aa0d5c81084db1a4213b409487bd0f7e1fec403842b1a324f2c184874f1996059c3688f7ca79727744f082a90e3e1d84160885d19954f263358425275e04741d983b506b24ecc75a53c38602188421284f513ba27847c291f10ebe19c435f83090b3a166c665852f02ce1b7469084ed020a04a4823827a918b067c0f1433783a24ebc4f084f5084a188433b86750b3a166c19b41d185520ba446285bd03a2193c0eb866509ea1d7c16b82f1061e205c8ee82e904c21a4c39541d18bd2178c2de82a909ea1094310930b278610041ff84c7097a0d541ab81d105ae0c249e491f10f9a048c0ed8260a7930bc416b82e90e9e0c4c40b91dd0e561cbc34984db0d22288429741d18e3e1d84900907d046e1a1417181d104c14f0e05f85bd05d20aa49e182f106264f1e40a881723ae47749e2d3b50e5d4f0e31084f50ec202fc17482a927820c5c40a881723ae477439784a909b6314c17a8128a783482c0678796a73f0bcc6165233861648ca6b8c23705c523169d788c50c4213d4212930b273e1674335859b23e23e143af82d705b20bc41848d7108020ffc25e835502461f340ea82609ae302fc6b881e304c24994342924e9ae30ba4154830f102e477440a91d7026e09649d9852f08ca1b746b8539f8c42109427a930b275e0ba41548671062e205c8ee82c1023204741da83b327660d6475a8401098e12f41e0812301764e7c16b826101d61a4c016872d277f136c510539f8e3e4e7c3b053bd818a04a26b8d33919ce35c49ddc10502494ee628b85130de14ede11b8260a6634cc439653b5895204a29d9c1d508764ec626f8122a73f48042be939f05ba06bc43b8260a73f15f490082e303c608dc11a80bb01721bc41ae802c918b4ebc31093b1273e16742cd866909ea4c2c19bc33705ae0b643a781df03c204dc12c932b098e0efc462433789ea4c2c38f87610232047490093a305ba06bc29786850d160cdc130927f02aa10ec92e835907594c2e194930aa763109433b53af8e3e0c2c10f81ab03be094c8f753ad822e0eca7f9c2531fe54e9e0258348a3cf479c0a840f781ee4e9c3b7922f1a522de411285932232151c2349225275713d43ac53a781ee1dbc91793a6a753059c85053a79a52343c2e7822522394e9605680e0a58701ac0bb50fd8f4e1f74070819d015a04fc0f140f78ede0ba41548317102e477491780f690bb1afc26f8123258602e405d8229046e08d413c86f1005a03ec1ae8fea81ef0d9c11282c1023a046476c900b1faa444c01980f7238e2e4c66f8c530b26059c88c885d214103de0718c6b19ea2ea47a2816701ee42843d6907502f242c487e855b05494e8e0ef93a184a60b8a9cec62f0a5d4df665c8c8f26fa16f41748c9f09b61cbc466878b27360c5a9c9c6df0a5d4df665c91c126fa327c64782e9273a4e4a9cfc4250ce94e769cb862306160ba49cd8317102e47747a28ca7193e06ac10f899f1346136c396869309be47fc05d8fb9086a11829cdc2bd16b94df665c876f191e32dc9178c1d051e205c8ee82e926f94db62ec936ca7330bcc8fc5397979a4e569c58c9ea7273074147881723ba3d14653881523ae0bd426d872d0d2649fc21880c5195e4e462768128a71f0bdc094538d902e47749bed1c7193d47066968d9319760ba48e0937d23ba3d1426f8d7ca7170ba44368883119a0b3c9c3c78b06294de60d785baa383364c696876923824de49bec81727114de62de8d2d05d247749bc872ea6f70aa418b51c19a5a0ba48e093872712205c8ee812326f616745d682bd21ce4df413187c780921f1a9bdd389102e47749bd825f046633e4159915122b61c0c8a5538985d24dca9bdc69305d24dea9c3cd2d05d20aa418b881723ba3d146be881523ae35a426d872d0d260b0493f8cf908620bcc9c2cd87270704142768126a3834e0c6c88d2d05d247042c28d691153173c20988a9238d47066c891c10b9e35a28e0d15523821c248db53839b2234b417482a9062e4e0640b91dd26ff35a48e3c5cf238d4df6349937b8e5a4de626d8d68a6ef01dc016537599aa057c02283b483e717ec0f9537385ee0c520f2c1e503c606ac112537184b64dbe09f81c4a6db02cc0e3536b80fa03829b4c7f110294d9e30b861d0a5d4d962128678a6c713c42005361843e055c9afc1ab03bd4d4e1aa848ca643186430f852e8c7b0c0431e4fb786063eda815c2ff2055107e1b4841e913f1c5c44f45438a864c82988c56126214bc602b92f0a263134489852bb80be4aea211c37f084549662aa8340a0cb0c0c8324fc38aea16827b0c30924b122d61c788b4829b00f40a648b386ea3f0a065c19101951c6e02b88b28e3300fc7b045b18e3616c2118c13504611a0e38c868290cf1c6443347e5826a1f923f1c1350fc5) (ReplayFast.packedGroup 6 0xd54851441da4d240f2073c0f726fa47040738755283a13d42128621083a4ffc4284a63856603146164851a84e048c99584c707824f7c9e5441d81ce47049be80f70eaa50749ff875526fa03dc07391c1283a188427a84250e3e10748f8875f05ae19e42ce859b21ce19847c2825f04b61a1409b94248cf319e433881d704b5107631084250c6e0d9c531865d0cd6166c86f90e121b205e42d590910ace1824451883710a246e420e90d707960e6486a4a6385d24e7c187881723ba188427a8425285e298c3b0877b280b0b5c12f825b0d2607549984a6386aa188427a842526161d3c2be940514c550be0548093076550b625e8122a7ff0af49ff542ba6722e72a14cfc505a607c29d5d2650022498a531c71f05c6480453181cb04b5298e0d78621084a298c83e93ab0a5d07ae870909103d60a1aa13c4df27953cbe2ec80b31e5d509612f852f28471acc26f91f4a843073c12d541f8bd2055c0f1541d85d20bdc2128621062a205c8ee941b861213d4985876104661c7c12f920104b61a4c2ab872d213e133c1df932b0245506618482330e3e097c171825b02ae073c09184df0d66147c36f829f05424f7603a817aa7530bd414781a1251220529bac6b304bd486690c85de8eab039c07b937d23821d5417b82e922821afc1858623282a0c5440c8785102e477440a880523ae13d49d4938b0b92337c15984df084a4dd29d4c2f705d20c5440c8785102e477440a880523ae10945ed82b32752137c9bad3dd17fe1a4c358872d26ea12a412d8129017e4f3241ac21f26c220d2a0bc4b90245505610f81ab241650462bf8f7ca80b08dc37853ff85662da23aac0e72382188c07b937d12be10948a0875527164ffa3aad1410dce13d41748c0505ee13b418a8815102e475c8ee8129017e100426384bd0ea9500e8ec8314a7ff08cc12f825b0aae28949e853ab8b3a19d25ffc26314cf3354232495f84662176185871f23dd1d564af933917fe118435893d681cf0ba407b937d2382500c3b780e727560bdc27a83150ebe205c16b91dd0eaa0894174911f04be096c34985570e5618e491291188eab13d43af830919ea0acc11290e684e703ec08f40e78ede1c7c13987570eaa15dca02885d01ce088c2fa93fe81cf1c7c3ab87550aee217411280e68b934ce46aa40e7a4020ba49cf8315102e477407382e3035e1724531c68504bd039e87382e906ce444c07387072241039e11b82dd0aee039c12b85b303bd2176174939f062a205c8ee8815100a298c5338cf526720acc6bc90e710ba088aa02c2730aee1d543ab85fb0ede1c7c11986df280a504411190e70bea44742e89413857a2ceaa08c23324020b8c0d782250b9315dc174836721ce097c07388cd0f160a3c15e8b4c81cf471c34988770e561cb42e484cf23ea14bc0ab854901cd501663582f5051e20543f89405181a068406281f4a80b0b8c0d793f902ae096a139c5fb0ede0ba4a02939f062a205440b91d70fe2477413991c7044a40cca034273a73e31ac67a82b3018a04948ae827303ed503e6358cf51b0603149dd540d977e4e2c629540799be314ca038b92a81706bc171540998d633d45d4940782ce0ac48485405861213d43ae5403a68e4702345cbdb0d163012a00c2dd1e454b9e19492e6a7ff447487385d105662f6a9fec2370d214fee3c3881a92b70bcc18a415392b6257c29740e7a07e439c878911902a601040c780e6a7f3298c533852ea7ef17445fa53f59aca4e2c60653f38e5e4fc69c388cca7df137c09181db04c54fb66c191c71ab94fae1df85ba906b06ac905821923fe077c09c80a100e2055441a91ef0a424f9611a802c8cbf47bc90082370a5d03de9be91c101ee074432f93e527d32f9c61d92731a1d4f9e0f8826f02494f965bc862317ce0aa49f1d3e31a1d42e636890b8a7c70c2c38f85d9016621b444188c11192067c16782d3100a1e9c3f582e3038a08cc66591410d7e09dc9e68183017e036a9e9c6852281197e8e0937d01ee07449e9865f0b7a0ba41548317102e1fa48ee872f099e136c6298bf5252a4f860568122a7b3048c9c9d31904c14c6e3498260a13f1b949c9465f8cbe1994917465f8cbe0c2c38f92010c460aa484f865d245d427e2de82e9062e205c3f491dd0e5e1cac26784db0d2628945fa8123015a4c640e38261033e08cc11a821504323ee496d929b2635197e311830b080e198c32f928d09720ba415482c1023a0bdc091830f213e1e2440e53d3a3824df407b81d127a6188421284f505520c5c40b91dd26724f6426f81232656131c1e093df88be0cfc05e53dd8b0a1c34349846508c20e649edc4c707f54f666aa886d17fd4f4e91784250616188438f93d90cd60b049e953d9855210948a0830b0c4213d4985871f208a16742cd93d72796137c0918f7d05ba06c479180bd0d0a01241304f7d842a3df410c53d784664f429eac57d0de11a2e082812688f31c7c23e84cd0afa1a2c23c86f0a7a70aa49e584df024604741da83b3067e408405e9263036208729e8c30b0e3e1b9436f8f22a79f012c1da4f23a4023c8c17153cd84520b7413b816504394e7e17a939ea7974ea49c583171aaa4f2640b91dd26714ea61748bdb17fe0bcc8fc9338a64b01c43cb509f815a037405f92d5042e02f496d93249efb01c47c945e396764e2c5c9433799aa))))) (q (q (q (ReplayFast.packedGroup 6 0x50ac854903c9fdb354467c8bad1ad202142cb840d09b63fb2a04cc4921562e1a3a6c115023d06763a6819d05f25024119825f04b61a4c2ab82e902be0c54024881702464774267872ca8131d340ce82f905d2502c9c58315102a474ca04540b85f20ba45ed93e7056621f2a04d05519bd501e1aa83fea7cf41545ed4d7da5b61232137c10f06ba12320cec74d04de1c9412080e7033a08cc12f825b0d26155c9f38d51182235f4a02c081024535f66be8d69108a232486853e78e3e13d48a086df28464f426bec4df1ad235f42ec80b3278f10349e2c32f07a90676137874d0e4a0904073819d1fb54d2616b82dd2691178e1ff92db043903e628580f5a47a1eb2002c0f9000a03d20cec2f705d20c5440d88190fba1e148a086bf27fe4f149c585e3033a34e29e2cb3b17de06760428597033a1c3409f869304c54f0e94192e08f374b843cd8126a74b205c18a538184b602e405d912d827a4f923a6c26f0e4a1d343a1912d0ed64e041198fbb04b612fc71981d502454e0617c82e9062a205c8ee881523a6475c0d5931324a602fc2fd938125b60874a028216a703205c8ee82e905f220548eb84ef024e03ec8e992e10d7e494c2fd9313017e4e048e38cf51a964ac46c15381a3a6337c9588d4b1ab946fe92991bf262544b6137821f0e9a44b47dd86f31c6544b610f87430e4a44b287ec21f0356086441a80bf0b7a4f123a6c2e90e4a0904073874d270235446c88d69115216545d64fed85d24d041588817103643f48ee8feca7031c94137874d268d4dce2068d4c8e9b1c9412080e704de06ac10f874d1aa235a420684db05d24dcc40b881b23ba1e9c39785bd175a078404293a48e9b1c7c1858623106a16f417b821f0c4648cc05f82e9278e0c52137c26f05d21d3417c8315102e47749e182e9277a1d36137874d05d231bc6c89381051d4ef617c93a9862a20548eb92d2a0bf133c9f04fdb98224e2c6b4426f84de08cc3a6825f0d260ba482f82f91fb60c5440b91dd0e5a136c62980c52769417e1748c6f1ad20a3c26d905ea6d31c8ca054f33a3ae1fc49f3828684df3ccca068f330e9a03149cf82e9062a20548eb931304dd172626f85c884df0ba418a881523ae1c5467c826f18214b4e27793bca25b1da49b44f33a73e1d341748f3318de30b489688c1119a4d3440f512d89de3f6c09480c118a6136c0db863705d21c54397872d0b861a4c12f83150452205414391d30ef2494c97088a525a53f6e17494029e670314174828f102e477440a91d7273e1d3439293b50e5e1cb434982630ed24ffc7ed90e703aa4ecc0918f33225a137c22683d11aa94cc603380968e9b4cc43a6823306121c7c17482f7062a205440b91d70fd2477412f82e304b61a4c0cf813f0e5a133c2548123015a070409480c5177d4dbe9b7826284df04940d0826f27514f8e15990e6a6631c7c3a6823306120bdc1748315102e477412f82e304b61a4c0e79330a78731ac8e38c528e9b4e7c3a6872504821d0c07382e9062a205c8ee8225084e1074a0491c7280d4da69ff90e68e9b18843a652f985ea07dc9b4828ea4bb0b8c12d815524b91d363a692f927860bdc119825f04b6155c18482e90e4a13d43b086df0d660c5426f88171036048c8ee87a7015a4cdca0d53df89ea1d7a97cc74d0e4a50623a6c74d25f24f0e062940ca5f31d349cf82e925f22f6c18a8c2d0342205c3f4936d19bd4be69cf82e925f20c529bed1fb0f814be697c881b0f4e0acca138123015a037420384f50ec24cac16b83c104b6012405e52f9a73e0ba418a881723ba4be45df886d18a54be69cf86bf102a42ac2f1426f84de0a1a3a6c74d273e0ba497c8a63061e13d440b876123ba0b5c12f86930e5a136c0628c52a5f30ba43a692f9273e0c5297cd39f05d2205440b91d723ba4ed43968693102a475c12f82d70ec2138c09451c1861e476409350d7a3ae40f4855834d19d942ae40287f102ce0ac4a14503d869a2e923a6c74d0e4a09043a180e7273e0ba418a88171036477481e8c2d18920acc99c90e718b6137c5a68123010a165c0ec81cd18a6103487e503d8e4a09043a180e720791d3639282410e86039c9cf82e90e9a0c5440a881723ae477481e8c2d2672316c855812701f60414631843109be047c244927f110e117a855c81723ba12a4276872d18c61a4c854c43124fd40f6062939f05d20c5440d87dd102e477440a91d70d7e4ed4396869304c604fc9ff903d16d2335c851c0850b2e067281ec25f04522054402827702ca205c8ee8815100a0ba438a825f04c608a40f58fc503aa4ec4a15475581ce4df409591c101ee1d527c2c30102511d569a3875527d1257e17787e926da343a3aac71f0eaa3eeca0c4755a68e1d52428c0cf25f120de11a91ee8eab1dbc6658b79044a0ad4873458d9f0249a4848412b81ce278407b937d238204ac2c693e90c4619e6119825f04b6155c9e8815f08fa0124a0b458d81ce04ac5f3937d23824fa45bc8ccb0c420ad49f1412b81ee4df48e0812b12be50621a6c0c506024e42095c0e701ee4df48e0812b0c420c2ca0a91408257332c5bc82b5084a30ec0628167083a4244095866b0cc24f0a095cb79056a1884855842509ea18dc853855d0b1a04ac2d590a90cca1d7c16b86788257277c4ed83670c1222744519305106e08bc0958d21069a) (q (ReplayFast.packedGroup 6 0xb9c0e38227033e3df295fc6e30afe4afa345c6bf06160bdc6068bf517b61a2c20982b30dc61b7406e80bf279a3c8c35687410aa6098295fc2f7257e02fc1138216a57f206c3d3881523ae04a406e84ed1b0649362098d5c8d173014276868aa1070c5c18a82b305ce2f6a79fc4e1024605ce05d80b9061620dc0d5920109c218cc27a91f5005a21447dc821d03b205cc534c7410b8e4b3a0fac0e7006250740a1c143279613849ae92a102461a9c35685bd0bd602b417b922f14e229d467c8c111ad24c8496882b305ce4d3c40a88171036475c40287e90f4e071c0fa82d3017e29a410b81650afe160413b82750da203ec2468d8694d3199c5344143828613843b1812319f202b417b82b3062e205440d91d70f4e18946b481f5017e2eb42c48d51084a0ffc1aa938494d32eb41ff8589264d171e0d993ea8b13103495f41f5824a04a406e80fb020a138c203840d1b0e35441aa81f5045b131c24441f5824a04a408284e31b0e0d541fd4143a82a364c67b8a6914da0c2c31182f305660c5c40a8817103620648eb88050fd21e9c3c281f5181e0b9c8a084f50d7e359c0598f3f017e030c06093cd05c6067c0e381c10b8e175c09f82610d262eac38681430b12061413b822d045e42127edc11d076a420c1d94f3f824a037407d8105080e10346c28d4f06aa20d69ed848883eb188c1858a6f14d6087c8f78835241608dc83e857f2281051e20984d71e7d00c601880e7282a051c0fa935d0d5a3f6c11192fb18d64f8c08e8259207e3b645a6924d03063f0c85052fb8062138409180e7282a051c0fa8fdb04464eaca144fdb8062039ca0a814703ea4d7435686a7254221ac2708123017617940ec81d306924ffc7ed92fb18b53f6e873811d04aa50a4171926500e6493c18684f50c5a1d6491283b11fb54bee7ea90f114c7112c8894565859207c20fac76d09c2048c056939f0aca088c97d941714c60acc6168bdb05ce068418a8815102e206c3f887e90f4e07d488d863b01b94bee18b88151036475c3d3878725f631ac5df8b4d18a6104c9b7c5d31fe94bee9cf84e1024602b412080c5069a049406e80db080e015420e93ab1f0e3d1c7b8838b01c600cc07887ad24920a643c8810702ce4bea86bc4e1024602b42de873326dd15963b693ff09c2048c05d80b9062e205440d88190f4e1e1c3c285650232089486b8c6b18a62d3420984f50b263fd432285bd0bf61d0434982590e1a077c35f82d90ec1435e9cf91d70fe202b4062834d0252037427191f5281e1ccc12c81df033e0b6409d81af03ea4b3c2fd87610d7e1b8c86b540f8e8217942f681db04c204f416b8237046a14bc016940f082618b46ae86e30ec1503ea0783610dc612322b2c31710361e9c3c384e1024602b4a138c6b18a6104c06e8c6b18a6104c1128a031f9a43642c98ff521ba16f42b2874121b64354357844b18b5509e18b881b0f4e20548eb939f018a049406d8f3381f6261e03e811e833b1afc3b040b1877e189c2dd4031828e4e7c073824119ee29a45368c6d1b1e1dbc1598317102a206c8eb87a7033a031409280fd0202359c20980dd01be00c405888b0833b08947ea4147a73e039c0a384e102463ccca13935d25421a9c35685e1033a16f40568987056626e44da8c2d17b614bc94a87e723ae0d348f886e319d9261e2de80ad130e4eac1109428930f4e7c6168983130e2efc29782e7269e205440b88050fd2071c16991f10d7e1b8c13c810518c550a60628f8ca84f4e7c3b1819d99f231bc60882b303393cce0a384e1024602b42f580bb25421d043b186af0d5a33e46378d6906920acc0628317102a206c8eb87a7069a037406d8d87080e103403e8d510d9f0d541d6419d85ce06849a7881523ae031479984b30251051e67b82b318da0c5c40d87dd102a1fc48eb8a6d14d218dc9cf819d1756031409281f103ee42ac07e8101034e069436786c50c1222743bb93050106051c0ca47358e6a47d49675425a3ea1cfaa11d1411efa15fc10a541da68e364aa0dc6bf22814f8e9f18c2ca82f0acc67a53c1843e4f02a0ac71f0e3a364a9efc62127bd50366c98c6d1ec20bd46c28315102a502e8eb834ca8131d8c91753cba45e364a449c893247a18220cecbab02ce31b2073c0e7033a0aa417482f90626205c8ee881523a6475c16090551ff64ce46768ce726b313c42189358a66f4b4c61650fd902a40f68e990548b934b4c5a640e78e4a0904073819d05520ba42e4876f062e205c8ee8fdb044a48bc9bf8d909fb7169c88c811d1db2444c1c78d4d0b262e1a2e4c7250482039c0ce85c9207a3f6c31282a9062e206c3d382c109ea4f2c26f812321fa02b423c840507f602fc99b503d833a0aa4392824101ce172418b881b0f4e205c8ee82c1284e0884091811d015a43f481e93b51aa21da45d680851db14ed627a8621265540f6203903d01b943f626383c1017a4f2c7f6c04b08bd172616082a905d217240d5862505ee0c4c40a881723ae47747f6871f061643f22e4c2a9062e206c3d3881723ba205431b82c10b9240f699c8a03207a02140628c5318b6103426f92f9a7c2038281ec0c51891280e0628b4c8b93475c9cf82e9276a1cbc396853b0d2640f42e48c491406335c5028d392812059c2e186950d9e203497c45c9810a036c06f80ad081a1724091503d969a) (ReplayFast.packedGroup 6 0x3b240428d030eaa1d0c36590d30dde10941aa83b30caa4d1627888349d874f9c018866f0cd61da40e88d03010a3b0a7f9cff303aa4d12a0ed1c71a1d50660188b78a82f055c2a4825ca827391c749818f1c051d6e2d090bd0ae21d6a0cec5fb0339503e27683051a960414941540586024daa754c3031ff504ae018812b1d52491611981cb84b607540e592449eaf05ec2bf8f4f822e0a82754cc3b018a2de46658179258605dc934857500ea3aa408290831a413aa67548f4f03263d5a095c031187603140958ccb04660a7c35f8f690062506469653ff810a340a095c03116f230ec112816700624f9c12094050e8604ac9ff8d02a81b42bc764818d205950163b482b5215d4ffe15a8597215e19ac853538581764e129f3c0311a551d2635f8748a3ab06ac109920b017e17ec8ea9312a7c71b2c7b480bf0c4a08629edd36b1b1d4f2e10c82130af6187e0358f928c334cdc30c861f26424e96390865ea70b02e49f2825aa6e33cb476980d31f0d4dae30292d323ab475492941f5861607d29b0c5bd0c8d4cde2f49360912702ec0ee45dd912617720a6c4f106121b9c0a650f186124f7a761cec31d8d42364508488a10749f483a817700ea1232761cec307123b127e0cebd030a3c2a531c23504b526e616e82609287136c2d6c2e90e590b263738760829b18843b040e7a0aa2da2018c0e709c2048c056803105f21d0c120814d059216b415482c10232047418b8815102e20648eb91d30fd21e149f382e714c61a4c12c86a713721db411392a1201640fc7ea8ed90b7a0154097803d01c6071c07881a30f5a1dc44a189b71f822992531c4e1024602b43a1935d0e821db42de86650c964c640e38261033e0b5c10c80bf262516b60a6803105f216b418a82e728260c5a2d6c2c9029a039c270812300621d0c2d686ad14c608cc040c08104b5298e07380310e86053416485ad0d4e205c3f4881523a6475c2708123015a0be49f382e713721db495085bd038a071c09f819f04b60b5c9899253017e17ec1138218937320548e991d705f213bc98992e124a6049c05f85fb01f61afc8e98ffb0d9626e44da8ced25620d7c9688a688b5b1384091825f04c64d743a082d705ba01243b686650c96498c10c42c980620be416482a905824daa164c14d01ce138409180ad00620be43a182c9102a205c2d691d70fd21db44c092a114c616f4119937085930be418a908305920b9c5df8981018a3da43e086bf0d921fd4602908583e2044484245ad8c6e053407384e1024602b401882f9102a205c8eb91d30fd2260453182e70466096c09f81c5038204cc0d085ad130a4b8492986c70d82183444e8c530bae4c12531c03105f24cda4c0d2d3177d053607384e1024600c417c87430176053415482c1062e20548e993370f961db4435935d25421ab40ec834922263f54878844b20aa339a3e5c1ab0bd6087c3a085c984b2077a0a6c0e709c2048c05d81b700621d0c12086790d261abc35683490b9226043b692a103b2076c7ea90e721e240fc15e814d0f96488c531800493031c747dd85eb043e4a849ff8317248e3f3486a88150f16474c82a871719ce337c26b8445079213bc25b45c981ce00c42e484e102461d0c3b692a103b2076c873825b04664ffa2e4c0e709c2048c05d803105f217ac95087410d261abc3568349270a08cc12d81d513020c5418b82c90b921f043e187f511b20be47fd82bd169a280c5d292e103e20444846508582ca0a8a2e4c2f90b91260617c881523ae474c4c085c9857a17224c0d2471f9a435418e853d007e4b8436386c109de4b4c98992530186030409389810b56038c842538580620be49ff936ba66e4d0e40a8316a66f475c81e9336a64f508417152bf8d7e3da279fc6bf25c1050e79880d31f19039e01880e71e7e303c0a192bea5f74dac08f52bf981e0b9c17c87430ed20c5440a91d3257e0b0482a8cf6a57f0be41738315102a474c40b87e920aa33dc119825b027e07040cf81a118da0c1c1718bab057a391a1e3c0db078e037a79fc0e700623cfc1608bab19ee1b2c9a0881523a64b8279fc0e700621d0c3b492bf1c8e439c18b881523a63cfc97093430d9633da95fc2bd17553cfe17c91d723a64b4c98992e124a631b405f86cb0bf606ac10f8cf7060e0862426ccd504c519e627082630246076c3a0447d8c5e11f20fac62f0c52197a0a1c0b31acd00c60739415006208cc160825f04b6155c0a18fbb03ea1384a0241f58466505418382e31f760b0412d825f0aae364c53793d1053e082c33c4143806208cc160825b01ce50540a184e1024602b417b81f5254216f40ed884d05c60c246378c110d174a5417387e9274907d6073803102860bdc2708123015a08cc160935104b604fc12f8693282a07d463780c50d16304417381a1062a4c340e0468b89c2048c05681d51ad210ec5d682bd248e0c5c86a881b079647ea0fac2330582096c270812300920c241719421014602f20a1c2c10466364ca0c8c0f05ce5032018c0e70062050c0fa868b25423cfc67c8d9105660c5c40d8787257d0d8e318802d10a20d8a95fc5bd1ad2104c7fa8bac9e7f1a2c91780308d1707d417b84e1024602b40738031028650543b6830b24023cfc319914109ea47d48418815102e206c8eb88050fd21e9c95f8a690d1616f42708123015a))) (q (ReplayFast.packedGroup 6 0x83e27092a1041b076409141fd8af618d20fbd09103de43820cdc4f50ebe1d74313909e833318b4967419589de0c14119829f02f21afc07d93c2825700c4095819503360c2c69684ef060e332c17882d727ce1b2c82a8f6911aa236405f87850f86049c07d81051a4213c40fb8199041e4b6c116840483ef2de4154821f1a523efc349869b04c234640ea93b0833304ac0ca830b006234b49f3830719961b2c7b482f10332343a0cdc12b032a07dc106830725b6083c0fe803119960c2c69682f105b60b5c9f3825f1a1e096c34984db050a34a43b585cf0336439a142cb7907fe109468180850ed20ad42cb8ee51f4e45420fbc19500624f9c09582f106160c1c6658d0f05ae096c12f869303ee34b40cc8f7084cf17ec92941999a5a13bc05f8199042d07de26d8d2d043e075c694876b0b9e45540cdc729269a23020cccd2d0bf618947b68d28832b00c45bc803102560a1461d83091996059c12093e70e863ff40ca80f71a060aa4062859703361f7c3c480df081a343a0cac03116f200c4095828527ce1d0c12087551a0630ec1848ccb02ce3ff406289df13b60bc416b825f1a1e096c349840d027e4cfc06f84af0f421e948eb87f10fb604940fb81f1032a066413682670aba069c2ca858f10ce2032142c12b00620f1c2b2828520ea332c3dc817700ea34b424687691a421b2c8ca901b08d646f22b2c3c702ca00c46968c3b02560bc416b93e700620314969825f0f7a1f04687869323ba1fd426d85650e591efe9588d208c831b247b443c782560f1c160830c8c33101c21293ff01c1110e1ab83fe878f00c45bc8619044a34b461d812b05e20b5c9f38715061a031427792d30f821efc3e28d0f04b61e9c42d84db03aa075c9d993b11a32110c32080fb0222348421584b7078e02146818425075a0d2c24b8472888701f499f80db078e0f341e784b722ea110c7ee4619806234b461d812b05e20b5c9f3830d018a4b4c160825f0f7a1f043498d0f04b647743d384db02ae2de430c94330c8201bca1885bd0e51190695f82a28c330b0403e811701b60a8c056868527621aca13fd07d03974fac297412b806204ac32081cb04fe186438f86331f76332c9e082a902ca06ac10c87271a420bf405f84ed020a04a43df8807283609ea30cc27f058200c469689dd13c204ac7d686190c8200c46968fad0af6332c13f81cb13c204ac0d5876b1f123d5c28b86ed0d96448a7d6c03119960bfc0e5909302553dc67d6931284ff04ac13f871f1f76072c09581ab0c823d6413fc641006227744f0812b04fe08cc0b88fbb1ee22de40ab9337282e1daca09427f806227744f0812b04fe186409581cb0062332c6968305212713bc0d58219017e04a47d6c7c311b2415213fc0311a5a13bc18281cb0c82278409581ab27ce34a413f82190af618ac7ab851702ae077c13e826284ff27744f080bf00e203340948fad0f79072e320812b0062087c100827f03960aa4018812b043e34a45bc864103fe08040b28d2d05820c142778ccb20aa1b2c2c988d520561f6c4038693032e4f3409f8260839700c4095821f0c8208040e5827f8e3e1c9c6908fbb04fe332a393c4f30ede4a3213fc2fd0e3e05942768105024e1efc40391410d7e09fc114924083974914018812b1a5a19040ff820119960c145bc82b520aa1b2c46a8807279a072a320c031025647f4095821f268e00c4095821f1a522de484982a903564f9c69682c11996497410e85fb24a6234c46a88d723ba1e143c386cb0b263efc32087272839497669680bf24ba1b2c6655093806204ac84991fda41618cc0e88d2ca3ab0c14277928324a5424e8ea9093025648bc01885fb0256087c6948b791a5a494c46b878723fa104c68751d58062424c09581ab043a02fc8ea8ccb04660a7c35f922f24bb3da469651d5825606ac10e80312126087c9f3922f05fa02fc69489dd13c234b498987bd019a033c7d6d1dd285e343c34984db1f59424e095821f0edd3ff604294449f131c8c2d993a29ee33eec39087230a5d3d66319941122813d5e9d2923a84e70db477841d1860a47520bcc233053904ae01881791eb200c461d8179025650640e890a102ce0b0466541d1806204ac0bc8c3b28324f9c3b4876f03a2340c042811d0582332c108c1671d7d050e0a18ed882f304ac018827302eb30ec4ee89e116f23d5c0bc8233018a097c9b4825b02ae084403a8175263e0a82108c17b0aea50fc1088f8882f330ec5bc817924d215d40628f8884e700c4095827319960426119829d13c22de408b9439021a042492e4273806230ec0958b7902ce03147b88fc9212601bc03382731ff9424e702900324ca0b8c0ee93b104ae346421d909d089a424aa22c7551a05510e25c84bd08095106334865107fd3e267558f891f0150fe6ce8e1d032638a27abd2c300d608cc7ab543d8d660972a1dc4cb08093e260c98f88a87350e470e421184220342a1cce05030e3672a1bd0bd0b4250d62b88760a8673dc475581871f0150c6801926503c150be131825f02aa4f92a15c6cb1ed150a60b382b52121509e1aa8ec389e20fea095c03102563b0c7acc2c11eb1434e35982609eb330ec3dc817724d2332c03a90831a421b4406281051eb13b0e09582c11d853f067e08ec89d8704ac9f380310482506461d82251996059c08e81191d86) (q (ReplayFast.packedGroup 6 0x1d0c07b8ffd1a063b4c2518597093a346476a8d2109be10c427992ab0dc63c4203fcb791a56277c4ed8ed91ffa01fc04186cb1ed2402c7ea80c101fa22c2393c5fb017e085a133d267042d06e69f380310372051c0848be7060e08cc6b88f3304b63b042fb8d0f00923cba0dcd3e71f723efc7d38147021200c45f38ccb0372098c09f82670c663ffa133cd290ba20bbc69682670fcd06e6084803117ce34a42e882ef199608d416e82290e2a051c120869304ae3f1c3a187551a0610643198ccb05fa1c9c10c82151a4202fc0388105024a04547f487bd0f821fe43d381b901b93f1e696872b04ce2302404c80911753efe7df8fa7028e3f747e34fff85ba508a7eec2dd0c46508a7e4c57f0de13f1e0188d2d19963efc16e8fa727c6051a7dfd3e71f733ee40a3810904be3ccc9e98f710d653ee60a38fa7021200c45f38ccb1a5a0bbc13388c11e8a3dc468c4fad90fa1d1a7d3c14705ae0c2c0188d2b02122f9c12f86931a5a332c82a88d323ba43446874f919ffe1ef27c4c13b0272085246ac85111a93dce1df882c837f437c81781bf1e553dc604093b09d83096c799815e8fcf0bbc3f388c1038a417c39745f18aa617c26b8c72325b1257e31586310a5d099e8e982670e2e0bf48eb91d3262609c405f8287033e086246ac21725aa05bc016427185fe13bc9708271024d216e3908d708fef012413147f38432084c2bd8f9283e3501c68141479d8213840848147048200c41608c3b17ce276c4ef8ccb16f2088409181a105f6059c05680c503e21fcc3fb87c30f124b4c092812901b60374696810101fa12c40418407083a027c4588fc8901b1a543b945a98d0a16a435947f5905e11c216ac4390999051e42d82d511aa1fd43b1880d006234a40a38031018a1384357874121ae1fb43c48f711a1d051e01887f510b60b5446a8763101a34a406283011a32051c68747f590b620340d087f491070b9c18a47f5860200c469680c525a63da43e086bf0d961b243fa8ccb210a34820a3c5d3028d07ce0b281f285ab220c42d82d50062257c69441478166051a441c2d511aa220c018922a9107216c40681a1110600c46874f7181664cd27b6c40107fe0efc7e34f579442289401640819e660202758c657114119c618086708f3713bc18291d723a61e6a46ac8d51d824a844359227006234646948c3b060203142de80ad028e343a46acec12542138475893df05ae23540914ec180623b02799c25b0aae097a4afc301018a04245f38d2b03421d0c120875512be340c3d187bd0832049479980de9d8334ac08493e89d633ac416a80311d813b1e35f84909d8330ec0848be7254216f468780b303420c0c06292d30f7a1f043f487a70fea071406d81f103062de2758c0311a593abe420835107a612d4227498185de071c93b873085ab042442d830113023abc0d0803104be34ac69682290e2a0bbc16a92d29d5f1a4c757498197ce303c60882e9112647644c04eaf821200c46958c3b17ce06843ef8d0e85ab1f0c16a48d5a632096a307c60f01b5224e17c831490cf06840e0485b806230ea406c10900622f9a403c5910c8d1f7e17790d124ee4db23edc57d0dd911d6368842b092e041423a47bf8afe1bb23d2c2331ec119e67b9808c8ce34f6c6c9465f831e426a2cac54f0a9219c22c7cec11d5e063c763458d899212fc22f44698ade50d21e3c3d7096a114a107c6d1085607d62768f908333189c0cc4109806204220b9c1732072400476a417388d2062c0c8901c8257101c1d5410982e62de4084812b03ea087c6948593041e0764913420f8582332c154812b0e3a1384091874103aa09541e391ee83eb0b0466581ab16f227744f082a90e3a07d4694859309c20554091820f0bda17940ed83c7106e163c32f8fb90c5e1db21e3c2d7061609846968693050b13bc815420f835616541e3830b0ed907d627087ca82e704ac0b982250bd630ec08482c1050a332a0b9c12b16f230ec0b98d290b26343c0fa84130b7a138409180ad018a03743d588af0c8d07d60b98d2916f230ec08482c11996059c17d812b1a1e104c27081230e8202b412c80c503be03740cf92890f4105ce61d81090582332c2c6812a821304240958173046607d20b9c12b02121c7433c821f09c2083c09181730ed919e60188ccb025604241128c3b0b1b17ac142d2a10ec609f6062942b1a5907d6270812303aa096a084c10902561c747dd81f484f7043484541f5825619e40188b790256042413d89dd13c21c7441b81ab0d4e1ab427081550b1a048c7dc85eb04fa07d4142427b821204ac16b830b060e00c4270825f13c227745bc8ccb1a5a096c35386ad0b924a8415a86cb0eda3da49709321017e235410b880702ca4b6c534827b0afe03ec08287be8b1b048c993817585ba095c0ef41098b1a00c45bc8c3b02ea0424a148cca8b1b0bc416c82d702561634184803109c2097c4f089dd187634b4687812304b61a9c35680c525a602b40ed87c10f864a843d388d90eda03749298407081a17ec33a8d030b3609fa2c6c03116f2332c61d8167056a03142c645c983b6048a2cac71d2745163e38e84e126ba4a8412a92bd0245159676c90a1030640fa234ceb1030a3afa1e3c5c90e7505560aa8892850b06ac9058285078e07448308d90878f42f4234815703bd0a160e882b519f1) (ReplayFast.packedGroup 6 0x343c20989dd13c206ac2f685e50e3a0c1c171823b0a5e05c489188a7914e3fd2395d1210e5646ac17c82e5062a206c3c3936b18a622a62098ff48ce3026c33881e714c222a417c82e5062a205440b91d723a647746c7922b1a96418492e4d4b9a9613648e393ed26b235526c7c2f905ca0c5440a91d323ae06ac0db8d8f1756359c15b84131f4e494c06085fd23a6494c2fd91d71f4e02fc970830703ce3c441a984cb028e1b246c24f11a3a6494c97091d71f4e13bc09387170f36450c1148427050e0d9c3bc88390f3244dc1aa8d8508da452a6c7c2f905ca0c5440b91dd102a475c26c91c71aaa13bc093915509be3f5407d816f024602e480b8f569153079c5308b791a560bb46878593115129866948a6114ca363c17c82e5062a205440b91d323ba4b8492985631aca136c397872d0baa170c34c887e8ce319c4176912123560be418a881723ba471c78851aba80a30ea890d3a91a514186277812725c23e9c92980fb0d7e02fc2fd905fa572051a7eac4df0176048a788d40518a51caea028b4c837b0c0c969409b8062476417c8227037a2f347198883102a474c3958cb909c24d74950809b1ff632ba395c031272d06f68ec822705f200c41728e33062a20548e981bd09c24d7495091ab207e1cac0a08ffb27e91cae7fd809b174906f617282f9062a205c113871700624f8c0de8c0f1e2247b2126c30720bd09165d48141181906f61268bab028240fc8da9061104a06f48908fd5048a1fe2126d1dd0ba246d4395824d1fa9476601891d9191d4fde34d8ca6a7eb301404dc54f013547660188b79044e34a45f38141236a16f42e892a11a5546ae41291ab0e75026e8ec809aa7d307bc85053e7996e33d487ec2e521fa468a0d1c2e504a102be0d180af038d4f8e9fa8d8ea7b702fc0a353d789e24d6a9e9c2e505ce2f329d4c2f9006232dc63582e527514f361728314a7870ba439746718ce231b29e0c04b24c54ece7698ed506ee3b3a9d2c4df10594e7621c80eb05be1332862c57d21894e0e35f870ea6db10ac99fc32f089d1cc61768730a3b320b41df85f2828f13c40a393629e233c442e793f69e233c4460647e7a3b21f9a99bc5550d714c9e2a985ee918b04fc462531f804a007c0685313861213d495e86270ec1180e30185870c894b6636884970e1d4b562f285ed213d4afe34f8d7a910b0bec44246898d121ad295ec4f50a5e427c3168760a51b1b9c955468f8d1e10e411f528981f6411a941d283191e0acc63f528385720abc665527784760a7a933c22b049d497680d8d84a0d312e48344fad85f23eb2798ced91e6203648835245865e0e4280ed1d723a64072915ccdf19ea471c67b51fd85ca468a8fbc3550765400611582ab200146fe35f848ca3470be415c8312a32b20548e98ffaa247475c8e98fa724a602fc89151758f520c5a8aac2f909de476c18a80bf102a475c8e9812725c2494c07d86bf0bf64812891c5fb0439437e2de86930e81435e34286ec85930c2416450d18dfe191a849c4ef060a475c8e981271ff64b843658106a11b15cc2974fe1892e3f82845c68525921bb2842c54d02c141c6319923283f307e483850619e621af481f505fa3ae474c3cd82dd20391eee3dd8868a0af0444823c4f12555407618291be9eb306ac7ac501b85fa4e0a7accf590c66482a805c19122a1018e026806284f304142768279208e049a800c30f23ee093a7ffc5490d693ff67fe8c7f056e332a7fec2ad0562323a46bc1e103be18660248fb4892b012412d42858d5e3fa47e341f18c524e720a3c40506aa109a084c2e7038d01fe2da8404806301fc913803113ba2784270814702122de42f1828503e2089c24a811d0eda0c2c8a086330c321d0498c8fff04c1186612c86ad0e664894534857f02e512562708081092a3fa43a04495846e0b7416b86ad0eda257ca1141f1850a00c4084807f244e178c6658b79015a1c940a3922b1a5a1b2ca0786251ed24b8469080bf11ae1e9c68785890c3207c2142c031021201fc91385e319962de40a3935d0d26125415a8d290b2648bc1428d2c8bc708cc1608080892b00c403f92a126ba1a9c4f089dd25a21ab40a39321244e178c08e8ccb05fa042403f8d0f10d62de40568147245e34b43658495017e3ff493144959a1e3464800866707fe110c2be835f1a060d0424a8d20a0032de4133842527fe3b622f1c03100fe4d74084922725421a9c4f089dd25a21ab40a39321010208d466582fd0212006c6878b79015a27744f08147245e34b42f180bf253621447fed31300961f0479787a70b12340a2f1c2dd05ae178c33387f29fd34c64131401b8036004405e4fdd89de0c140934fc78d5e13743a04fbf860a4d327dcc04320ad3e9e18293129e5f10942cd8357075d3b26760804504b50cde03a821c83730cdc231419583123b2203fc14703720c1c119807f058200c44f089dd1e663cbc14f819527ae34b2797c233060e35c40b881f910b614ba788c5d91ac922c61ad83b28fcf0bcc18741bb83761caa3aac54d0a92098a0dcc07f0212089c018814700fe2de4695810917ce09040dc87430eaa340c2cb922f0cde19943358d0f0bb210348d141b98062332c695810917ce34b482a88d323ba21b468740f786aa020e278908c80ff06e416081b9048200c408c811d1a56332c5bc807f0ed2)))) (q (q (ReplayFast.packedGroup 6 0x2ac625d90170232047424590d30a260d942ce86750f63467c1da42fb89d20bdc9974277a2123b4c1bd90f48073188427a87610e3e480405f81b90ec600e4335866f261608840fd885b05c608d4428827715623f143d882fb05ce13a48ed4ab1812a07aa13bd215017e056689b92eb05fa2b545e8815919890846179827683d73cb41f783b2814f4c3c094404f86024baa01cc62109ea1d840dc804f04520b7411b80a70072508c31084f52756048c25e8f2d06864cc43b19215275605fc35f80bf0c4213d408f80fb00de42fc054840704223f140f582fb2456150e17b888285f70af459b41eb83d62ac49548f2b188602cc5db41eb85ea150c18b82e71c3607ac40a42118ec64854281886f23ae436c10882fb14060ad45a242fba42a44da108c763226e280c17d8124807306e402782dd046e029c114862109ea1d843b182a9023a04641298255264a08549d58123097a00e479682111f8942ae20b841118853f1625284a11a013cb6212942727aa0fea2a1c2f5166e0c5c40a8817215647745ee933917ad14562748f98842302fc3d841b588222e0201cd215017e00e489b8aaf186a2ed40acc41101664b1a01cc6bf017e4eac90a8123097612f401c840707ca140c244886f10f620143c583171406056417d8fc4807348541fd857d0de2509c1a18039226e2a645e88bdf04222cca01cc1b514063f3c79680391f9e3b4c84c90ff21da443c81b81670702150a0dac1a105ea0c5c1738e252175029e31080130022508c068404f8c4213d43b0871f240206e43b182e320c2029c08e8119009e06d40679263024612ec075802d0a56148496f86f0836b145429281b4809f1d8c31084f50ec24184154871f05c6082405380bf03721d0c31b8241002200bc06881e7009e101c21283e50cd2485495b8049024612ec24480f924ba400297fc87b25a71e2c18b52b7a42a090495b80f8a57f128454f4b37966a128c59b52b7855249743ad84a516e1497618b922b903a211c8ec521589aa134c2688d58a3b313a4280404f8c4213d43b081b90ec6013c024826125fe1a1435985492089013e0f3802f0032188427a876120c20aa438f82e30e8618dc1208123097a133c1fd857d009e500436e80f90f6240028dac49b151546ae17b812922ab475c9a1500189d21f3c17e812923ae21bc280849b15da104468647cf893633223d8c317102a475c8aa415996c22ddc27682fd256d03e68038fcf221a038c07c80f0809f05641308555009d06e631084f50e3e08cc18482e324021d8436f86e5236a4ec426f91f50f6206e49b4900083734ec40dc801b235506e627a871f09be47d418482330c421d8490084c7077e427c35881b88f6308cc17180a324021ec4160829d092a01bc3e751b58c4213d418487610ec646d228ac1b50a2a434a8dac23305824182869c15f21a546ae31084f506121d84372814d080a10042128364a2ab13a49c7513789d20bdc95b512188be42e6263840484230214108506184be1a1480bcf3326e940069d884df039e47d413086b10a5d3ff642385029f070b9c1748aa69ebb126c2528b849e9b13942384f47976a0bbc61f4f1196fa0bbc5994eab85d22cf26c8cb7d16ea42e45bb4b5d96ea3d145be4a03984a333c56a8cc524e62f420f4c30103d121f620588068ce30be443e8ffa84f314ac28c86b8811f4d7404792a084eb13747d0873c83d3475c4028287024a07a413a409b8062026a11fc7b920661d6204dc09b04f20c24941830b047d09e650182791ffa364404d42799406026c38f922f09ea08943ae867105161ec48738f8d057609e2501c09b16f22d745018b6905563646917823f844a08fa501cb5d16f20b947d58ba509da48bc50191da821b04340b782a285030b8c14082129b1f3d1c7a68f5d1f0e3aac071803d00aa03cc9248791011a0d9c1c28ff11f05352e270942494c335cc90a88b49157155c35a48a991524afc65c48a98d3a4fda453c4df25b91ec610482968c034c7c300852e8ef3137c22f4671a1421de4873811d0aca3b64338818b22311de60c08189207e19c488c475b823a05ca395c085276519c62a6875a8c03493c01380d084f3031460e4251828240ba11fc2c321cd0836346823e835308ac0a2c2fd04f1039e0a08b78813700c404d8cbb175a364469682e505ee0adc187881b0f0e039c6b48413254216f47fa40e7813634b417b8d91175a00c465d82b705ca0c3c40b91dd26fe364a04dc031013632dc5ae80e7193e104c95085bd191e0af47fa93fb062d039e01883051972323c174938d0629026e04d81b70e2e19c4270935d25421a4c2de872b03ce229c17c82e5062a205440b881b23ae474c40087871156083427781271f4e4b8492980c10bfa180407382b7115208ac80080fd0daa0a1c128812f007a05143bc81a90a221ec41908323144603cc26b87fc91534a842de88a919bd039e04d867109c24a842de872b114e0be41728315102a08348e980e6841b0be41728315102a06ac183820d203922ae04d8671254216f439588a705f20b9418a881523a6475c0d585ed0bca1c7401884ef024e3e9c970925301f602fc35f85fb27ce0c1c90282e302e208ec9fc48a7a54216f45bc8d291a1e0c142778413115617ec5308ccb114e503c69084ef060a475c8e981271f4e4b8407d80bf0d7e417a530d2a10b7a) (q (ReplayFast.packedGroup 6 0x1aa41a283b30cba166c9d7860081f3188438f87430c6e100c4168445084a19a493193ab005e01240f39141264a11e407c47cf8f9e13a417e812923ae21bc2808ab189aa134c689447982e63d72222c4f504a60fea201c4c72782117a129c4f507de11e499540398c4213d401c84030cde100425e83ff0cd64b9c0dc876302462ac40e681d501761114129825b270a0b5c1b09000888b0f0490a84f50e3e046408e8f2b1ff2400416b82f104c21a4c6c884e91d5a3f142228eb51e31364615492151f9e13a427f88730f0a3644999859721b140063b0885b27a93fe61ac83b50bd20d2416b855504c13f3e2228f5989d213fa795c3c10e3e0d8495c874f0bd12ac61ff92db09ea10041e083bf242a02f4110801700920c2c8a0821d0d7e0b74830826105521a4c7ed8ab11d5a3f1418b84e905ee207475a88471e33140420884171a792ac627484ff116f22dc4394609862e22dc40c45e9a4024f9417144f79f0e3cac7e7910d1da6426487f803302f9111643d841d8f164dea201c4030ec6188401c9215037213dc919841d0bd2101c2128fc509d20bdc17d850110f61e2c22286091f3125de42385008bd3094c310923309ea4854973840107fe12f41e08ead024602ec2f486751e32047c03b802d021625dc800849b200525de90a82f709d2094c07d8077024e2ac401691d71eb2042c40a8ff309362e9a20ec0390c4213dc2018763242a06e4154811d12ee48cc90a83ff083a3ab47fc849b1f8a0d548009003818a30e27fccead05524854700c2f709d20c5c40a881d23ae211c09485011c020314208843b25ca05cc5a44f2da3d60c5a756ca0306aa389625084a515f1380606b8411018a3b34756844b189d280e24d84a1162113de27a8621007206e427b9141042e15fc96d8e011f2513de201876309ea188401c921509ee280c20384251f8a13a417b85011f3221ec173878b1fe62cda501c401097a0f040919003017913de3b192150552047427b8977880e109492e8fc489ef13d4310876308020ffc25e83c1024602f4025802f09ee3f1424d84a106aa345a27bd215062e205440b881d23ae477442391d9140613dc9c7850500b6031406b80c10822105c7668ead12ee3fe2501c4a1160a2a7c4368b16880700e43108a03246606dc3b181b90e8618dc1208f2d20ea101c33186690a0621bc90a84028c130ba47f98b50888b0a3c7f980c5151d100e86d8fcf1c4a443488591090b5614cc2ae8609113a100c92487c90bbe00148079037087643b41e4844509d21ff283ac621246613d490a840107fe107425e81230bd219d497290ed21fe44347c3909920ea442c1e581ef186917a62f481db253e3fa283ad0db221a3e1c84c81ef0d6e0ba4803cb51056230ba796c6210e8618dc08c811d1e5a198c33480f49e5b1d0c20e811d1f9e3b4c0198f2c940713d4310803903721d8c501830b2282085c10c82dd20c24b6c3cb8e01880a006ca164a03a0ea101c33486630c4206e43a18637200e140c43d878b10de475c3b18621242a467c50190db1f9e4434884877b056a157493e84e905fa406c84c8e01024d467e17b86b711060ba47f98b3ca00f090408c811d01eb401c7e78ed3221a442c88480e3006615742d580f101ea182283ac4f50c4200e40dc876308020ffc25e83c1024602f48018267005e1d0c31b824120ea3cb286cc7130e221a4c35f826121770b5c3b05003892a1fdc94b854f0a9219d2796c1191f0e426407c81ef2219310e28f85130d65094e09b813d1e5905fe25e83fa80731d8c90a8039017e06e431084f502fe19bc10f8c43200640047e2825306aa20d405450038ec6485405f84e905ee0bec09491d7102a0c541748ff3151e10445cb4ff3857a0c5a7acc2d705e2097c3498eb585d24fc42d64c43807205fc10f81b90ec6485405f81d2906b01bc033811e8d23165c38942538cde188427a811904a60d8441a4253843e19bc332862109ea400c93280a91d6a4faca0f812306be094c7f982590c0212ec3a7869082ff00e40dc817f06163d62558c71f24021d8483082dd046a0554016417f8ec6485405f81b902fe101c2128ab103a7074c975417fa17605fc3a782f10ec6485405f81b90c4213d48cf83fb0152131c0378067023e310c86c519fa17600e40bf874f05e21d8c90a80bf037213d41f78073276a50c4091865d097613a409491d7102a1dec86cc2a902320c5c2459000a17705fc1788763242a467a0f5d10522021bfc86c417f89ea18849858763242a00e405f81b90ec242ec1fd80a9098e01bc0bf81eb09120bdc80041eb837202fc0e9d13706020bf4612417f89ea18843b181b900724c2c3b090bb07f6131c054806f097a048c0e9823705ba019c0bf92150e3e467c08f84892746094c32e81eb0eb63d728cfc0bf25d5434e20892c683a71d8438f82e303a6073c33a8261091211a43e650bba63e15f403990032862216c83e4f2d8a5a146ca1e4d919b222d82795d0ff1da60e048764159a6720ba48fc403980721d3c18582f105ae02fc0dc87630c4213d49d581231e5608840ac4f2ba42a101c21292eb15630bec7e24159897a12ec90a80bf07f601cc06880131562147c0ac836525d63f1424580fb242a0bec09291d7102a0c5444182e91f0610445fc4159a42a509c76082a902b2400418b8c43902a2ede8eb84e90251) (ReplayFast.packedGroup 6 0x50c47dd80cb0cea0fa41ef91f5130203a442840cb807219a42d2852106c63c445424073805e00e43b484e1024602b41fa85eb0e821ab405f8637058204643e58259286201cc1b98675080e2b5c06543738cd20dcc2468a85950a3f1450184351fd9429e853917306de462286cc13b03bd434e8538eeb21970db477950a786f60e1c8b0509b89a61344685509789a6134462740cba06e3b4c9639109019643d2843c4d509a22922449c2e9112507ae0f58253036941d62a985f6a09344dc573500f81f61232788c4391e211cde17a8882805f0fd40178407017e00e43b484e1024602b439b8ad79f8a2b5c7f6ca8901b92b5e0fd82fa95131e9c824881b01f60c5c154811e8e6f140c43a87a710de475c06e81fb04073e9c80741fb89a61344582402f87ea02fc01c8fed005e1cdc332866b0442080c0fd81ff0e3a138409182e30e8202b412b8445036a2b5c7e2811f01f6412406e84a1151141263d08cd3a3ae141256bc503258e21bc8918a908e6f00bc39b8fec8fef16942b9817e8e6f138409180810bc6498c9d582d705ba1fdc10a8f7d0e6615d433a402f9fda00bc3328221040607ec05ac71d09c20b8c12a8740805f3fb41fa8039005e19d439b8733016a3f1408c82c105523f3c091801327260b5c16e8215264a4b6c2468d77203a4d0a05ac3f51fda00bc33a873700720b0405f8ad6805f00e432e8cd302321384091874124c61ab494c8259005e0dcc2b98575091a280c21a80b499a702fc16084e115af048c0568a8595ae43fa21ac4170822128469a41b5886a06d45424af9a0e60d042aa826295af334c56b840915b22c3c80f8b0495af2b5c57c8af71606135c9664cd3a1a6105c6698d351a7e407e26892cca02713542688d1ca0070be475a4faf8da2404a1facfaf20060fd401c87690bd610940bf87410d5a407a814c4d309a2285a813c7410d5a0d2280fc34907593ebe801842507ea05fc7d74a398936128451c4d77893612846bb500387ea109480183b2a01f44dc57a500380720fd4212817f0cba166c00985c70ed2400600b80191ff34b3c3a0417f897205fa7aec4e726791ec600a8f5c87eb1ec4332835506ae0fd41f7832700723fb4270843d0e8200a49678a690b7606bc1104fed80721da2795c51725ed3c762f383488f630d541ab83f507de109401c83271e3a19d479587b09f9f13842f58fafa4c6048a795c0171e561da27aec04d192e0452795d2d109c21ccc11b93d89e3b0c9c32e843d002a1da421e84e10e8200a409192cf26f2498a21ec7691302138421e874093031da4379918a927b0d1400b852e925f17640d089808f9f100c49e87cf125d3c662a980089e2308d47d74ed18a264bba762c4d509a62c32009c013002203425aecf1116b927f625284a113f93afe99c8c4e9d7315441a04d178aa24e9a3e7c105039101b60368045012d1f3691a8126839313a40e481268e9b0114998458f8e3e08cc8434445888a1f343a681850322163a3e6c445032606242c7474d9d66062c80f4445888a1d340c0818d0b1d1d3685381831dbd11168249029030e3ae221ac41708122a1a201c403086a06140c88ec4886b3adc0c59026880741dc78081832195099e0ab85491372077a129c2532122426c0c98ebe84a7094c76a81891d95094e0c5818721b9074e08e82628373126c2508d1681eb154c13140b5a00a425c76890f30132060c05a40398ec618840dc8039276203d4332866f04ce3f5410f81cd03aa4ed49f584c704a60ffc27a871f09be47d493f845f0d261ac4354834508860d542979001027a0bc412d82a90806074c21a849b13a910d618b8eb5102a247c4c5940b14b1074e27481d309fe21ec3c5831711ee03144b8440389aa134c516425380724ec407a81b90cde099c10f82530f9d099e9d884df0c4213d4133874d0801099e9d884df0c42100c22240f985ce0ba44b140f58c4203e401c81b901ea099c21287cd086a131c4434d91a03630926c7c4d50b59298e80d8ad4910f137c9d88479a4fe117c3588568886b4ec405c8fd509ea1c7c26f91f5080a133423c843504b604dc78e9377023d1f360dc803901f203d431093b109be3dc423c874d898e3fb47aa447985ba0b5c27a871f105a4004202426789ea18849d8840107fe131c1e08267017a13d4310826709be4ec493f845f0d624b9444383450cea047c1aa835903b6298c08a426789be4ec4025849525ba0b5c16e900081eb00e427a862101f2137c9d881b90c6e090408c811d04ce109433186691b221d3407a81df05ba0b6413087610d621f342b4857d224103d63a1801b01ea45040bbc797042d03d60bb847901e91d3627a871f086220b41ee848884cf047408c84f50c421c7c26f91f5276210fc20083ff04ce131c1e092db24fe117c35886a904b2012c9728345017a19d4221907d02e624b447180c51b1d03e627a871f0072137c8fa93b1037203e4795882d099a10d43a68fd50f9e0c2c78c474d886a4a6c00d874c9e574ec427a871f09be47d42018fd50f9e0c2c41b8f19a40221423e7c83524c903e601c93b1017e02b426f81b90ec6188438f87430c6e09041548119023a03e41298407084a0f7c3318669105a4ebc93480f51b221f3c18b8173103647ec8da4d91a0e6096423242539faa04749d884df0c4213d41298445239a131c93f845f0d62))) (q (ReplayFast.packedGroup 6 0xc0c7ae472ba1ee0e1c1bd90e888eb13b423a462b85fa4eea2e3c62b0b8d187601a80988c2f0bac8bb443d89de4ad21fcc2eb22f90fd626a923087e7139c81184fe87c3220c75543599dd60dfc780434185de1cb214ac4d309a2284a133c13920dd094e8aa8fa6839b13141fe41758aaa0d22027c0c5009d03a627483052679032e4368a98816b03147c24073898a132c200402f80e619a433780cb016a198c32b8425005e00e407494430982221c57c8123023e1da4379874102ea508417181cd042e0a6c3bd41cd861a044414a825281d302d408f8073019600e41ee83e10cc61da4379898106c613848c780e9087902d6039866f0196198c86c86690cae1094203802f00720aa408c82c10ed20d8c27087410f9602d40919259035e02b40e684c104ce09de278848884cf099c7e28d771c4a479c7f6872b018a309ca078c4684cf140c43d878b04ed073612c832705264b3c1af8341168d01ce065802f007201cc32c8665043e0ffc8348327024607340ea8fcf023e07ac03b938483d704dc0bdc13d04b501ce13380cb005e00e4039811f06b2192c312861d0c2e43641fa83f311221da437987411ff21cd401084f102f63fbc0f543f38c2e187432583f287eb192c86c86170c3a0ecc1f9c3f307da0fe21acc3ff20d219d419380770246076c9c04073819600e416087690de60d8c2f584e10e821f2c86c867504b2187430b8359206643fc03984f106831d6c8f34267819600bc01c865107fe41a419385730cd6197486c865104ce09fc2928ff90ed1032e01c834107ea032a260c4c12171032e1a08039005e1e5c32580ca8f2f41a478a84610d5e1da21a0c3410072185c30e864b0ed213843a0900102461ab435380bd004a009c9b3435987660d541f983ed22150d061a083590f62198c3378797005e00e444a489b8f9a140244acaf90de61da408f84e10e8203ec09186a70036008c2f1811509e2463c20284c71eaa121c02486bf0f0211145a3928517451ec61a0802f00721ec483481230ed21ccc7f447cf8b0214ba3d8c02f06b21e5c1a0811f20d2048c1ff90bf00721da43a086ad0d4e1f3c3d88a03086a3e2a3e7c3ff064e13c49b18f6d0782005c05e47b187fe01dc85f80fb20d2048c0118039113604547d182f10392134c2688d531ab6419c68543598f2e00bc212834100720ed483481231a2e0ecc1aa8359023e1ec481387688f2f0d0401780390f2e194433483ff20d219743b4811f024601dc87a84f111291e5e328802f0cd20ffc2b9832720d219741a0859d221a072e09e81ca89f34d8c1b241cb85ba08dc0e544f78536121a1a0c341005e00e43b48fc70d5e198c325927f236a130420043418682189432580390ed213840918f1301690d06017803906821994335866f07fe41a4379876909ee1d0412c83270482048c81080ad044213e47e289fd1d5a2a24534843501c20d7c04c91e70322060c86144f9880635cc0da8099006a3be227bd06907fe110c1aa87410d4e1ab412a8259064e0b04810822114d23c8c51c82f108061f3c2688938868300bc01c834107fe1094331866907fe101c3b482a90232138416087410246096492c801b09ee3f1427c8797091a479c2748d7714061cac18b8815103a475c8e988470a0a41ec280846d09a2350227ccfc50eb62cda27bc2a90a0621ec3c58b470f2e123413b43418682198c32e8327005e00e43b4873309ee3ae483482c125b6048c98c875b036a3b4a27bc4431e390d06017803909ee13e433484070ed20fc4356834104b23b4e16092db168e05cc7e28b37966e380626984d1171d13e627b802f0cea41a42b980390ed24a643a044f7805e00e4212844306aa19d41cc8edd04b23c5c91584b909f204e451c84f689f30c9c3b48a69052613dc0dc8ead05260aa408c8e0109f2134c2689005220a11b46a944f79da6426481b818309ed48ae2128675005e00e420084bd0ed243d40914edd805e00e491584b91db948ae2128039080212f476ec7410ed13b6e76d836d1db947ee1c390d4a1ef43bc1b790f6a26744a41b7913284a7094c5a391e7a3ce2e0c2498b84a3cf127c24c8b9a97472e3424f8ba284ff14bc0d7827ea223429c76750cb917e336a767ceeb21963c0213bc6ef04ee444418b8cc30d963422766ced51d9a0db476751b5898e12f42304f1d876a3c7421d8017276e4b428cfc97711b1462e99d8500a047408c437518989ce41ea59bc06f166e448627382f905ce3e62886c0810245442e1fc8029087943fe39a87409f0f139c17c8f98968f085c8868ed321da44247c39099070e07bc0c58b46a1834bfc2814d73880608840da81e70132465c86091991df235cc29f91e68047008c00a80bca1eb19a420083ff077e0f042b990010179436609b90d887f343d43b443f189c21d02017c02f07f2185c30e83f10c4a192c01c8769263e43d64c084e106563fe27e7c0b50ed12b5e17c889e950b131426583fa87eb198c06543e989aa134c5cb43df85ba08cc7be40cb9f8e1da2017c02f0072032c3b44373870e45a21b1c5eb1f8d032e9d88fc70d5e3f3c025846480e7100c0da90fe80df12945c6402f805e01cc10f80390ed217ac2708123039a4994037811f016b0b0418680b480e700bc01c876909c2048c05d80a1015a0fd42f5874102ea1ab437980bf00e6047c12d8835026e) (q (ReplayFast.packedGroup 6 0x14d629a876706961c84262871f09921c0c37e87191b5e3a840c587811c2d35d62ab8b6d84b2163435d45358a6a1c662ab806a8a6b1d9c00184bf0992117429a8e531d1e15043838e3c8a8311242a0834b00a2131438e84c91bda1c644149223023612246fe846b25ea1a746ba45358ece01442af853516da39646d882a51bfe046c6e1cb6d16de1d9a6d8c0511062487438c8df296df1c247214b6d8e061d9a5abc65b03f921e685887230e4224cc297857f2372382215fc4cb098a12fc26485f1057d202e390871f0fab15fc14586ec868f20c490e83468eeb394c6f6839d104642c43ba857f237238423bac7210e3e1bac3768467051635cc70846118c221662351cb8b17061a8c5ab4767a172389c3378e88857f3a043e382be8e9b1bdc8cf426b9c221afc16d82df1c7a0a7c0c3826b16d507f6391871f040207f2308cdb3031638621a3cea51cba44146fb43398dee01ac742428d9c7e064c6d542699d1617c471440038a9a000c134806b1c4e1be471742698a9a01ac00187230e42131438f81371c6215c437686eb0a5e168496f8669051a389c717870721cd000e2a685f10cda16842b8806b04d23a5c74086f9000509a62a6806b04d217c433690bd0b4215c41a3855b1f860c7c2d583391cb239447048e5b0a7604c490d867f20610ce6336871d0e3e0ce43b38e888673153433685a10ab60ce43084091830e024219cc33925ad184638e871f0eca3a921a3c0511cae3a0c74a8e9f0a7a486c418921d0e3237c215fc3d11b8509a6134854d0696132c26283a900d21d3420242698a9a42341348daf0b4215c46d386f91b6109a62a6806b8e421c74835405186ce400402890731ff901a62b7861080a340040228051210a018c0348fe91cc501a6800805100c60114842806906da4722034cfe91ca501468be8067098a400426583fd22fa019c262802120021c8c2658721026e01440348e630a9a48ac2974069a2fa01a48008df900d6382c0338dd50996131416d82df068e0aa40c48269053a2a040628b43080a16443128b6a80a345f412082db00d201ac38e871f05be01441bb834705520a747078dfb04d206243ba8b6d16de1f5437f830510164b8415f88db05d24e1a1a3d00106ce12fc2648fe91fde0d1c2b6cf7508c101468be806700d201ac028900123ce21e47088dfd2462079c8c7856d04d205b43ea92871cfe49446f65231a462196c1125231898a50ea43cd17d00ce40041b384cb098a153443c51e7a2fa019c26290010996479c714922b8ade10128f3d17d00421c8c39081371f4614bc2a68e5323930dac73f517d808a0d9c04b500186ce4004036917ca31f047471e5001a00241bc1b3918f20e6394a8dad06f1c51463e800838f1ca2463c37b8fcf233f22ac742518f898a0c9c09b84bf0e46132c2ac918ba18a3a1a8c3c6ff0dee38d44558e588bbf16ac31c85dea2fb40046d0836720e540068008383070e0d9c0368da6a00341bc1b3900100da36a2837c1370a9a41ba8bbc6571cd9443601b90948f9f1c8c39083270f9d442e390871f0afe1baa3edc7210e3e1f6a882c36d073943fe72c87031ca143de73486f71cd543d687a8e2e91571c8438e88aa9bc7015c71093011bc543d63818e269bc7378c45a8e26a1d31e3c8588d7308ce1bba455c25911554096390871f0dd61bb423382652049430e3b38e92a17f31dc66182af190d42e674490a58e3a1c7c3b250998cd239b2812d0251ae542363348db2a0df1c8c390832721193e7e0248f9e8be3199c2f8506b8b1a1aca834c7230996131425f8e5b1c960c9c8625067a0d64bb2828c7091b4d40ce7228e86a04f0f4485a50238e3a1c7c749866f0ecd385670a86591c3117c6391871d0be13fb62bc8fa31fd917c60eb85f0a0430f8c6d65005870e4a92800c3851cfd3ff67fe8da71cc20dbc7284ffd9ffa36841bc8e4a9ffb0dac1c28da29fdf38ec1bb8e369d4f391c37f8ea69fdb0f8c7274e458dfa1c247224fe99fd20db41bb8e509fd339841c18e4a9f9f1bfc37e8e3a9f471c8c3908137064a15642974f8b8a7611241e583349f0b157c2b08e0a8a6b14dc29a8e589edb103c2e783f496533db459485d916153db62e985d116191ebe2b087ae9eab0bdc172822b061e07a440a4af985f2135457c4f1d894213449a546058c0a227a77bc41b018a3bda28ac2f70a293c5e17785d107e93bde27484d5265d0cee01b853d06753b7612c86189da73b4c76e8ef69e273c4c78b918d06ea468278bc3790716461a789cf051dfe0dc477b4eefa81a061c0c08ebc9dbb459c1c2918c9da73b4c782836f22f13b4e1b583791ddd3ae60c090a09d5b09948f280649d57075466a4d738ada492a6a0d1bb089a3f7a623c4e7233e41ea122c245196d309e27485011ea24b825d1cba315fe10245854ba3882e104469d4b47968e472257bc4e72315105620a841b15ed2d1e8db844922fd2cde17285d121490ad62c982b50e252be6174934b1eba21c443d91dd0f1616b437d8312951308cc160825e94d3128434d84db0e2a10ac272915310de21c41a891dd089e1ca41e487fc947308dc4af934894270ba42e89051110527f6321878710e924e615c87b0912b3ff440e48918a060f6c8d147cb8c5a13d41fd467185ca0ae433847b1a5fe3daa3cbc3051ff51dee272849b09fd13e627c83fe8e6b) (ReplayFast.packedGroup 6 0x196001834b150a017c001834b00ca194473e40658e4615bc26584c50e3e18d41fe82071c45017e235800306961c8c2658721098a1c7c09b86d700be15342b7852f00323dbc03281cd0c6a0ff405b82071c560b6c38f83cb03a228da0e6c6550ca238ca035c11d1c8d0196391871d0c9217ba02fc46b00be0f2c1e680651d164c646e2406580ca1b5c235805f079a19ea032c6d708d6017c1e583cd00d601440eb86591d16371c3e38f9f0aae37641a3806480d7000c1a584cb098a14d47458dc70a8219ea02fc6d708d6000c02f806b1c5214d4745853d00a207f470886a31f3e18446e2406b80be000c1a5805100d60eac69d406b8dae017c03581fd000614d401f834b0996131431f8e13031636ac15283fc80d7000c02f8535069601440e6806b00fa107a035ce2b075e18fc69d405f8dae000c02f864b2632075c6e286f500d636d2325c6d70c96196471486d70c96196402f867b80060d2c26584c507fa01ae05b8dbb1c0a012401f80030696062c0358d9c8c97017c36b803f00060d2c26584c50cf6046c32586f50ece3e7c6dc818b054a36523b3cdcd031606246cb811d1ba11bd61a584cb098a4c52325c34b099613146e285418092075493183fc80bf18dc36b846b007e000c1a58051099613142a0864b0236017c7458e110a7a18463da803a80bf1314265834b00061b5c08d846b00be3c9c90e888b08d614dc2af8003069601446ee82a50c21192e31b805f00a21c8432c8e2b1c52373c29e803b016e208c70290b1031606246b98d9d1c3a119c7ba888f222d150636b864b03ae38ca20fc00306960a946ce405f80be035420f45358e461c74993446b80060d2c391871d08d6394c2a685350a82395229ac46b1ca6000c727834b0e46132c262871f0a6a18dc31d8e571c3e1b6e2b78635040e0ff229ac5350daf0d2c0018a848a6b16f42358e530a9a000c727872305c21c8409b856f0a5e00640af85351b7a07841e78655145514d62358e530a9a14d2351c34b039b132c0e6446b8006393c01f805108d6374c0328833109e387c0eb8e550c7e461c72d86d51b7a1f1c2ab8e590e0a38d4351880b1b42062c70446d5879e035421041d78e461c742a981d70bed1a8e7ba90fe88d7161401f800306960a946d0818b1c1202dc54242a5808a01ae033931680cb017c97e403f800600fc391871d00ca39542a985ef054a192c72e4065800600fc72780510e461c8438e871f026e16f40358e530abe14cc31f8599111211ac4998b8b17022e242ec83cf166a36f40ea86750d4621e491d8e5b00ca3822351c051097e1c74264855702ae118c3518e5888d701ac235411b816e0ff2032d0b123ca0c7c09880651ae61b5c36d8773175e170c5cc406b807e000c39187210e3a04dc2a6811b00d6396c2b8852f129616fe49b85cf128d16362b78a8480d7000c01f854d1c9e0d2c03583cf1b7a14d63e38e1e82370d2c72e8651150901ae35f84c50e3e13242438b6e807f0c7c02887230e421c7438f8137023600fc29a853d0b1a153403583cb17022e5c49b8935173242d429788230ab615bc2b8859b172a18ec2df8e9f0d821dca035c58d0a9a14d408d800300a204dc03587230e4212fc38e84c908c639e437a844d0ece2e8449d85cf0a5e166c5cf458d8a6a046c01f800300a212fc38e84c90b1a155c23186d50abe1e0473c844d17422e3c2e792388f0342549088b5a8dab39cc74783cb089a2e3a2c6c5350a7a046c01f8003063e014439187210e3a1c7c09b87810b1a39cc1e58b97126e24d45cc90b5172a16fc29788230c76156c8f28e8d0ee648ec2bb8e111d221b54032458d8f0214d42c683cb0c7e2e522c6c55f0a6a14f408d803f00060c7c02887230e421c7438f813717061f1c2c68dc10c720f4401d8e77172e24dc49a8b99104616fc29787730aee1b0473d4b838006388a3c0c5350a7a046c01f800300a218dc3c0855f0b3248e4445844b243a425473847818c6e14d429e811b007e000c1a580510e4204dc73983cb170224dc85a83af104e011444b815f036e1ecc9b38e8c8b1b14f42af85991116487484a803b1b8114d638c811b0b1a000c1a580510a6a16141d58b8308961134742453582361634001834b00a236c43c0844d170624ec1d585350e461c8438e81372632154c6e2852f0b3617ba6d8c4bf27c12e1691d8a8496df2e643648b9096b7157c31f920e8f033a5c98c8dc88ecf2e5c34d8b8e8deb2e0c2248e70807700ec81345418bde192454245358a9a371c3e38e2a88d7000c1a583aa854b0d2c542411b80060d2c0288de9054a2e042c6811b171e37ac1d684491eea37ca152c3cb079a37bc98c8db6823737ac6f280030696014438e82df026e163408d85570a9a3ccc6f983ab0d45046e08d87011be9046e08d834b0e461c8426284c9054a122414d8de108d61c246f6446b8ae24092152c93f170a14bc2b883aa82371c8438f846708d6377c14d8de120ba099437a87090ae237b2001c7190a8243fc3b384c9097e11742a0853500060d2c028878116b62e0c1d887030abe37cc410882321620a9408d8dfe96b711242258df28f03370c2a047758e062dba2a0c5350ece000c1a58051097e1324729871908ba3a3c2248b830762150471e8e8f05be37b412f824b16b514d600185350ece014438c8e8f0e0e1be471e87751d21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101c02887230996131438f813703ae1f1c7328dbf0a7a0f2c01d8827112e01a431b863b0db6399a034c7230e421ecc733856f0caa28ac297405f807e101c001805f1b46011498b803f080e132c262932280cb075c710405f80ca017c034413183ae387a02fc3270e4204dc38c81310e061bf474b8ea10a6a017c2be907c82630c9c39184cb098a12fc09b8e811d0a154c37b918a80d3019474581d71c510196193803f00a21c8c390813700ca01a40988e531d1a15e429785571d1e39fc7c588292446045c08e8dfd1bda38f412592f4826304c4728811d0e1238d20c4c8b900e707fc0394131864e1c8c3908137026238b42bc852f0aae43d2098c1311d0604743848e40826300fc1e5863f026e1c8439183270af214bc2ab84bf0992117409881cd1d0a11340c48e88839b1c0c2258ea5031319646ab41319bd61c0c6f9406980ca0c9c3918721026e36a46d685790a5e155c0348dae816f0ed45c040698e06369a032c03f00a216ac31d80651b523684299855d079636740348d9508463c9c4118827112e213c2ed80b71b2e04c46cd81ff052504c66d0831d026206243b98d9f0d2a0cec6d740b78c761b52034c03f0bf6101c7cf807280cb0194034855721fe01a42ab8065016e04743ba40b7899212fc22e803f07960c742ae85330b56014438e8e85016e0cd45088d59101a208a05bc44d1bd501a60328045007e18ec2fd85bd064e101c02887230e4204dc297815f00d2075470f867507960d5c69d4069800604dc034918720d101a6022815f036e13141938137097e1c8c26590c50a6600fc1e585df11323e6c7938dcb0dfa0ce2032c045007e18ec2d580511ca614f41e58e2900ca057c3e381b7040e3712032c5571d1e00fc72983cb0a7a0c742d58051097e132473f845d08923e2c508882300ca1dcc2b385630e0e38447488f651c790196224871d0d2a356201fc003007e019405b80691cc607346d440698a9a41bc6d183a900d20a9473340b780ca00fc05b800300a207f47258e63063a14f42a683470676379c734839d1046107c73686690b41107e2ad856f0ae215d47338e6b1c1616ac33f81310ee50d1e0018e371cc20d1c2b887011cd50d1e0018e370a9a02dc39187210e3a04dc2978347129642642df4347826e1c84391854d0a5e000c72581871c42382c85987c71baa36fc1e880d312050afe33790a483fb07f4032906f204600fa0fed06f1c520196001806503fa392c7f68e5683fb019401f81fd00060afc1a38e370e12398215fc2bf068f073481041fd80ca161401f800300a201f40fe8e67068e107c19d8e69097e132473083b108ba11248bb8d44883f000c733807d0b0a014471b8193076245dc5c44347806e000c02887230e3e18dc7108b571c163e1415f8e370dfe39ac2bb8fe70c690afe001833b1cd21c0c73041fd80ca00fc0fe833b07c63a743818e8284d3062c02b87ae83fb019401f83e31c821c247414065807e02dc299858500a218e42ae8347083e019415f8e1f1b3a3874a1f803704d2166490e888d253a389c381882125e207f471742bf807e019420f83470aba02dc31c846304d248742a080b70a66000c02881370abe064c2cc8889111a479494e82bf1cb2155c3e790690122382215fc53300a200dc01d931d0be23a142ab82be8be3014401b819310424bc4802805303fa37247cf8dda83fb04dc2ab81fc8abf38d471d88211bc9150601f80b7083e01941a3846304d248743828e3525ae38ea134c55d0c7216ac2998051111622742cc9311032609a47034463a0a2367a032c41f068e157405b86390b560144231888b111248748f2923d067609a40328da11b5e0e746cc42699f2a0a4a032c33b243a0144032871b1c12385c1ce8de080cb02dc2ae85ab04d204c40c5805702d60994032433b8e421c746ba4065a43a02dc299805100ca22ac3ed8e5b1d420c7419d8697260911ae9888e0488c722ac05b805100ca118c3818e871016383c9888da688c736bc75093111016385a20fc347016e18e4299800300a2392c7108da3083e118c90e888b2622382c40588ab21ed118e028803b1b7e3b74734839d1bcd107e2ae86390a66014416f8e370326483c445921d007636fc0ea80810d790d1e00181cd1cc20d1c3848e36868f000c7ba87031cd10a9602285fb09961314998840484d30f946e641fd8f9e378205bc003016e39942f88e20816f41bc13480b70be23a0438187191d2d07361cf806c816f0c9c39184cb098a12fc09b8e2b0aa643147188fcf00cb1bf43a6403f8006397c8378e73007e000c72f906f1ce60c9c39184cb0e42131425f871d026e155c8628b6d1cf61bfc71c405f8e461c7483a403f9cf21c0c73840038006017c01f8dc11c460d2c26584c50a8100fe001803f08d6017c0328e73069602dc0fe81cd1cea157c18f80510a6e00ec7cd83d11cf212fc38e84c91bd2118c2268bf1142235642e28695107907f60eb8e22839b06dc235800300be0194739853700a239d40e68e770b5618e40fe8dc107a2081e90c803a83fb017c00181d51c45073602f800300ca39cc01f834b0996131408d8e0d031606246d2811d1c7102de29b8051099613142ab8e2303ae1f1c73a8dc107a200ec4138897039a06dc2ef8e77023638340c58189016d07362ab815f20f2011471c81931b4902de6d28f751c71) (ReplayFast.packedGroup 6 0x273447d841113c201b44e284cf09720c9c19480d9084a0fec4fa85fb054b189444f830312e90a3651b886d12cd09ce062899084d309a451585d912c109a62e785d112b1081e3bc89d0839b0f4450b406d803200841b3809700da0c9419381cd03ae09a41928327039a081c0eb42698cd23b4a0ebd0a706f20e3c1c29162839b01b40eb82730cd207341344273864a0c9c769426b89e613320e6c327064a07340bec36b06ee3bb2036c06d02f909a619383251d9d081e28c852106ce167a0ebc5190a420d9c0eb8325064e434c2cf8f0083af14642908367064e075c1b583830b3e3bd20fec32706563d6a0ebc32506ce14642908eeb064e3b9c1bb859f1dd90736773818987063bd20bec327064a05f47758ef306d23be20bec327064a05f41ba838122c105f6193832522d20dbc8c1413189d20bf444d406d80da0c9c1928130829f0e1c139413182623b9c1b88ee882630df41b58ef080db0e14036411b86023bda06cc3270652109403940b7922e00c44d14091893628f2045c4a1149d01ce31083fa80db0c9c192838b06f2457a032c043279d018e289851d0be5017e2b8859e80bb1cac76640518d5e2a2201fc2ef0ba21354397403b80762ea42c88b868077164c2cb8d4c800700ec01f8e7100063e8c031805d1c72096473c87030df2014202ec7010e12014673d85711ce500fe0019073000600fc02e806304b23e8c02883a507460e5c03280030746017402f8709057e38a2034c0311519019638f8de51c7a367c71b8e450afe381c45a818b00d1017e3848e9280bb00fc6f5800300c6096471d8fa30ab6014483983a507460e5c6d38e7f1cc200cc0c98059258900fe0018559097e1324230814e8077000c7d1803b0afa101c2bb8a84807700fc01d8fcf206500fe02e803f097e13242b6405d8876000a01dc03f0076000c03283a71d16481c714403f8076000c01f807300be41bc8da92071d1500fe01d840700063e8c1a5803f20e63aac9038dab1b8e017471f806d1d2a3dec14681871d1615d4709406d8ade0eca02ec00300ba10ea01fc34b080e1c8c00183250e4215645c2803b00063e8c01f806d1c5638a498c856f1b7622cc716406d8696101c2c68da880d31e3c75690e8807f3674702834b00a2378a01dc03f00d236740018cd50b7a0b8403481e1080e00ec03680031f46132c26283fd0c62019c932403b807601b6001839b00d901a620380031f4601a4837858c80d3000c21d809100ba01a47d1871d0e3e1d9401d8577011502460018cd5043e01a4203843b20e63e8c16d82df00ba0ecc048857f1e9e4b0a048c407000641cc03483b30876017404884c505b61c7c16f84c9022e0a7424486ee8123000c0348fa30ab20c94390813726ce160a045cea71d2501a6001843b20e600fc2ac83250e46132c26284bf026e43141cd8da700ba39146d4403f880e000c7d1807d007e41cc2cd8068807f01f420380031f4641cc21d805d011618ec04883b30af200fa048c56f0ae23a7c74187011c81022e001840708760174839808b1f4615641928137012241bc2b7803a812301f439184cb098a12fc1d987cf218a09ac748408b80fa01ce20380031f461614032806986ae0eca032d073000501760018559009a12fc264879c807f18fc31d8e8c8077101c5424003807e101c0018065052601e40c4800320de38a409b800300ca1f3c2ab92db00ba41bc01d807d007e101c0288e1f079638bc05b943f051643ea032c0651c3e00fc02e80510076000c83780651c5218fc886921d111611aa032c05d000641bc01d803f00a2019472980370a7a0f2c85a8827109e01a438e871f084218dc8614069800641bc01d803f01ae03646eb8f9f1b89019602e803b007e0144391871f0c7e14cc0328e0903164c44134888903ce479403483cf1b7a1f1c7cf85131ba61c6c72b86350cb23972034c00320de00ec03e803f080e014405b4065807e017431f803b00a2443490e888b262201940c98e070676385c3818e0e80cb014401d805d007e18fc886921d11164c441e58b95241e157470a405d800641bc193803b007e01443918721026e01740328e551d1600dc1e68dc700d23a542bc852f0aae3a5c0398e130316015c7158f9f1bb2035c0458791243a0e746f7407380ca000c0348e9500f222e4715406980ca38ac032803f000601a470982930bf6101c039406980ca00fc02e8e55079a371c001906f1d1600ec01b8051031605f46ec8f9f1c55019602e803f2632075c09883cd1b75017601d807d000641bc01f8407076a000c837803b007e101c02884cb170201740eb8e8b0316384c149858100f222e40ff84f880bb000c837803b026e38a4715818b0aa61f3c70240038006017402fc0651cc901760018e4b00ba398c29b803f080e00ec03e83af063a014426584c50e3a0f2c8868d3d13ee2e044118193031638dc705833b023639a473385ab0aba203202ec03b0006392c01b807d007e101c02887230e4204dc2a6805d1cca14f41e590b5104e225c02f81b700d2399c2b7852f075a27ea034c63b0f65017e0018e4b007e017473283cb007600dc028853d216a208c8f2854d063a1c8c39081370ca63dbc00c852f0ae215d420f8e6b1c1639a404882591c6d0176001906f0a6a1974736403b8006017c8378e2100be000c8378da300ba06dc725854d007e)) (q (ReplayFast.packedGroup 6 0x2dc192802703fa006403684a1114e27fa00cc1fd066a022c7b480bf00310dae172889086530b047d941fd811607f47b480bf0652006424d80b68033022c05b80d909d241ec46c884700320c9c281840707fd0ca604580b701b213a483d88d9108e009c50084a50a06105c48741fd804e036405b81fd1402129448784170a0624fc18dc2bd25fd07f6364808a804f022c00c8327004e10941ff80bf0c820c9c00c8027084a0ffc05f8329284e0364045893f057a094a013c1fd016e0c94195802683fb02dc06c808b09d215f4203850110de474c8c486bf03fa02dc192832b06361de4048431b81b2022c17c80b709d215f4203850110de475c8e99189025202fc2828ad70ac61db41b38019064e0c6c8c6879908de20c446e8a5728861b042fe8a1f121e4c142e5836a84e70b947e5408b816e0364192832b04e629f426a877901160db490b83e684e70e8c06c82f7016e1c74494845d149e13441e88a5f0926072489b83e7020a09cc43d89c10f16150c18a896705ca3eec4d443d1816e036400c8327065213c4a1385350809081e364907a839b215442140d9864a0cac06c89f50a42081a06cc0d909be112206cc0b70a82036438f85190a560c944e881cd10e2477427a839d23ea27bc359876f139a048434d90b723020f447a14521860a02dc2688019064e128497581c91eba02fc07d86bf0d924ac44ec44e388364302226c4d50add0fee43583630ed90f9e00c8327065213fc28184e3080e0fea1bac41b0a050da68eb91d30a0a0da483d436d949e4ce453e430380320c9c19484f508090b6e1818604857f3e349f4911e854b139c19d428d85b622fa133c69b0681080626a834082c33f040c18191219d03460c9818f1d79008645e80210302197a048c4a1012101ce26a88690936232a015c2e1057d0086848818521b9006605b832506561de401080190bf640a4182889e804f134c26882008043006427382a502c217ec19380210652009c015890309a6189447483030e8e236442380d107fa13c43bd890e8057006427381610bf61044312897b06061d1c46c87c3037900660b0807313ea05841528073146e0064328865900e60c9c19283e7064e0c94204910121d60db4879401982c201cc51b8019082224a200cc2a5220e13a40b08073146e134c280887b0f1621c48ee82a5064e00ac0108019064a009c3278655062e46b414682a906ea087c0ea894f04ce4c5c77742a582c201cc1528425074701b4507428d851a4a8453e42a582c2195c32683a3080e17ec56b82a487474a841d143f585fe227a1f3c3ab141d0dde4fe8502857f000c0ef4269a54e4a8a100c779142d0736250850282c3160c1bb83e7040247d426f80b7073a17ec29383a30a3217bc20383250ed6113415f82e902c209a48db8fe322fe112c52784e707e905862fd80b70b06101c1bb83e7073a149c29086350746113410091f5057e0ba43b5812109be14642f78019064a06ac0f181e1040a0b8c0b08257039a14fc5a390f9148914fe05b84a1148a173c50b4201816e160c1bb83e7073a17ec03685270a4218d41d185190bde101c193832505c2000c3b58e9b1d1239747368e030a7e113413481df040238647a48df6889b27bc56b8a7c839b0c948bc8f391fbe46ec8db844d03990dde05b871f0b06146429583250b1a0f9c31991f5073a137c359859922f235041bb45998b321284522897f023629222ccc4a1120d16363a8839d0edd160e2fd806d0afa271450482f70b0621bc05b84e926ae27ea2c1d1d323ae02dc0368327065213a40949253017e0ff427a857d141d16069be81288afb148428c8327064a16841d5457985d2471a2b7c2e91f9515b615582e50fce406a2b5c4ab03e9157e26a82e90a29150620385408ab713542acc2e90d6d150627a832700420ca401390c707f510565d1840f082914f61bd8ee88a6f13f4265c84510e901ce26583a300e50dde1bb8a48898b0c2c262407381b20c9c19484f50c4210140398535817e101c17d453387b60c4a28ec03927bd13e63b190f088470acc18b40d989ea036403689c4874713542698a3080e70c9c19484f500e50b369ae86650e8109e634f91f2816f0b3405b824104f20b3427c876314ea278405b82cd073a0be42114279a6ba0e8c13c44498e3e182a166c2cd016d0f3622491331dbd0b3653789e1079a0b3426d8a24859b0ae434e82e910d23d8c46682cd103d13e648b809b0ede1084265c4f507391316311821888d717ac9af4463a3d64b8a22ec32506561de2224cedb06f60e1c892442389e213d452a8a7505ca46548d144218eda026a20fc22b055e0f3e3688144879b278419583250ef229041e68a6f122e02dc07680ef079d05b62b5816c879f0b941ce84e305ee237c18d82b925c620548eb81290186030400784f5250e424c53a43cd85d24ce4466878b25c60ae405b43af85d2416a1d4c2ed23f213621d1c3250656137422f439d8e3a13848fa4377942e241c4bf89d1082222541474375a2e20f4479b437185f23d721b5c41b064e0c9428088750f4e1e1c3238585076201f497c436981f646fa1abc87123ba13621a3c4111f310cee2088500867303ec28243358d7e07f215fc2bf09c227ba16dcf5109f50afe15f89e1064a0cac2508206857f0afc4f487250a4e14644e685ef0b9e1dbc8db42bf93c2) (q (ReplayFast.packedGroup 6 0x117600193a083370c240cd42e185c2117215fc43109090a161f484d309520a147008b910862229c85485550d5e489c5b98b5900960bdc15c82e5068a470407d8484850b0fa414a871d09a6489c43c8b9909ea0a145ca87630c4247c4950922f0b76352c2bf85eb04424eac15f8b48850b134c7008b7307d2489c20d89390f622d64154828490f3134c7008b7307d2503c5b280510ce22d62428cf6b1ea21e5a427cff1244d14ce29984fe901b1c74171472f827a04dc397872905da1a4c13089948053005c00f8029004a4f0c26a84db1ead1ece40692e286cb0d941ff47a98a46146c2d04753a3c6497a0d1c2ab0456068a36bc5eb21b115868f188be852b0a54375441d89ce3eda14ac2f10dae1ecc2948523027204dc3d4846b060e0a54018899f13ba29c44da809b05ca0aac277940f23b60c5c52880bf102a13c48eb91d326b61c9c2638753028d0a5636b87b3026e11ac4278295139227c427489ab13ca134c9ab940f0262309c44f886f13aa03ec35f85fb23ae04a405f905e852b1ecc09b846b109e1b5c27482950a02214443d841d03d50a5636b85290a46146c29684d3052a21e4453856108621b5c291852d0dda4a02428c4e90a0221ec3c5886f1f320c5c17289a7269a264a3d4c7b305e21b5c09d8137061a21442f581e3015a1ea4445898312e225e4422896a9117222c44689c9082220ca446c4e910661aec172888c9117267c4ee888b14e1214636b85290a46146c29688511132260c538936b27f1226644c92269137031417d4899909e02b43d4883312f226244b584e909a6225e17280d88f530b040f546d78f661c743d492a10bd61b5c2fe4843898e0fb424346d7827604f4171830b061214a428d86d7015a210a3d4c7b302761c7409e82e306160c2409b8763244e02b43d482610e66209e11281de8f5314a4291851b002e007c014852d004a210c7ab899f13ba260c9fc928308260b9406287a911851e7641383168acb04e409b8565023a1e723d9c017004a1eca44ac4e9111f0b9c35d42cd89c20b32446c99f0822266231ec4e90c790ab615689950562264a0fbc1f71f01222e17293bc91130be417a898e8eb71d6c0104879935e28cca078a1a90a325c447b89e526d627c2422c2e50cf5210e42184e9109e211447b484f8822106c5134843908625c441988f6908713a44228833131225e4421896c908b246447888ff10870acc97f9356906718fc418c0c526f920a624981c886730ce4245482785720acc4c9481f827a04dc130480d902a475c8e9872690170aac3f5c2e927321cb23f3c4d508c70ba415c846310d11f6e26a8d8f0f9f485c3bd420f820a083a393cfa70e4e494a3e6c4a10b7d1f2626a84fe8f6b135475a47b389c202f409147af861604e409d93068f3b04e409b903f1d72439a3ccc69d13311e3e3a3863b0a011e0681d909d03063b5a3bac99f0d3a29aa3b9c91f0d3a23b23b3c8c9119a1fac3c58109059e0c423b2c9bb12aa4e2c4d7475185560c5a3a6c78b25c51cfe0428fc0855b0ab415b89aa88d7087c23546eb8e3a480214ec523027214b409e829d05460c24375472b8eda487a38dc9530d3a258a38cc6e7228116ee2f085bb0ebe12e490f45bb85b2487c25e85ba88b7112422d47038dc6182a013c3070356086417182390476009c05c80bb00591bd631187608db72c9c3658ade87a32ca454e8aa50b9e2a9a109c21907a2084a36bc12309c217ba06fc0df2582140236ac17d1dcd1b0608282af0da20bf48f4420f892e083a35ec3d3096a114235dc2f7280602d2351cae119ea13a46668ce109a61044280887b0f160c5c15e8b6a803317b40ec81db0032096a34ac6af27de3f1a24cc499082e140a33dc4d30822145232fc4d305ee195e2ec86348ca7128c19784d708ad193e04183ff01f617ec8ea464d8a924882325c4e50b7d192637186dd02a118fe27480b48c6b0ba49f9463189421ada313c4e709a21e0c26c448586aa09da0eec48508a5009e0d5821323fe009c0ee40ab835602e406680aa8c2310c4940460b89e61d62302c62d0c4e05422fec09b122517c604a8093005917a69dc92248bbf1abc8f045db8aee487c2d9816a8b7f134427f4599805e1db22c6c2df0e3a000c12d86ba8b0713a43e684fc8afb13d41df8627080115be0258d17069215543a04019803228e22b0c019127909fe00c827e8aa700647fc41cb8032072a2a0c019225914fe00c85e884eb006413a453980324b5229ac019257914be00c93128a57006446a45278032257a0f8c01903e1066600c81988a4300649b3419b8032066a28cc01910a112fe00c8f2288bb0064a0044498032427a1f3c01927a10f4600c92f28747006483e439d80324c821b6c01925a10cd600c92ce865700647d0416b80321cfa0a8c0190a5d00b600c802c80af158402b818d006a0cac0b5808d0a721e443e482af02a10cae02b818d006a4a3a193c04707360d12192c721097e1c7426486b50bf2155422f43038bf249bc22f41fd8246117c230804b2085036620d8f98816f0d7c958409182820712045cd17266e1d02013c0190aa64bca00cc027016e006406c82f709d21504281886f23ae04a405f8303003101b617b81c8804f02dc013845d0121009e05b80d906560c9c00c84f3091203ec28291d710de13a419288a7073a421c2a085008033) (ReplayFast.packedGroup 6 0x5c290417b802e066a0b5c0170a31059e00b844882a3005c7ed413b802e0e8a09cc017073904de00b836c8243005c19a40f9802e21da026c017065500b600b816a8053005c0a84025802e00b2010d2570e79007e02688b4802f059c14a8029026e04ec09c80f9003e00841d785230a36168432e81df0ca2009437992010ed21ebc18482ad002e260c98f81f6802f0c240148523027203e409b801f0042146c2d087af052a0ebc00b871b0241059e09b813b005204e407c801f00420ebc291851b0b4219740ef8025002e23b4472813d857a0942012c137003e05ea00bc01f002e04f40128ec1005204e407c8137003e008447b829513d600944ab852d132a3ffc0a082052075009647b8295005204e407c8137003e00841d785290a36436432e85ee803f04ec0b38025003e005c1d786f30a7e04f409b82610052148c2d1930903be146c3d482c1055204e429685f70d660a543b188f711ca249418682e70f6517de09b80290276077c00b8025017a4ec22d1c02901f204e409b875a82cf146c29685a30d6a059c07c8029027204dc4f58205023a1e022d1c167052a23da0b3c2a9075e0c5c40b88010fd203e409b8139005204740b987a90a464c240b382950dae0fc491388ed11ca1a4c05685658282185a0b3c2c3075e059c3b443af81f200a42b2426989a60b947c342058d3a265207cc0f9052a238a07cc9491262250417b83e9040a24ac509894509d20ba40148139062a20548eb91d3025202fc47186bb125a03e410b4205805218d42de90d883d719ac33092a08307134c0984181a54609a48d483871dfd058677790af20a6060c7724153a19a41fc0c18f04825b136c31a40f98bf61884929894c80d705847e0902d03164222014c02900d6087c0968957126223dc07c81eb0a52146c09c8017026e00942fb80bd139217640598f251e823ca433581851e7504b60a9802900d604b407c821f03d60ba417b8315102a04e409d818122460c1c81e8764830325949c58a32825b01ac014815301f2087c49288e51126205c8ee886d11fd03e60f58a6b005201ac0f589eb043e03e40c0891e80d700a40f585230a3604e400b801f026e04b448f89eb1292054c53c876b00d6480418389bb040a282c04b85a30e7d01ae09c806a830319ec516412d825a23dc1d78181025a135420d84e90a0221c48ee872f0b9e27221d7c12d13c901ae43c806b1c31054e014830b02a504b60c0802903ce148c28d852d027a04b438f830b097d078e20d855e825b0ba426a82f7025a249453b84e901b104b61748315102a474c26a86351d6a14ec09684e71f0e1d1c8c485ab0c76158c33f88e110fd06062fe81eb0edd01ae0c0818300d500a6014822482cf1c7c1d741538e3e4802014c153126225c447b80290e3e14a4291851b0a5a180406281e302ce26ac1d7c3092401078e47b81391efe19bc7bb89dd082227220a9c0290e3e07ac90082f1061204840a988ff09b63ad4349881f075d054e0f580290e3e480418481210e3e480417882e9062a20548eb88e71d6a1a4c40f87750c7e19ec4bc4121923e262c4a489bb018a0ac48d584e914d500a60a981eb005227c44c7892514f22224147881723ba28cc26d8eb50c6a1a4c2de81e30242207c4d384d91496478452e8a7108223e72014c1eb005227ac4e484db139225c447b81bd23ae21bc15289dc805307ac46f802914d628b426982a510de475c46a402991262074423881723ba054c46f813d026e00a405688e720061a4c130888b13060a944bc48e789aa4efa014c1e30b7a00a246fc1eb123e239c1478815102e474c8ee891315f2462437c8d8e82a707ac0a988e911be255c4b8863d1391237e0f5815311d203e447e88fb11be254247ec8df131523ee0f5815311d24e2c4bc81eb02a623a4478c28f102a475c31f48e9923e239447b865f11fd054e0f5815280d701ac6d948df89d21aea46ec69d1d69054e29485230a3614b44898a6b1306054c9398a20853b474c8eb84ef053a049a46ac91f037a262a3cec41b1e2d1e6626a88cb09b11c6e26a80390f3a205c8ee8d8f27861c6c2ec879891933c343cb420589de04e409d82b12682503c8d5881514b202fc8eb91d3224613c41aa8fdd20f60814260877381f63b1a1d7c91f11da1dcc15c83ae91870ba49e4831483c704ec09b81e28dd7135431a429da0b24b820f5c1eb05520a5448984e911ee047437588c3062e205440e91d3108e1f3414e8905059a1abc1618309124a1e5c957890a9187238c291851b027204dc47e85a5094a100a14ec29512324d5c47f41eb852a23dc48984e905ee0a7448284a109a23f2c17281eb11d90a7614a82f7027a4d4447682b905ca0c5c8e0881501f6475c461829d1216406c47848c38a3610c4453811f064e09da27bd2db09ed22f6071805b0ee1226611c926c80f301e444c48b9843e47fa45ac2591f6922ce01b9066915b165c04284a31e0122ae27492ff09fd227615c8532908713cc44e458d89a60a14543452b860e14aa261c4c310850dfe390858c86f313742ef420f85fa083a103c4e7040d05f61bc817c829f0dfc0a7489d82224a3244cc003115916ee3b185ba8deb0c2c37a488d8a9249c2170c2d905c121e60018e0285030c1c140452b9f1214aa345c2f50d1509fe290827e87bf0b5c1ef4535861214d22c4c0b30b11)))) (q (q (ReplayFast.packedGroup 6 0x43c0858111004a21e451a89bf09a6177c09848798862137c38f84f3099a0294091478f894a229c8548555141a15a62b492268c771a743f5452989aa1c54191832109d21ff4437863b0a52140231dc4e90e2a135419083230ffa20549c445378936128451d44fd8942273a1ecc7fd24850b2e165863b09fa0f62294c8f90822272a27ecaf909f90f661ec82cb0c7613f638b84fd09a6272a1ecc63b05961c5c1ec85370a5213f229bc7170f1e14dc27e478f91120de443c84e70f1e134c218899b05ca4b8c9eb881491131c5c42f84fc90f31c5c27e84d310be0de415c899a8c770b2c1ec863a90af0d84958463b94a618ec3b287f58572277a3d7c3790f5e277a3b2c82f134118ee38b84ef13be1d94536863b14451d963b284df13be0c1427787430e3a0de44d082e50fea47049718fad01f620542fd91d723a63e9c83d882d017e1afc1df80b70eda09d23fac9df0eca1fd440a84ef23a641ec36589b7103f1afc82b47f5a5c647f417389a106c625723b2c91513be00c44d082e509de1c5c191832125c6205442f87fc88bb345c1f842cb87b211741658a6d14a629cc3b287f514ca277c3d2885f06f2215c17289a08ecb277c3fa8a650f4a0c741918765105e26841728857103e28fa42bc2f7062620643c28431107e1a4c38787130d7e16449408a04907f13848f047818dce1e04164482f806224523d2c2a905660ae44db87a513411fd64ef831d06461d8c3e2885f26ba3eac51f8693136e113c1598765a5a6215a3aec763254217842f387648bbf104449342cb859620c43ae82cb099e134c22e8537139628d43e28a290bbe24044cd87cf8572138a3e2c76325424d742f0804d0eeb186c381453789a628ba165c75d08ba0b2c53d89ed0eea0aa415982b9137a1e944d242cb8eba0c8c19082cb13e614dc4cb88f909d2212c27f82d110e64bac3c280c512e61c648a089ad0d7e0abc38786930d3e42a44e7478187da124229bc8f906460c84274884b05a24bac0628973061614744f3841b0a6e272a304c6930c110b2e191832109d20b2c425475d87b2117452d89d70a521dd415c875d13391dd6274878e8ebb0c7419182a9056626cc119805104be28ec34984e90f8914a62698a1c88bb117429446f18eba1d84310876e8a5321dc4ef82e905ee245401889a1057247e443442cb85961ada27ec323064213a4425445d89d21fd21ecc4fd08ba24541ec89df05ee14a440a8031279a2682294c4a9122a0c8c18f91d710b20d3423889850d7e45042948a7287b3277c51183d923ae13b41a686f113090f66270831d064220fc9f083d307b2104c2de8a6525421d8c3e746f186460c7c42c877508e2506c539445d89fa0c8c19084e50f0220bc22e89cb13620bdc378888909fe21e44378a290ffa0b2c06c488985ee139422e89b1106201444cd82e50a0621ec3c58313056e0a12378c41b14521bc427c8a3490f31394191831f09fe21bc42c87751e9a28d435f876323e120be3c084e509fa104429bc4d3063a0c8429b478189ca13f418e83211202134c3c085378a6e489a3c0c4d3081e246c272878108ba1c5c47984f9124d13f627e887710f21394417487989fa245451189df0e2a00c4276863b0f5f0ae44d044fd924228bc53684d309ca1044191831f10f213f443788591e9a1afc09184df0f5e291a43cca6d09a61394208831d064214da43bc4d509b6288a42fc831147e135c511483189a2134c50a482f8e2a1e0240fc69f089d1ebe26884e50f5e1c5c53d84ff10de475c31f914113191ebe26887ae8feb0c84191871509aa1fec43887c88f9f1bc453947c58f2a13fa3d7c4e50f011e3e191832109fe1e3c43782cb0ff91ea626a87cf10d11e3e19183210a660b44425456f89c215bc913478186460c844254537815a14dc1e9477586460c8438b84eb0ff907361e981cd08a111b623692e08ed7128c5034765865647c23adc4ef0ff918ee191832109b64a4431d473f8b7a1a4c1f8472f902a47f223bc4eb1ff620bc23b471b867e4b72378c2f906460c7c27586c90fea3fea36bc23305823d8223bc323063e1b2423b464f8d9e152c1d944b786460c8425b87c5024d19268e894268c770ba497146058e2a0c8c19087fd0ff6230446985ad0df24b822fec2e90e2a0c8c19087fd102a230497187070b5917de373848c88e70d54327445d86460c7c082847310be1f1480d41f58da20bf408281f488af14a4417879688ab11542558456839f073c22e45f18d260d022f7c03115dd176e9d894211ee1168e0e780bc8aa700c4592453f9f8e1abc9c94187a2a23c2c0c390ce86f706ac11c81df11720124012436f86f645ec1b7919086f70e1c1bd91668a7320c405a45358bd614be3b192a08a5b0c8419187fa8a5312ac25486c908e1149e2b885a10de23fdc376866b09061d7a291c4d51e9622fa290c2f905d22be426a83130e021c1c78691888a37134c15245198bd600bc950445b9db2061c850444985ae480a1d7c81d108e20548e982f909ce13543c786ea87470ba47c3412da6c20fc203fc5cf025900662d9807e802f005c00c439d802e116a1b6c0170be10cd600b86048657005c324430d802e176a013c017004d09fe00b827e855b005c2a94275802e09d214ac0170a71094600b8534840b005c29741f7802e149a0f8c01703e1066600b81988337) (q (ReplayFast.packedGroup 6 0x52c59084ef01ca2c7c2f58b1b15da0fc458384d303862b2c17282b90d6e3e1c1298fad0942129420380bf0bf62c4457d86ab0d4a110c13f41c381ca2c7c0a58b2115da13bc1d781a190f61e2c18b82bd151503960038b21004e2adc27783050e2e2424576889326aa0ba440a881723ae474c7ee8fa70e8a1d1c2b181ed0c0e09c43fc80e50d022c1c26d93c30b5a14ec28888690fc9052e5908027156e2a840d08aed05ce0c1438b8883102a0a1c13888170fd2475c7ee80e51f4e032406384ef23a61d1c3a285630d02181c1008b1f0296138440d87dd03de0ae440081971515052e003890904621f8c3be88110296070c2eb8b068403220c40b91dd1636080437c8af884e30c1438b91d723a609c414343af86c62c6c3e68b108633209453341d185d2234418c895a805706ac1838fbb03a2216c01581710275009e58d8b210a522bb41d78b1f07f213bc1828acb05ca0c5440a91d30e8e17ec8eb8fa7017e3f7407d874510361f7440b88010fd21db4270871d0d7e0ae445f8add240a2a2c0b2816f032e2a8410f8026832f05040cb86f727c2185a1fcc4e1060a2b2c1728315103a211c27783f91f522c7429bcb0726ae2c6a1fcc30515960b9418a881710021fa455092a10b7a4d7434983f915150ebe5658aed03ce242458d800709de0c141728315102a474c3a387450ac61ed437583af0d321a847a9452996362c842948b1f0e3a0c145768537062e220c1598aa11f762b7229bc815103a474c42388bf1e3a2b740288b108a5314a458e8aed0a5b0ebc4494529800e13540f384ef060a242431b8aed0c6a3ad4449853b102a474c3a287470cfe3e5a287c7631f51143618486e7001913f62a5833488ff0d5421a44778d7e11fa1ecc4dd009a1ce21cfc43127ad0e5e3498a88864710dc9fe43218c2a16ea18fc3bf11010c7637386f485971be4396400787b2277c1ec831d14da0c8453982cb000e28fc24b8a530f4a0bdc0ac431d87b20b2c0038a3f0946281424b8a53064229cc18e831f09c2277c19187a506aa0e5c36e856f224a04742948122872f0f641658007147e125c529832114e6277c3d2831d063e123408c856f2249068e0528024800f0f6400381a2840b1dbc04d400787b2001c52989df064229cc48a84ed0062268417282050d7645044c2420587b20c8453982cb000e294c48a80311342107c4db89df05ca0ae417b84ed040a127450284df0e3e0c3437286bb2382261407d91db017e130478a839f072e047c232835303660132102c3d9000e294c26f832114e61c7c93f87790aaa13d410284cd077e059c4db84770d5e107c4d0447787b2277c1908a73040a49fc3bc855509be1c7c27a84cd077e059c4db82b30d2611da102c3d9000e294c93f87790aaa0c8453984fd0d4a1abc10289a1083e26da27ec3d903470b2c0038a5313be29b443b84ed0bf9003627a86f0800f0f644ef832114e60c8c4d082e50f4a0bdc42189b721521a4c26f843108ce10fc165800d000e07f41b38313094e205c4318801249203cc0d1447794da21dc3f5432187b20b2c277832114da277c43b860486430f6419082cb254211dc502849d0946294c51f884f114d11de1ec836713be0f6423b876507b20b2c51f849714a60c849ae92a10a9e09048fe86b9102a10dc9eb447787b213bc19082cb0a1a143c21f886b122a268404d86710fea0b9431b852c86430f64190853714a50c8619083d9060a13f45368477020a26dc4ef80510ce2268229bc3d9064210fc27784fd14da1d0c165850d0a1e119c2188379134249fc3d788a713be1db491386ab122a012c1a282e50c6e0d9c296c6bb1f5a129c306923d10c10c861ec891513be00c44d091fd102a217c190452987b228fc4d0869f0596128c50284e1063a0c7c04583b122ca130c35c44fd8e861c943b4432387b220ba190c32306421c5c3ad44b7815a489a1ecc2cb0bbe14dc2ef885f0596177c1ec84e70e2e13f417c84b70a5a03ec46987bd10e24b849298fa723b21afc2fd80bf080e11fe95c936288bb0d543a387450bf61afc32443e38ae2130c2d043d98bbe0b2c1ec84a114990f6616585290bbe0f6439743dda4b2117491343d98a6e138427a84fd05ee13a438e88310ade0f74263876b06aa11fc71283d9086a1d643b193db05f50f6618e8323064218841f184151c9a0f623b5c31d06460c7c1908e490ff61ef409480bf09820c3480784b6861b1d2c18643dd8ed615bc29b84f509c21c7426683c1077e0f741aa928106da151e19583b1098715242a383f087bb14dc3b5871d09ea138426683c1244e15bc18e878f2282122c24384c3021e0f743ac80250ec602ec20a822321d51e3e29b876b0e3a13d427084cd244e0efc371802d0ec61e3a43cc36104ed1e3e38e84e1099a0f04213856f0a6e0c7418f841522be0d8401280bb044e43aa3b5c56f0a6e13d4270871d063a10e408584cd04ee122c91383bf06aa0d7c1ee83ed005a0cac712843522de008c3b185ed07e245b42a2916b0c721dac521472f8942291a2efc5290596177c3c7872f094a4abc506472f859614a43c783790bbe129491380ad0e5e4abc4fc472f89ce1c5c191832109a621e43fe88f90e5e23ba2efc5df0f1f1e3c91380ad093624342748a1d10f30c7419084d308220f4c26585008f1f126c52d45df8f1e229c19f82bf01f6) (ReplayFast.packedGroup 6 0x16dc13684d109a62fcc6a982e7110621ac40a881b193a474c3c3889123121bf4323426d8e3a44847c38c27052e0b941838bcb10d6141a0eccc0b0cfe358a01bcd2725962f9401b8d0c829317340a481c4806f274c20d84d30166174c9ab886f10e221d48eb87e910820d443d38787038a0f5c1ea80dd01c2191c25a83bb24520e1c01b80c303220c1461381270dfa22cc28886f701c6114a086c41d008200ac38e8027021a362c6af851b10de474c97081d91f760cea0ecc5fd1a450436015841d0082161c3b692a10bca043426884d31ac6354c4358275244e32740ec82e505721ecc873817105850436013802b008210742c3837b0eda4a842748501021a21ec3c59227062e02ec1548016821b009c17b84e90056036428082e510de21ec65a91d70f1602ac6138127062e1afc07d82a904da04341839227054202ec11c80248b0f0104274802b004e0dec686935710ea1e1c3b692a10b7a181a20ec02700560dec20e858718c91076013802b06f601042e584e9083a134c9ab887510f60bec3b687870f160314950831718d216f48688c268b97358ca028c50869f164c7fa90df0e190106013837b008105de2b883b08083009c2e5804102ee301c173867b1abd05de1a785cb0082009c01584e905ee18cc8a086eb17e60b9c2a191db102a206c05f91d70f4e049c07d9227015a006c070807d023e089c0bb46eb89d219fc9ab887b0f160c5c15e8b388c870bec28a80c505ce2ef2309cbf3111e31422e5c02b069e0c2c38e81ab05c6010401391410c660974913821d015a0bdc05f80dd176e1e821a7c0410056009c1a78d5f18ca134c44d434f869e31442c3c4b710650d3e27484d326ae0bec43d80c50f160c5c083c2bd169501060158d23004e041c5f285cb03ce009c3a18d0d09d2134c05985d326ae21c443a87e910821e9c3c381c507ae0f5406e80e10c86191c43e8ff500820ee40618587011a0d3c3094681a45e30e2083c02b09d2348c38e80270b9606ac18582e31a1a4d5c43791d70d020bf466482390dd5003e0839287001d1bae185871d03560b8c8a0863304ba08740b586a18176489a340c30b05c604a405f91410c66097410e45cb896e172a33fc2e70836134c05985d30d024d5c25883d710921e2c3f7867e8d030b9c438887b0fd21e2c33fc65f059e220a20ecd231a4e106c61c841d0b7a1db4950465f8166174c0e3461585523eca2fecd5f108a32c2014c5ed0bca00a22e5c8331871162e2c585cb0c8d171617e8128898b349c3658cc88677362c3658cee852f17f4605426d98fa3efc65a425d852e1a347e4424f8ba6190a015c02b1b0a3494015825d1812093c013425d84ba00ac6c280271a4a17140d5821f06763634136851b1ac109b6274886f10f6475c8e9901d0f16141483d8307062e09b4678433b8056361412e8d250b8a13a417b821f0356131405f812923ae21bc2748027067635822e2c02b004e36146338d610a6f18fc8eb886f09d20cee269833a84bb00ac0138d611b0a134c6c4841b1a4a19ec27482fb05ca4d5c0628cb310de21ec633878b062e0aa412e8cf1060e4d1c119879b1b1909761588ba683c30aec2b2402b804e00ac0f08031195e0bdc46e84db1ab9078626a861503ce009c01582e90cbe13a417b8f990dd6101c20885bd0b8a01e417484d505ee13a406c853717e6286412e407985ee0c5440a91d323ae06ac10f81e103be358c05d8fa70e4e189482280bf0cee01e4a20465f80561854013865f245e00e4174867b0cf31f9c64e465fa68e1856015861518c6009c0188caf05ea0ba435d86498952237230ac02b004e0ba417b8315102a475c33d863f18a1171626a82e906f614521fcd14109ea471426643c5878a0fe2015c5c5004e348430a8d0d082200ac5f284e90c0900ae20884d5043e13a4280886f10e2474c8ee8869191a18d469388d1005518d6185851c8c2b34840138d23083634342e784e926ae21d43c386079fea2dda302c4d50a02485c43645fd8d962f622efc59305761c4a0cac19303290bbe17780e48baf358c3658cdc8b8b009c6908c391a1a13542ddc4110a9713a43c6863e8a77106c92644418c1a1f4422045379ac64e2c60545298e423de2003c007117914460038678801f001c00744b3800e1dfa221c0070ee11106003880e87f3001c41e43c5800e1df21d7c0070eed00ae0158cc880cb019405e926324590dee20d84111abd09c61768f6c84bb001c26a82f7112618d475a88150a7617148e9918924a619fc2b1887e849f0b9c33d8d608463474c79f420182760dea0f6c4b3050e231412741c385f2473c83241a18f0621a2072cf45242e1f32013cb1b09d2009c0e18b1b15da039429a8b1d160e06849ab41c3838607b458d41ef82ae09720f6cb1f04022bb40f680270fce00e456541ed804e07b40f78201963a2bb41748f6d160d07be1808aed05d207bc09491d7029507be01384d515da2c1c31082e906021c5405f828f0f6a157c37586b7102e1a4c20383c51e2a1fec93f8441162103960e18b1b15da0bdc55080e5163a220c40e884726ae2c1a0f6d22f156d03960728b1f15422bb40138763254216f49178ab7096e1a2a0e1c4e9163503960728b1a8297205443788c106261f243838d8e81cb2bb4550865f160d009e59084ef004e2adc0728b1d24be2364423853681cb))) (q (ReplayFast.packedGroup 6 0x1bae17b84e905ca036433d8d6c81d713a40758c951a3e128434f87cd10de21c443991d723ba1e1431f84d9188234cc2c3860f19a2422c15787130dd61db469892a10b2217b468486b9020f10dc94040eb85ee13a437b80eb195a308c25081068def13a417b80eb195a12843e6887123ba4ce466086eb0c1e32fc64282b309c503ae17282b9279a14cc40e84a1108e356c20891d881a7034c26780eb0a5b10c429688a681d7034c07584d309a2139c64d921505ca47f435d8815189e474c30790ca81a7034c378c431114e137c296cfd52152155409183450a3702e4152c5250909034e07582a50a3614b425080d3226e1a4c062858715f23082296cc1b0a5a326a069c2f909ce12843e6913706e20fcc0e4887110ea02fc06286bf0bf603ec420835110763064958841106960d540698c168a5b104444d42a581d6139c0d5851b0de20a9410f86f705d214b40728ca88def32ac65e8b5f09420af427142a585f2139c15282e903a2052c072901d060e31ea152cca319560a94250886f259a40741838c828de3146c17c84e70c1e1bac3b6935d2542422c2de85ed0d7210dc2fe913709fe0fcc0e492cd017e21d42fd80fb190231e4958878710fa138c1aa8c768a370be427382e5057247f429991c1103a128425280fb108e173428d83551a691bae91380bb0bd611ac7da83f08a4b043c292468188363282075c0eb114e3f5485485550c4f4abc1a240eba13603aa30ac3550b9903ae18284e70c8613fc9758f5d07e6072443a80bf0d7e17ec07d883b25620d2c1aa80eb191632246438411065e2d542cb839081d7139c32184ff10e2477418292eb018a3d740758c370d9621a4663860f1a3903ae18286431eba4bac06284e709fe21c40e480fb0d7e0fcc2fd80bf25620d541b0834b10ea20ec1a8884110de189c3408615035602ac3079227017603aa30acc33186a42ac34f80d3865e0e4c22780d30c291a066898d0708220cbc1c9808516f9190e7e283550bfa173425d8439021e186609181d98172076230ac4b507a5183e0d583070a52183c3b6935d2542184e2f686b88c1f17ac23583f10aae1ae2303c5eb117103ae012843901d60b5c96d91228a77134429d45fd89e2175c9ad835510de10d48ec4239847220322ebc4f104ee4ab424345cd89e2123413b86bf098e3da421e80bf10de020c20391d88b9713542698d6e8b6f30bc3a88c208b6b344c68584d91911161e9ae83f10bd61db229dc4d31ab514be10f81ab09e60c2c31186f505921b8c7be452582160092291c407082a0db41ae83ac82ef05dc376450796322c5c564852315b5132e1aa83b088bb0db41d840a98152043c9a24453855e4e0a20ec42508b910061558a8086f7128468e434f82ce4ca214bc63f018a183a136c59104d3128c34f8712832f16d4200407985724d3a01bc0791aba34840138031195e0b9401b802b09c20bdc1348c05016609b463194090c4a361c2778297057247f412991c1102a205c40d80bf01f6474c40087dd20f61afc3658ced240a2e940b28196852f0bdc17287e9102e0c3c15b8ba484db09a460282f7006232bc06282b9269e205440b91d70fd23e9c94a8d870b7a14ba134c4e1006232bc17285eb0a6a1d046c384ef0d76318c23586191171093626583d4843312845fe4107818a44da03cc26d006e086403c802b09c20be42738743004e041c312824d09a62fcc4418815102e206c8eb91d30fd220043ee81290a0a462405f80fb0d7e175c1949205193a16340b282b9032d093617c84e70e8609342088bf305ce220c7e58815102e475c8e987e9100204a4282918901aa03ec35f85d70e021be41948c9d0aca2e42126c4e70e861404890886f10f609a48eb91d30f1614148c4831701f61afc30a8296820f139c30984d30822190a03cc03704da08640158027020e00ac01385eb07e20d3c3a1807904990d3e2f588b908d6012419d83631f6901e62f585c70c4a087c1f884070822105c03c86751a6e0b942cd8121193909362f588b9015a087c2738f870a020b94437887510f61e9c3c580e1062e01f41548fbf0a32093463e410789ce041c269833b18a20d8c35d82e51939041e2738107082231440628f69226e1c048d5410789ce1404437887b23ae1e2c18b81bd020d08661368037043200ac013834f2812358c605834789d20bdc26982e7068d0d3e1a7841106f50d3e1a7837b97e62254628434f89a6190a10cc02b004e14d46b184d3082214d4274850105f6031443d80bf18d21e2c10f81ab0c4a0864183842319e50cee26884d31aa509a65f9826917950a8603e851884db00dc01584e1004e34341368be50542349c28d886f10e221d48eb91d30fd220043ee863d1f4e3f7492992e1187202fc07d85fb0d7e1b2c6648329240a2ddc64681650576065a150c7630c7a1a02136c5350bd6349c1f8851b10de475c8e988bf19923f740de92e101f630e435f8329021b087c0d588d6806f00dc013810d0841076605d8024821b00ac01b8027006232bc6c18d2105720c5c40d88190f0e1e140868c6322821afc01b802b09c2009c6c1853b069e2e92086c0c5006232bc15c831710361e9c6ae8041896e4cd201bc041004e043401b8d231b16301c17c8883103a211c28d8d5e806f00ac020876d26ba4a842a785bd004e10740868037083607642f982f90a4a) (q (ReplayFast.packedGroup 6 0x9fc0ab860904c1115627193470726104486043939ad623c462a436f9e22007c1b880390c4214748f8870305ae0b6436e827f02ae507c13080ad03b219342ca855506c2101c212829706de4cca1b8c76f268e0894889412b90d20ba434d895b18f5034e93a8c930d36322a05bc41b0822344200fc0d3016e2bd400f812b1faa10c45878371094a2c0c28d922686e30de456982b905ca134c274834985ee14ca095c0d3016e1c2409542a3881e1452095c0d3016e2c6457a84e90b7e21ec3c58ff3152102de00f80b71faa10c4270871d0b0e20b41df83c1009a0d7c2928276816f007c2b780d303f6161c05b8e25054604ac088861482573894845834506aa175c246843701f61ae409884c302550d162508ada8653128458242a389c21a9c2958011021e09bc1ae8093023e1c0416086ec816f034c0fd80b7269621ec3c58329068a0a8c08881fb269621ec3c5887510760be41f985fb06e21afc8fe8ac9158e4bac05f831725621bfc1a583550a46102492243458d960dc2194c0b701a607ec1b886bf0a5a007a151d1fd158102de06980b7054612949578ae68547034c05b830515d2134c9668f5d103e2b5205bc0d3060a02dc5618aeb15d2134c47a84e7003e161c34984a1259a1f3497581c907e63d7456a887110ea02fc02d80fb0bf61afc307835110762abc95880c706960d545738409065e11541c8839301de001c2cb92b2816f034c1828aeb15d2134c273801f0e3a161c35386ad09424b343e692eb03923d741f98ad510de02fc07d86bf0bf63eec8e98aaf016e09fc92f8af08407139c40a835506d1073e5758af309b22b0a00fc3490406007a0bbc1cf114d007e1a4801f0ed2034c7628e2509d213fc437887110f6475c8e991dd0f160d1497092531fba1afc2fd80fb02ee14f4160832905460a4c9584349803e0d2426f8fd5114e42a42aa812301721494283926f0d1209bc93681d88a0f3f5426f8123017214948548f110a561aa41b6835d04de01ec3ea811e8693034c28387090e0e0d241aa85cc8e2712845758b170fce2b222e6c709237e1732384c4a116311c1e1aa80d30b9a1afc1378f1f0a551736762928501f61732283c0d309d21da476284ff10de21c48eb91d323ba0d149708fdd0d7e03ec13785070a7a14ae78886188a0f12ec7d8434595ea2cb499c8b1882ef4b3456a852115c5007e00f8177114e3f54854855506aa0d120bbc0bf01a63b1428381768a2f4b7493790a88a0f0d5400fc0bf01a63b1400f81770407229c7ea81cfa08642a20bbce2509d213fc43791d70405007e05f801f02ee229c26f8fd52152048c93780b90a4a12320bbc0d302ee073c35f848d069304442508506839f3da457a8b2d0fce2b4a0bbc5f90ed214aa00fc0bf0ed2034c0bb80b901763c44292836d004a123408f80710582073c45390a9003e435c2b883b300d6101c54183e905f5073e27480bb03f616a438086ed0a2e08dc1a48261075a073c20382f1265d1c06289857106920ec20bbd3b1024612ec25c8489090e044408b81190b5241841318237087605da321c233054d17f626a84d1162d14f62fc852ba34e46ea291cae7158a47f458144738dd21b849274195832a061a18dc4a118b90b1621b9208829f46140a7853d22bd0a5e28192c101c108b620b932c82ab00a41f840d381a60a5c0aa84d509a614ec1bc8d6e82ab034c14b8f1102aa10c445384df1faa42a41bc93b108f21aa43b480b906da0094292835d04de047c160801f0dda1efc2b8807b076601ac05f840705f62dfa0aac0d31e220a5c18d84e91a2a1044280886f23ae18fc620887123ba347c1168d330d363d1439482c50b9e04a40938d31017e03ec0aa422d8e3a489c7dd80b90176334429282fd025202fc116431b88e6034c14b84e90636148c2088c591ade0ba435d452385f603142af8c7486373c442b79227015a02e405d80250636105c20885231a7e0db428c431b89d220cc280831b16a511ce14b84e908e6476427f8411099f12846ad44738156034c78882f709d221bc43d91d70f16141409480fb017e08b43b483170552055408f847306da1052239c11f06da109c2d391a122861c248d441558356189410f8155042e14ac96d829d898209da116c0ab09e23c442c392270d4e1ab405d81f7004a40441b0822c852f034c14e84cf024602e405d852505420a5c84d42a18862121423c429781a60a742678123015a134c268921508e6313ca0282970542355a239c0d3053a485438e84d309a21c1c7dd8e01102a4d0466d429d81a60a7421884df1faa4ec428d8478853b034c239830509ce190c27f92eb03923d741f9886f017e031407d86bf0bf6475c8e985fd117e4ac461282c105260a722fecf110e2511ce06987210e0247649a584070bfa10d425d847306aa048c00985cd01721492380c86f0e02048c25d84b926b51c0605c8f1101760094292870110dd1c860698f110e4247649a584070bfa10d425d8473024602ec0b547219e2221bc8eb91d30a0a3e9c970925301f602fc35f85fb0e270ca405592b106c24b6c01287270176087c09184bd028d1c1e91380b91e2202ec01285250e03475c8e98fa725c2494c05f86bf0bf6215a296cf11244e02e405d8525004a03ae1b0848c81a7034c07584cf0a5a14ea075c6f101a603aa37cc0ad25f51bde466878b2711) (ReplayFast.packedGroup 6 0x7f626381fc85130a248414393898e0e4a30ac4930c95176e16e85da8c27007c01b460f85563d52305c2e70ecd12f617b91c083fb12f40fe436989ce0da2304c5eb0e81180617386b68bef03ec15f45dd803e2a722ebc4d50bad17363b183210b99175e17485328b9b16dc09084bb0e76179c09b832b27f91246182835509e2475c8e98129024e02fc07d9407114217ec3a484908b6f048439e45ab89a613446ab43c58b9e4f0a198c33306620f122cbc78b0e6d1656302886d0bb212c43eb45778d5a1cea2b9c591065e0e52146c4e705190e8e26a83a28ae335b401f8d6e82c7058c02492268087010c913455d89e211747b3453d88d2148a100c1ab04010fd620383f488b7116c873428985261ee4144848c8a63064481f42fb89a60bea296c7231ee5148e261859e8a0f2cac2078b0e80431c7495084e100410fb61f6848c89fb0d6c2d044c981a23c2a010c02100510b1608c848d058a09da11dd21f0e761374964420182de0b8c11d81710401122e218845f87564a0222ec71d09ba20b221cc293210604442fb426b8e3e09aa1adc35b0ae21232164c4f30591100608b80f687db10dc3764047808e117a089c11311310efe27883ff07fa47441df857724b50eae1818460832b0b8c1f5820d091505d61d583b3008e05d20c3c187032a3b940c590ae87d7132434782e2870713542698c5686df106c2088c54868b106c2088b94866b233c398431f871e0e0c774431d8c7e30f2186c4a11a350bee20782da85e302b496342d98942347a15bc4f325250a0e2528b0284ff0d549a2423f8ae6123211ec4a10a650766279831c836f12ec21b873d0c26487a0d6c21f20e106667c680d71db1055e2528ae6829f13741df804d08c104ae26e843109e21b743718029063e01343a040eb85ea4f32033d1af22861bec8d8401f8de2007c033811106121b9c00684e107da03ac30c407b85ee4f32033c01f025613cc03385350a5e18840a7807b0072147428391f10e060b5c15486bf0dba09fc0ab82610d26165420388b70a0501ee2fe84e900f613fa0a7c0a91c4901ee2fe887110f647743c581cf05ee01ec9e68ad080f7469c2d64067803e04ac0338355029e07ec0cc8485091a12ec26384370dc614ac049811f035a01ec2b78029076249541f8407b880e13cc3b79347047e01ec05f83eb0ebe0bc40ec41ad86aa509c36784fd0765066609581fb01f60adc1a283290262103c2508b14829f019c1aa801f09e6053c242848d097606642b7835d061a489c19580b9098611720ccc12b00ce007c0a7848508720d54246820d033207ec20384c709761c7c9a384e90a0221c48ee81cf05f602fc0a3875705c606b41b6861924fa01ea0ccc485086e0d54246871f01ee4d143ab833505c6477c327414f8256146c38982b680cf007c09584f31c4a0adc0338427036e1b74371814f09c20664014852b055a0d848e641b7803e109c2799141029e13840cc92270a564cac1b08282829f04ac71282d880cf109c0958e25056e007c20a806706de15bc1ae9227017206da033c01f228204ac71284f303f610541b784e10ade0d7491380b9017608f41f6802506c2124426388a10f9602fc30080670986053c82443ed89e610e49ce849124da0fb485d436f8ede17e48d391ae856f007c09580fb0a3617f49a381c905ee0c0455742b18562100453f42b1856e0ac456042d98ede109c20a91a083b313a4997412b803e13cc095851b03b210c47ea848906aa05da029c099025e014c30e851083b304ac28d801f09e6489c0ec8523003e04ac16c835d244e02e42b7851b0a6a138427986e7061a0cac261845d06aa3f1421a82c30df21e9c40d836f062d148e00f812b05b20d7491380b90ade146c27981b703b3122c246843906c207620dbc51b0a6a138439284f30e8606dc36e86e3061a0cac0148531098611741aa8427082a466c8cc919724d616ac2ae85dc88bb4d1424484270872117211ec43709220d84012823d24d9146e087810b03b2489a16cc01f025614d4270852b021e15bc0cc836105b2019c9a2848d084e11561f183b0872713cc3c0435d8bca002c1f843238942355a0ccc4e1033218b41f88029061a0c8a16cc4f32562101436e86e3077e00a4156412b803e13cc09584df1faa229c8548177067a048c05c852525563fac938835d0a5504ae00f84f302560e4c90a852f05b218840a680a91f8a10d425290bf24b902a6212835501510b6600f8f110726485409584f30c42147401c82d705b247c438186dd04fe055ca0f8261017202ec0ec85950a4a0d84203842509123f1426080bf05f50e4e095801f268e485428d839308aa0bec2af8515018a0b94610445582561dbc00f9347242a146c1c98fab0a460aa422a852d242a146c1c9876f07d608947c6855f018a401a22ac4f30c1611543af45238256007c9a392150a360e4c291452d844a441a291d21524b9146e05b84e90a0221bc8eb863f06e3128461b436f894a42fa095c01f06de0aa41b8852f242a146c0a6850709d244dc27f80c510e221ec8ee878b0b6e04ac2d6451ba42a0aa40a68507009e30941578c148a0f00e428e91f108ab0b5c8304393883610441c9437186e2007a1b7c36f25fe48547ac436f86de17e406991bb0ede451c00f814d05850dbe00f836f08aa00e4310851d23e21c0c16b86bf0dba))))) (q (q (q (ReplayFast.packedGroup 6 0x78c1c186930d620d045da86130f2e406c6208c25007205ea1c1d0a91512364401541e38e4a1df461b8613155e1dcc61a403f806a1c9426a803f0936129425080370c26078c61e8c5d1576312c5e0814b0dee068c9c5857083c7088c392876f07060dc40f18ab487071c9485488a70d2644fc88e85d1176a0bdc3da403f89aa00fc2ac8c3c807f13a426a84ff10e2477401f82c120c61a4c6c790b70b9e30d201fc4e909aa13fc43891dd007e21bc8eb87250706184c80d8c25078a30a21c1c4e90f0619fc549406d8836214201ac03500da0e0c24d84a50942319c6268c5f03464abc63a41a389e61c7c2188f1109be4ec43bc801f0036133419f81a2870707141bc83710b420de42508c61212e12841bc84a5188a13a400f84291776076e8908815080e1242036c03500da076c61f8c6705ee118463a83830e41118624a84ab03ea118224ac2f703920414230c73b185d076e0ed84d3095600dc0fa909700a230a2214c5431775076e0ed842909d213fc43d878b05ee00dc3908ff316a510a60ed82f703921ddc2bb8535006e041423041db9872076c437877b09a630d20edd1d723a6406c3cb8c250aee3102036c03500da30fc00f8abd17860b9c33d8c5680db01b42d08379244e007c0ed84290bc611865d98781185510a684b92cc83b72f143c08c6080db16841bc8c37188213449668c25058208cc913801f010100d601a806d038b126c01b406d806a01b46388c3f157a138c15e8b5080db13a401b806d187a071427f887b0f163fcc5a741c5895613440fa8c5d00a21a8a036c495006e13840e281db00da1abc34a82a909c61184556842903e901b6274909709fe21ec036878b1fe5076e91384e10582325c18d81db0e5501b601b806d020a2d0a0e2c1c500a219fc5598aad09a6103c3c6467f89c60dd4159887b0f161dfa0e2c2f7212e071435b8721041e0b9c5d9831b1789168e1ba83db87b6150a24ac037155e106c4288f6b188221bc8eb901b184a0c6e1608233244e163c12d84950146168a01ac46709d200d46388c5726ae21ec3c586130f3500d61bc831b006a1db400f8223222500d61bc803506370c6c00f84a1038b30dc55a8c4f0cfe2eea01ac3790dae13a484b84ff10f61e2c00f877f05fa4bac0e4805b01fa00d461e8883178100d643d878b084621d43c387a710e221043f4896f186e2abc5da8c35016e02cc06085d30b8207140708ff5006a14423c1cc3f09aa1e0c3c7479b987e150c5e1478f987a00fc5da477f8efe30923c6c10502611df6274877c8f030b9c26886b68eff150c5d9477d986e30fc7a380e48d03104434047778ec621aa3baca8316662dec3ce8b7c898b1b24262472189361c823b9c41114d11dc617388668e9b126c7e547218d923d72360c4a509423522315c4931ab50df646583c4837708ac17588170376200493343598d82202496c41bb8e2a205440b828723ba06ea0c9c31f06b1004600a80110229063e0c9837d031a063c783437d9dc206448a64193a09642040c98eba863f0df418f876086fb0df41c4838b1dd90d661ac8ef88bff22a48ad45cd8bda1aac1f845b785ca1b2c93387ff20f50e762518d02809b1d8c190839d009916c615c939a89731cf490f854f02f50b1e171820b054d0516163814482c7138489c816288eb11d47c7862a88674b843a688da87b30c849949293097200b2026c3210ec60f6402685e7086604da2d0c7630eea17322bbc3210ec616dc93d86e50aed0e463b685b0846308c439041ef89ba16820d7c2330dca059c09081ee8163186c043c1af016101661c88059010d170620593c4810f0ebc04345b1a542472c9ae43b984520512053c2b9014d069e1dc85ff0b82069c2d84765828a0b1c25e45a18c361d02219c167086511a623487650b41167e23487650b3d04d60998135050d1dae1f284868ecf1a7417688c88d37176434d4729857a0c4234dc4db0d364f1c41587288e5f0edc1e941098b7a02b4084465789de1c5c397935a81933aa406445f3857a05622d9c4db0cad065e39e921f0a9e17cc2d9819681933f747d392e101c60324365800e8ecb17b42a487408ec345ac8cb83851df508e60d5830704711b5688881d70da91d7e76a90ef070a442232bc2f50cad1d6e1078d0a8eb32b6420d8ce08eaf3afc62b474986de2aca352c4d5278516de3b183210b6e0e76289839c83e70c243b081f3054d186e35286ab04a115de36f8167026e15da1cec61b073917c68ee85f0836306c401243c391820f0c463434f86421d8c1a785e7243d1d1e25c86f48e770c2428e473987e217b42f2829508660942290c6931b1d139e16e825e85f33c5423042cb8b2a2ed20a5c2e905f2139c57c85210296205c8e991dd059646220eccfab03b21dba398c2e705ca2f22397c4290ff9098609082608e4f0ba47b641478c66051a302c4110c091c8e1db80bf0bf6051a065c0cb15e51c868e991d71fba1c9c07d8d7c8e370c1c91f420180060802389c763056d1c1e3c38ff48e07103c9b746fb8ba6103c37d87ed22351bee26988471026464a37cc40f08222aea378c40908222a6a344c40908222c02327c5fb07ae0edc0a3459589a61652326c35508790d7e26e852d06be013441f44c786960e4221ed1d323ae13c421e8fdd25c2131c3b9464b89ba1c6a30ec2e705d22fe20dbc431036d) (q (ReplayFast.packedGroup 6 0xac046836707c210c444340d18ed218d43b7408f89422dd203ac2e71679019e18b901b16c1015e1738b308023015c0338011244e020411b802f26ba4a8412b813701a20582031cd7700c612845cd40638926503c5b340118022015e07a8067022a489c270876d044e0204395808f05ae0b740318f7c8023019c08f80fb022a00441bc802f0ade3804913935d2542020435686a704ae04dc16b82dd027201d410a81eb0cce3cbc0c081b500ae450a03ad2db0aea3b4c1d88b63036a04c2008c11500ea004476082d7046e08d416680df0d5a04e208ac2330102489a06fc011022a3b0416e82ac80df4b6c2488f9280cf048407a8769023e019c1138075021e01bc22d92db1f26144c2bd8575095a33540af80490762048c213817e80df047c090806701f603d41f484e90eea01dc1a2806f0a0101d60088ec105ae08d42cf4067823e03d43b4812100ea043c033862501be07c40b0818719aa15343e3866d02461b3c3fb40df88b607447c940d18aea03442648ee481a30344805905281a30634068908880df334c4374067823e01d403393b11ee2137c45382df00961494052882c80cf03d409084e900ee047c03a876902860f84312806f05ae0b7411b81f1043a037c3aa866d0cc24a5c29380670396166c0da40df817e1da406f835507ca17442d9818081bf0fa427481f923a23b0c203842501be17442d981d683f31da42d486ed08763cbc76985d083e313c496d81ff098213da037c3e904be418480b868725023f140da806f0746448416d414381ea0484274807700ea1da4312814305ba0f7c16b8625042a07462ba8ed10ce5050e278825f0102418480b8f3102861a1c3b5407795022a0c54881d1151d01d608f80f50ed204840088ec105ae0b7411a859f022a01d403b82ad092a195432d93ad1e261742090c23304f60c1c07a876904be02047b8811f1e660dfc359812320c2044438d92771e5607e41058209028604841e8911c82431da433b86731f4a510a07ac1f1066e0c2c91384e1023e020416e8237046a048407a8227055a168408a459f80220454760883500ea44ba19bc635268d0ab641a833683e308cc0409227268e08cc2bb8f710b3d0486a1180f58c5e18a40f8812101ea0ab22b8c86f10f6474c3c58571117e2f4c2a18cc28ae315c466c43e189d20fa427f887110f647743c58b5d05ee0f8418a45d189d22d8c5c58b7103a22e322d9d2591099167e04090610e8e048a177c2ef15e515fe11387f28ae34d04684456b89a2185421587948ab31cf433187408a831284685453189422f8a0c5d09d1dae062c88a451d82e2190a263c70710e912462bf848c85c30c2c3a586dd05c1033606680cf092106260d9812082fb444436a81d702fa062221dc43b04c50b861708f7c80af43248d4809900ae3bfa256d1190a623b620d8c1b10fe512560c38f6f02c11246913854101010fb61f6848886fb103c1be4479820a3eba230cd81281e33a2228c4d30e4110062b581c885b7093c9668bdc82f7128458b4013806e0b6c16580130802184c2288461086242a426f93b10d621aa40bd847888c3134c2dd8f830d6e4afc25085b3162d114626985bb09d216841bc856f244e4eac1d68e2509fe21bc43a887b10761e2c39b8a9f0de22aa454d8c47087a4bfc19786ff098d100616d82cb0802004a216c4a1094a34d2200c4e90c261004218837909be4ec430e84790d76068c7628b0d02962c3a200c4e90802187435d8b0d01ca2c12200c4e90ade489c05693ab075a10b420084d103f6223c5f8442d9c4a10d44194401809e18042ee43ad86aa109420083ac85b70b6c1658379156210c485484df0c264ec434980ad08f2068c20185bb15e624bc54c4403a55e345216dc2cb0026426c20182db0b76184c27482ef95320bbc5754403a1360b6c2018d1d0942108e0278af28807168400f840309422bac31e8be28807489c0278af5259a178c56a42dba136342c250804f15d1093e2508c02845f096420142238836152a0cbc697085a1b14117868280270b2c01b801f0446065c2fa876f223a0f440628f8d0026498c9d8921508a2152a0cbc01f09c20de491380ad2756065c18084e9003e20cc0fd850110e221d443d88410f0e1e2c127842311061b5c55282db1551093e5788a9915d2174c327824e88a313a405a841b23ae205443784510a861f3460044518f9a346a211c5011f3221ec173878b08462a5a214c04b078b02f405293a4832f101c20a84f106aa0efc0cb42cb806a305401a8aab05962ec4309849b09d20bdc1e28c210bae0af45a043c5806a2aac1658bb10c26126c17b896909c230642698411226e07243bd87210186030407f810510e221d443d8c2318261e9c3c584f50a6a0c2425c8ff3183e0f1460d80b18e721ccc05843c58a6a0d44270842b096e03841c1851106ce16442cf8427232d0e0e199803308a10b2e01a8c15006a0b9c33d8c1883c71be43a4417b89e2066c054403f8d260cc4227403985ee12b201ac035007e00e40bd849b05ee078c01b90a90d261ed20f1c49b09d20ba407287250c262ad45dd86f727161d5a0bdc03509d20bdc26a814b09fe175c43882a9056647746c7869304be418c16b851d186100e601a803909360dc461a93b1155e184c0568411059500e601a803f09d21c9426a84ff10e2477443791d323ae) (ReplayFast.packedGroup 6 0x4c01a93b1015a018c269849b00ad018e00893b1015a3f1c2de8241000a004c01a80630d1603640288cc480c700441208005002603640288bd480af0c04272804f09fe072443881050fd22b5494a8a968023015c120800500261394233803500c60044040406380c6404c44785fc8103090400280350026050c160823300ae139427f804f10f60bbc3c5825f0e6e1a4c3ed8aa680af0904002801309ca119c01a808100ae280c44781b8810309040028013006a050c160814709a202049138c97015a04fc0af8aeb02a620cc20d85771a35057e39b930d0ee1054e5758d1f0297031432040818102051e1208005006a004c0a1830109ca13fc027887b0f16051c39b872106362bd20a3c241000a004c01a831b028d050e272814309a2052c06c8adb111e331a0a5c0d917ad050e18084e5039213fc0278143020a21ec2cb8ad4828f0c042338057009e1c8455441438602119c02b804f0392041454b41218936358208acd2501b2333a07acbd101b22f92074c49b022a338a06fc003192d036624d8114819b334417e940f020a20a468f408f85ce071435b408585ce0bdc27480d90cf60c8a040c4d109a62fc203ac72306ed019e574840f0ba60f5c1db814680c713542688c0280af126c10c404997da2f94017c3050e41002627986f5056e188c33a859d05c100160028009005e3f1c3578f1903a500be0028009005e489c08e808100920b5c16e82372796089c0f582cd0d5a04e410e92db1f7205d4333866f2541012602180cc8023126c01540098012001400884df2762045c031401180120044002802f0372404c7e280f51e2202541b6833706aa13c40b583c105b210141fe85fb07e90026008800500122bcc54c804509aa13a427f811d10e217c45ff404589d20bba004c011000a01f4004802f276204740568bff0d260a5c2088d1309d2135427f886f10e2474c8ee8341066e0122004c011000a00bc8098009199e4b3419b8d32801313a426a84ff10e2477443791d323ae00140178011066e01241a0869300ae3c4408e802f1d92098c27382d7008a00240b585132796187c11386250439015e01b901b01d101265e8905517d900be11982c11d910046002802f1f06004417b8049276204740408bff04661a4c18a87b5102a2b8c8e9849b094a22fc0158b0103462cb2024c02f00220bdc2748f831c4a17f428a8315080e20548eb8505025203ec05f80f7140500be002802f09be4ec408b82a1038a0042017c011093600ac90a84e905ee012412782e70a8600bc28a404989d20bdc2af82e9062a00be40a91d70a0a04a407d80bf080e03dc21a4011800a00442ad88ab0d6e0af403a40118b1a047419b82bd0ed2452a002c0110582046400280571e220de40248067005e023c7e282c10b320482017c06700220b0408c800500ae3c440248379055200bc2b084e902320aa436091ab017e0d54162829c805f00441608119000a015c788804900ce0de41548085062e205406f823106d2089c0f582cd25b60964017806a81bf1284675408589422d9a033c0110582046400280571e2201241bc806701be0bf40a1808521364b32042c4e91a3e2bd426880850b7d050e5bf901f16e9037e2748b61198e334456a84d10b7e0c14042d2eb0b320212033c0110582046400280571e220124274837905520c5c8d58815103a211c28184ff0b7e1634033823106d2089c0f582cd25b608ba033cb1909c6035c6bf802f1e090126913830b0b42006c113806f00ce05ac31991410092085437181891371019e113830b0afe06c410b82dd03660124317826080af0044002811905820aa401b80570dde019c24d80df08f203a66638cd109a2131407440df81be0c5c40a881d23a6211c30a879719d5019e2cc886a80af00dc91382c100ce126c01b82a900ae50248a082270bd21afc0a182fd020a10020a1d1350d45045617e810503ea12ac0e440dfa2aa406a02bc05716c2083c5ba405789ca163417b81c90a66041402b406786161ddc7e386af0a7e089c23282dd046e012c2a89263042500160088067000a137c9d8811900c7126c150802a800b09040088067087e0cdc3b4806302320b040f38e891e0a3f7c80a8055000a1eb48f280df114e42a466a8255222649040a940df8dde00ac8de810508de463496d816d2199019e00883370ed2018c08c82c10552019c08a81211f8a037c26a84d1094a351a090c4f1023212141aa84bb086e12341f681230f7e0d6c380804900d5037e17b80df0e124afc71282031105037e274831701be46ac40e8227017e211c31291d908fe0a7208ac011055209041608063066e019c233876902323c147ef901501c600cc07887ad05324ba490a82fd09d21da445584ff25d602149668af4810b3c1404280d7222615c48d08425044d019e015849b00ce1354268846081eb128466340df89d20c5c8d58ed9103a035c4bb40d1820a12f2033c4e509fe21bc438887b23ae47743c5901b1fe6331c667826717a1018e008811905820aa4068922f00ce018c9d8849b00560236453804b00ef0afc0bb406389d201dc1f4808f00c6037c17391ab011a145405f82270331037e1f4824f02962cfa046c62509d20c5c8d5881d017e211c14e91d906aa06d2033c4e907d209047828fdf202a13fc02a80e3006621bc43d80f123ae1e2c92480670f22))) (q (ReplayFast.packedGroup 6 0x38406e80af0266030c28841a3992200445aa40f789c21c7484d800515862bc417585d3081e12dc1eb86fb244e0edc557802307f1014e2b784e1213613a427f887106a221bc8e991d7006e406c0298797034603dc5758cc71a3e16ec0da41a395ce330c68485bb069e30ca07bc0f7065e32543b1917880a715bc84d84ff10ea1e1c20a84271cde45a40298d011a36174c4034053813213fc43a87a710e20d44215832f10962b9c64383bb096e09e40a080e101ba03b4029419d8072426c0028ae91a160684274804f0f9a30d443791d3034606740e68713019a34520e6c039000a06840d18ae9033a13a468587cd10ea1e9c84d804f186a15bc1c880b7096e2ba4070807d06aa11548a0419d89d2342c3e688730f0a21d43c3886f23ae426c0278c35000a33fc116819d0c6e1c4c68a8305113e2bdc7d386c7018213c40cc8656833b342c644869f1a220e442c884f306161c2c0ce8644834713a468587cd10e61e1443a87a710e20d443f4886f23a6426c574804f186a00140b184e119121a7c4e380370eb609e43cb856b198a03bc0768d150612489c1a780ad1a2202dc06e81490182030c22184f51046068c85a41a19562322468984e9034103960728d05190e174c207869f078d06d61a78c3682f70264349855882eb1a7c157835881ef1a7c9b640cd860a1072047c40f049a4d5a042c0cd1a4d00e600280850072023c0ba403989d20214269817b036a00dc07b80390a0213fc20886f1257e2a5c08882be81ef0b9407b41b585ca06c6269817f85ee04520bdc4d309d202140028a950822140443d878b1fe62cba047c2f709d202140028a9d0e622f2404786bb05724f345dc84bd103a03ec423817b006e10c41af827682f719c424d8bfb06ea50245fb40f789a60bdc27482ab0ea212f440a881d01f6475c42381290a0202fc20380f70de105b60b6879e82eb2f243f38bf8811f00143988bc917e213440ba4085811e021426984e9068e05fc3008543102a205c40e91d723ba211c282886d0a0203ec0bd82bf0d1105fe042834709a60b9c151808f000a06c430081b50eba13a404284d3011e0d1c00281b105ce18042a1881d108e140420382f7102a475c09480bf0a0a03ec8e982b902fe3eb48c485fb08ed05fe0bf82bf0e1106d627482b902ea129425e8b150bee2bfa0d8c34709a613a40d88815103a475c42385050a021f3407d840915920afc56241b185ee015c53f40e589a61024197849f01ca21c427d84b1095e0732072c84106a21af2042c08f000a021427482f701ca42a4453869324de1ed41738ca305724a2425e40e5800a021427482e7242a039430084a1036105d617b84e902e906c63f38d5881cb328c0728c9a810b023c38e8085114e10a4913408585ee13a404782e7000a02140d881b509a207ec9e686bb102a425c389853b087a0d542168d35082e0daa0dac00505ee0b9c30081b5099e13cc190876325424d742f383150d720cac40a868723ae0ce20dac42d09d2076c2a1408589d2023c1738005072206c404285ab03f60ae435d91db09c612f484b80bf085a03ec3198355053902163008085065106c61738c9b09a218c20a3c0bd014a157208ac4e50369023e08a84d3011d0456002814703a6051c173800509ca045417b81b10fce06ce58686bb18ad06c627282e7194613543a64115828e06c408a8005268e188c0d984e509be0ae43d891ab080e02fc8a08f15075506ce1738ca309aa06ca0a3c1b1022a0b9c0029227006e02b427281f505ee4eac18a8815103a475c423901b028e01340eb414789ca0b9c0f8814703f21aec1b78f6a83f32acc49c868b080e16f42be81ee83eb0454a048005022a06c401b84df03e20b9c2728161028e0ae449c91ab080e02fc2be86330c360be20a3cad9028e33820f8cca1158e126c2d141d798521aec56c41b1836200da0e9c6791ac106c60d8921503a506c601b81b109a6074e17381b283970c843b1935d259200b48f841b389361ada0d8c2f709d20454173800503660cec64e81b1113906ce17b84e905ce001424d81b31f96425c35d81fa8367126c270860109a2326c06c82b919b60d3c6ab84e303f5045627481cb006e045417b8543102a474c7fd800505ee150c40a91d7025202fc40e884709320b9c33d86bb194a06cc62c8d3f09361dec7b58d6f06ea101c06b81631ada189478a83ff050a1de40a0833d064e3ada08ac1cb006e0b9c00285430cf6207442386151ab6045464d41cb800a00dc1ed81cb038a07463388ac683972c3c0e2c4d30ef506d624d889c83671f9c65241b18942354a0d1c3670b2214f4134824720ed06662d7860d077a228a0c6c1410576428a0c4c3570c29061e1828301188105fe141889c82eb0ae411e403985ca00e20b6d1d723a611b47ee4161855603420a9c309054d053e218814f08b901ce27280731a65051e24d87ce8287324c2da886d178d04563388d528103109413f40639a120a34661405785ce1ca2008c5d3081e131c27d400584820014009849b00ae09040088005002600d403184d509a64ec40568bf901020b0464b813f02be2ac2040c4e508ce045417380d90d762b8a031c0570482001401a83010026139402784ff039221c443d810523ba1e2c031873715e62b541cb834080c72a5c54c8aa70a422a2202bc0111f8e16f41208051000a) (q (ReplayFast.packedGroup 6 0x12e2022c591065e014c047804481970a5404381ae815f124c2b540a989b60df2047c4d70705014e2518052809b442c02640758ec60f62039c2f7030d019e1658c1c80270904009406389be145a02cc4f10151014e2058572809b0b7412e404981b22b8a022c059072900e615d86908023050415d9052801f1e5c569400d800a00e40068be1178e134c274800f1532104428088711082477493c8beb008a2f9424d8010808b489c05684d300c50046007800d007200145e384e917c22a6420884d30a0221c48ee927917d6058c43987850b762ed402480f5009a2fa48a086bf00221c2c388824b04923ef2008c5931665003e01c800d09d22f842698005178e2f8c298869f001e004454c84110b76454c3cc8bb510de21cc5f587130f0a2fb421e8b3306aa0aec3488bde8023003c01c800d0a622f8c2748be109a600145e38be5085605d45e8801117d6138454c85bb00920d3c5da40118d3e134c38a927907861e62007c00d00722f842698be309d200145e3853117d2103c3cc8beb22a62a642dd8bb5072221cc3c2869f22821afc38782bb16650036002800f001a13a400884d3008a02cc208850110e2210424d8067006d01160028039001e0034008804509be055c24d80370862117c3e292af15e9011626984e9093600dc85488a7064a0cb402280b308221404438884100a5011657885d3081e3c5c04784b715e50046006800f09be00e4002849b094a00dc67f90a90862229c19f83250022344422f87c50805004657484e90f3a344c1e29226801b003c002801109a6011405984110a0621c4420800d00cf42a44538325065a014e1e983b727490036029801109a601142dd84110a0621cc3c288750f4e21c440087e910de474c0598595001e00e4002803701b21e5c0338c3f192601cc311830b001a13d435f8b7d057616243888d070b0a10940328f3480cf10440598067009a1d8c9178c2480cf058c26f8c9516fe05040bd81e080c7229c196872f08b9014e00780390022011405984110b2a10fc0298d2f000a058c6488b7b0282089c81b40538822140c43a878710e2210405985d30e060f5496382970b1621f409940458022134c0078039000a2b0c27482eb09fe21bc43891d323ba032c91380ad008a2bc402980370f8a0e7c57a405381b21e5c07b404589a613a427f88750f0e21c442087e910de21648eb85d3081e1bec04783d7155e0cb425a83bb114e00dc4288af522821afc238887d06ee071c95d82cf025100460078039000a06849138011008a00dc85488a70f8a1aac02586271a29011657480d9198a013468a830510a21b2439084071ed2115c05f80c50696142461a4011801e001401c81a1244e006c0568ae91912137c05b8503258e21bc05f8011215210c41af84f10a5a0e7c355848706563452008cae9016e140c43888010fd221bc8e980ad106630d401b80d90f2e331468a863322821b9400880450d2649fc2328f1509820cf43e9404583c22dca008c42706c9003e01c80052136003c0dc8fc506ce13a42a084a115d6322c20885bb0c0a14041b8837b10de21c443a91d30fd21e9c3c38011061a1c4c0334011882202cc2e987030285003e01c8005033a003c02280d3016610442ca8503192621c43f488010345003e0298467033a00e484d8005002213a427f886f23a6003c03181cb00cf033468f4063833a001401c909b00a6004423384e9001e018c05984ff10e220043f4886f23a6072c033869f03c20d5421e8b7e80cf033464a406389d2018c3ae8af480c713fc43791d30199003e27f88750f4e21c443791d700ce003c680858916e9003e20880b306a2072c03a869f01da3abc199832f1386018c68482651fba3e9c06080c3001d01d6643858916a9019e5618aeb15ce1a7c204832f096e3aba008c00502c6014c0ce803921360e4427484ff10e221d43f488410f4e03941b380670166104403a80af1a36174c0088143811e038406e8149026502be002803909d213fc438884110ea1e9c03a82eb082202cc439878506a221bc8eb869f1d5e0ccc07680af063a1c648a084530d4503b634f842f01da44c203ac411016632442e983d700ea0372033d09b09d213fc438884110de475c5618af105d6489c05686fb155e019c38c80bf0b8a2b52072d09b09d213fc439878510ea1e1c4388351082a109c04c814301ca340468d85d310f9039605984e909fe21c41a8884101ca00f40e682eb0d3e03b4757832f015e34120e6c0b31922321c2e993c682872b0c5758ae715e21a7c2c88653048e09a2029c19d0072426c00284e909fe21c43f4880123ba21b402982ef01a6050c05981a383c22df2029c039213613a427f887110021fa443791d323ae00dc0ce800500a6406c3cb80f70166072c0d18d1e839713840e541a3992a1a7c0f08b7e81ef2b5427c8af480a7001401c819d02c6014c1b3909b09d213fc43a87870f4e21c442080f715d6346c05984110ba600441ea858b01c20374099c0c3116503de0028039213606740b1805306ce1c741c884e109d213fc439878510e20d44420886f10b2475c01b842b01ee02cc20881a305d61a7c13c856b01de03b49138023015e0c744f181330792212c16893910182030c8a084b30d7e20e40dac70b25fa3d32099c3d7076e0fe2057c411016613fc43a87a710e21fa42e980110cbe) (ReplayFast.packedGroup 6 0x124c438884b25d6072439a83f306a2477404e85af00b603fc36c86d3006a01142ad8b0d123a00fc571404595d22b5447a803f807e2a2201ac5fd039e156c35b82e515a1004e0ab802b0bfa006458c8abf165a062430a849306022b4c43881c923ba04145728a890a422bd2003c157006e13840028019001a18240398693000e004c0a590970e41004e00c807303f61c82003c15709d2006429d8d7709fe21ec3c58007009e03a2003c4e9003214ec0ab8d7709fe21ec3c5803700e6072407f92eb16322c3c57a8923157e02bc0d6807b018e0ccc00387ad01e10016024803500260c0400280450c7e14dc3e188d91ff602a600c8d6c808b0014024801300322cac01a830108a22c2a002c049006a0014a0280b0800b00d400984e9000a0114a0782fb20ca236442380a91d8a1dea054c05115b10116002801309d200640548b2d00322c3c7b682e9008902a600c805115ca2c3c283810503050016009803509d2001417d906511b2211c30a8b04800b006458c80190026124c2748b0f000a2cb40548044800b006400984d1006a0c0424981c9020a2b9416080050032138464b85c90e550376182871709d21344249842b1eba4bac1f9884b0db203040cc4049809203740f1815701da03dc4288c5081ef055c07b80368237134c18284e904e503de269802e81db006462c8c7309a60b2c274801900e6225c62040e98596006403d8c4081bb055c0628537016250147b486c91abd02c631f87c10f4e031429b80191ada088c20d853b01620372053c4d500321ea43908ad28093055c013801900e6011404784d30e42012455f408f83a22c3a024c157004e00643bd872110f62b4c3c580ea808b006457a8af115d20bec5574019808a006431a80a7059603b417a8045000a184c272849b089a023c02280050c26029c165804901ee14dc0744049808a0014309808f009203de02280190a6a0012076c0ed09aa023c05382cb008a0014309849b009e036456a40ed814e0b2c02280050c26006429a80f6811f011439d8018808b01140068019003e0136026885c808b029c165800d0c260114076808f0a6e23c4651408f801a029c1658613008a023c076c0a715862ac40d740458a6a00660228019066e011400280190e3e0c2c41b885d003e1a840b580e4808b048400c80a702ae00dc0768ca1159e104402240ed801a03b49d880ad0032055c08d82f710ba00dc272805301ca02fc8d582b108361602076c01910ba055c01b811b014e03b424d8157226e02fc072d1410c66039208dc11b02434d1c00c411b814e324400c80a71586106c0ab8c8d008b06740064019814e0064022811a811f023c568411b801a184c00f811b0ef6134c26a8ec502420dd46b5411b85960034309886f10f6475c3c5834d051e0c5c15e8a8e808b0064053800d0c260114269811b194216ac02880d90d45046e165800d0c260bd408d81270c7e106c8eb886f1ed5049e26981fb00a2036456c411b89a613a456380ed018a106c2c080b1815a4ec2022c0a70596003430984e900320bd43bd886f23ae0d3480d812701f6011456780b115c1011605382cb05ea13a443791d70252031c0068613024e03fc80d834d10f61e2c43a8787107621c41a8804510f61e2c43791d70c26406c1a6831b1fe62a02022c317014e003430988eb158e2b042078ff30936014c564842b008a05ec34987050259006605382cb001a184c2748133156203dc3bd81a310de475c309849b0c26029c16583010236406c975812715862b5405f80fb06120b040bc80191e4103de55880f6835f126c0274133835e029c165800d0c2604cc05b8f6b281621ba0d7c0a7059600340ab8613213606e405380d9009e2b0c18d8ad4835b1854215849303b9068e5788c3d016e152a0d0c157006e18542808aeb0822342a0c3d1410dbe1b94319835d10ba08e414a815502ce03940b58557017607920bfc30b0e3e1b9c16382c8814f00340c38157006e05fc05381a109360ae427184e10a1e036402986a28343029c0c3817f02ae00dc17282f701b20454269805315b1061e0068157006e126c272817f05720b9405384e10a1e061c27185ab0691061e24d84e505720b940fd834882ff00340c380a702fe055c01b84e10a1e02dc7b5886f01b2475c27480b50342067624d819c8343014c6124187801a029c0bf84e10a1e02dc0ab80370936061c0cec85d228218cc07280bf05e2489a0c3d09b0936013c270850f0ef621cc3c2886f23ae0c7461b869f0bbe2d120bfc157006e126c2708ae9001a134c287877b15e221cc3c2813315d61a7c2ef8a8282f702bc199842b09a61dec439878510de21648eb840f09360c040d393910b06016c06384b3107206d40bac6c30d9a0cc20abc01f001904ce00680d900a62b52026c30b0c4603340269140814f029c006801f0f5200da053c00d02660b9400f80370572126c0ab817509a62c3405384e3017e06b46b54175803e050c01b415785ca13940a184d30365050e172817e826704cc61f830b003e21748a08633268e013406641339562007c01b80f78936108a07ac6130019006611984f51e66059c1498019010d03b626984d119350396026844881a718949b240cd843e482a065c2f50229029e27482f7014d01d62f58763047601d2058c2c10612032c790408f8936156a029c4dd0162)))) (q (q (ReplayFast.packedGroup 6 0x1c94184800d00f600bc2c782c10bb601fa017c00505d200bc5664041803e0034042807b00b6001417a8cb9194e14d49d880ad009d007e006804100e60014566801f18fd0106020800d010a01f403d4085801a01ec04280050582325c09f85530062489c55180ad02bd02160028bcd159a0b9c0174041801a010403680050e4a10fc184807f00fa323a03fc23305822a24830829f18864f74790407d85ea230a03dc00515de00c46474041801a0104036c06d00e70014018820f15bd01b6002820f18fd0106006800500b6010429a8cb88083001402d8acd196e32e464f80c5069a1f043d3804080b7001418d8552809f00145668cb7193e031420984ed0b0100d626c8b12801b003401a804f09da001417684630d76136c629404f801a00d4002804588c6136c5844035800a003461d8aef1a1e0d3426d87ba80430014577400d800a00d4010800d18da00142708671083e31bc6168763097100fe17a930f069900d6002800d05ca00d4006803f05ca00ba01fc0050042003401f8671164d00fe3b184e1000a15b425c8ade804300140108c6d001a00841728005006b2c94017c4ed0d7500860068021000a0b9455c82f709da0c542b691db102e206c40c8c2d01861fa442087a70f0e1e142109227000a2ae463580ad005e316c0298bbf18a605242e9841310fa02441ea88b301c100be0028c6b0d3e125c2ef8b4c80430034010800509d60b9435d81c316450086006800505ca13b435d80210ada2b7a010c2e509da1aec0028b27000a2c8c27682f505ca0c5440a881710320ae41a88785097a46ac07f8103018e00845518b0905ea0b9418a88170fd2174c25b929480430014488805316122c4c26b81a708563f8434f849702ea113a006c005001a2bbc0a58c3a803f031423a4019800a026c5774017800a343c6948c3b082614e2006c0051a56343c6968aef18760314270834d0f821e9c20f8ccb09721d8c0208d28800f0b0464b80030e35001607a800d000e005c26984d109aa0064a07800519b6338c662801f06c619c463c401f81ea0064a07801709a61d644284005800e006400b8005001a06ac18382850042007c10f901d102a3fca00fc0170032135426980f5003e01b46b54021800a003400380171562426c2e6800e8033005c269800d01ea001400c85cb0a76173401080d919c90086007800c802f03d40178016803f00840024017800a003407a8019006a005c00f8049007e406c08291d7026220542089341173100fe00c8cfd19ca0ba433d401f802e00d407a814301b200140068607017211ac27086090aae007c05680f50032339464284110a32126c03e8296803f06ac1838529027200fa00bc03501ea139400b801f008a0414098841b082202a2022c01919fa33943938cfa803f005c01a82f7000a003400c801f008a3eec16080de808b32fc652807f1981007e00c86ea802f00d407a800d000a00640108045003e0fec00b401f80321a043c68c84802f03d400282f700420114006801f00321db46bb92a10392041467d8c8509c61a841548017244d011617b84e500320b9444b816119f500d60068005006a0114024c0ab0c4a00fa022c0f50032345466884110f1900fe10f81ab060e14a40668171040204ec0ef4035806a03d42728019016e34546988d330a02173c138886f10e232548eb91dd203642dc1cb8cd0806b138407a800d000a006401a846b0c12155c00780d919a100d607a800d000a006401a85cd016e003c3c68cd0806b1c74006801f000a006401a803f1f76021201fc019192900d6006801f01ea001400c877b1aee21bc43991d70f0a406c01a802119d61a7c2ef8cfa804300340d58019060e003c289876d004100d600c8b7e801f13840d58307047214a4406861903ee05bc0678448800f001c01a80f5001e001400681ab01ea00645698b2d15ea01143ed82df00064c6a01ac00701ea00fc007c3051d8a1c82003c0350e3a001400c800d01ea06ac022800710de003c1fd81c5158d003e24d81fb2695001e002801923ae474c0038fbb001d0116002801915a61c6c06c8ae4806b09040028035007e055c01b867115e22ba42078850807f055c01b824100322bd417281b1011d00d6270800d005717ac08686088027087c46b4007840e298a002c00701ea0014009863f0f8623643cb8537003235bc4788d1480270c04762872100322cb457a80a70fb603643498a8915c90016002800785960064006861300e6001c0098671003201cc0098c3508222142009c2cb0032316462084d305ca0452003cabf0ce22aba002c013000a18fc3e188d9001a3aa43094005802618fc8eb88150a6e001c0028019001a0d8c652807b1a29004e003800500260064006861306c600ac269808f15d100ae006861306021c82009c007000a0064006861306c62c3c57a8ad309a60b940654007800a001c0098157005600fc31b82cb242a00d41828045189e25f461b8c5f08221bdc3528d8f113e2bdc2ea85c30d32158c2204045859603742498189023630fa01fc15700564854274863f0a6e013c8eb8493102a21bc6ac828f034100d690a8019006a0b2c63a818918c100d600c85370c56013a009c00702ae00ac009803505962ad40c48abc806b055c01583050bfa00d45758b1705d205b435b403582ae00aca0783050e2e17f427486150856) (q (ReplayFast.packedGroup 6 0x31401291748063001400b8535003e4a0c00380370a36003491380ad000a0c5c40d87a70062314c635841325f50096002933526e5005e0028535003e001c01b851b001a332c91380051a1e34a42098c3b060203144ed80ad0176005c99a8077096212a43d087a30f561e2468c91d7034e21044578197024a0f4c30180fd02020cc40d2809e803f001c01b851b003e3f5403b401f800a007c2c38007006e146c38e856f06ba010408e92271dba0a2405d80b9022600941b0848d08e619f426183b102e601745c34041800a007c270800d08423ea400380370a36489c05d80b9022600941b08879106a3ac414e403f800a205440d843d0f4e31bc018c0c5130e036a00fc007006e146c270871d108614d427982c91f561b9c1ae83930c5a09ac16a8437005205541288557104e0b7430c815304de0d840388427077d00360028acd15de00340228b24801b00145778acd05722ae400380370a362c240068adf21fa2c9c29a8b2301d620643c29227017601dc2b7835d1626007c08e802b04da2bf2015c3550a8e123200fc007006e001455c8adf21060894a148a8c801b00145778acd05722ae417a82e51222001c01b800d0b0e2c9c1898693102a205c8eb91d30c9a0e7c1a88fa715fa2c4c063865301de0322006c005000e00dc28d84e115722bbc17a8acd108614d427982c90dce0d7407588150fe20e4c316826b086e00a40aa82510aae209c0cf82dd03e5001e002802b00620014015803f003e001c577804105ee08cc1608f71151a17cc5894007800a00fc015800d0356001c042801e80af00141024041800a01fc577403f80560904392871d244e01ec01f85e3000a00ac39280730e3a00fc55182e700f900fe0158073048200347dd806d00b500be26d8462805700ac017800518fe041427686d1191e4a0c3b2402f800a00ac6478005005600340178acd007e2f342a1881523a61e5c65d9409272a32e201fc00d009200be002802b159a026c0068467191e1dbc3b6830b09da00fc5e681ab101a00bc1148c7f25060f3a01fc0050616026c8528cb705ce150c8ed8817017e1fa407282e3033e197c64f403985da06ec188402b80561a74002802b007e00e494180570082001417682f700ca027418881bb19bd01960028bdb0da206a202bc00516122b7c34e84db101500e6015869d000a015c03a803f0056010404882b9013a2e4c0a080391a7201e4002803f0056003427682f723da0ea42de8d550632188c8a084f5084a171c04c81670b3a0cf48d5806508ca03540a88f1a813b1764059860b10d9024600282ed17ea0ae426d8f2d0e5901060028075007e00ac176804105ee0ae482d84db00f319c46b44057800a01d401f802b05da2c2434e84db000a1cb4466878b001a012455182f700ae2a3203ac03f00560014392876f01362c8c58485791182474c0028725001a4d1c17b8ffb164d00fe002802b007e34b468784db0ecd00fe002802b0e4a00fc34e8aef00822f9c5bc82bb028201d46874039893a063401c87e1117501d617684db0bb21f7c1698334809b343c2ec80b31e7901060068467009900fe3b78018805700fc02086710056001436484eb00f201d4047c2bb16f101e60028be7276202b400283050e8a234c3f4880116f2024439f81e080eb001418286c909d6346434f84971d31014e17b928a808300143388d2a80570014006874309c200ac210867115dd00fe0029415001a119c020803f00a634b46c9842118220ae417282f702c613b420f934f19f2205440b881b23ae1fa43ee938f017e18945d68141031a354421280990522035406b81c11d66067c1a94053800a01d403c800525060034029800528120b94185846709da05849718bdb19ea205c8ed87e9017e0394171819f0cbe337a03ac005001a01d46958c0f09da0bdc15c934f102a205c40d881923ae1fa440087a70f0a4e3c05f91410c664d1c35f8bab1ace3f840a08589016635ec30b8d4f09be1a4c21282f880eb058c03a800509da0034270834f0616119c8a086bf011e303415c85432356205c40c80bf0fd21e140728fe11ae20b8c6bc819f276204240f7408f800a00348a082f709da0b94270834f01360c2c23391db062a02fc40a80e507ce0b8c261819f0c66450417b82e50572089c10d828b21c2437470d902f0c720a1c121924680eb0034270834f228200145f38d29044e2de41f1920c807f0014020800d035600fc6c980138842161c2f58012807f00fc03a4079883e33da03ac00d000a4a0c42e846701ca02fc02982f7062e20548eb939080a7001420f8cca807f003401f8049268d01060029415164a2bbc593804100a6107c56f4053800a2a8c270800d069e2c8c00282f700f220643c288170fd2003418582e5057213b423391410d7e3f8458993b1161202b48d585d3038e02fc0cf80e505c501060028aef05ca13b401f816115bd00fe0068467005f01d40298186803f00142a9400d800a003400f806700622ae200fc00d003e0014180807b005e01cc5938ffb11b61e2c7f98a8c805f0014566814b1975007e006801f0082001401f802f010b013c018807f800a0ba403ecadf09da0acc068403f80f600fc02d8073800a00c202dc005164a2b7c589922705661b441dc853e807f00145668c7f25061b440a2803e809f00142f7402f800a00bc64740418082) (ReplayFast.packedGroup 6 0x17e426f8431114e0c6418184f70aaa05dc37a84450d6a012c1108b3b1e5606fa009c005023e044485488a9228e3b8c8a78fd9071e340c64c8d431a9e335c223880a801300043b4876f000e00dc08f81110026197433486510cd6166c004805880270014003800d00021dbc3b4811f006e13cc00990a91152451c771914f007e3f640f386f514c20a6c8564013800e00dc00085f909be122a008c66b21c500060178001244e010c00d935d2542153c00684e1000e051c01b400180360004008801303d6439a009d35d000e00dc95092271fe2229c964811f021604442dc810f001a058c38e801d0cce004c9209236803b00340b184e10e3a001c01b8025003a015c1e64015805a4ae42ae401180364a8400085e109c2001c01b80110b3604dc01681068023006c95080010bc2001c01b80110cce22c41da82750add004600380370002047c913875d022200340b184e10e3a0044218864b0a4a029426684830029004600380370036000408f9227021e15bc069805a8003001400d92a10b7a003400c809b00822c8c17b830f22963b9440d878700022bf42c8838b0c8d0006002809b001a058c5668aa30022452c9ae92a1000e0d9c000879310ca129c21f91ca803700bc00d84c3000e00dc02487630cba0fc400f8043022e01740bb80678d7210dc342885280bb166c1d083a7091a229c86b86e10d71007e00d84c300ba15a402e801b0092001c01b88a7003d017600d8049000e00dc2cd805d029e15ba02ec007006e012400d86690d9d01260068227000e00dc3b684f30036169c024839907c641b42b74049800e00dc3b684f30036130c024830b286d012600380370036130c02e88a70092435202ec11709f901260028e1b21b6047c7e680fb0222112c6738ca71a32183c62d4029800a2f9c0738c8e8037012401492270086003400d80968047008c05e80a3032901260149227022e010c0068007006e01241cd83a5017a028404140498052045c024802f000e00dc02e86590cde09fa032c00510021fa45668aa30aca2a3202ec00706ce001486d90dd21aa3f34410844b2425016e93283ac809300bc913800d02c6138400380370eda13cc024839b09123fac21b808a809300140068227000e00dc45390db205e437486a8fcd048a164c2258b9c80530014006816309c2001c01b802908624ec4453811f00960444292928302ee029413589810eda120424183b30cde00568178ecb21ba43940c88014805300140038037005201169819282805315bc0068163008a012402d86650cde00a40c9831f228a0e1c893405b801a01140b1802502fa0124270871d000e00dc00e811f00af0444240847b09ee189426683ef042d01260068163044e001401d8025228a3b7c1c29128808b001c2658036808300149e9403f805e00d200ec02f0442007476591fb004900f645490e2806b0884871402f800a16c40478c8e805300145f78c99170e34e40a0818f01320f2c8204025800a340c5f78c99027a2e1a00fc65d09860fc496485a4803b001486e90391fa216c41238c8e802f128c5ce4015800a2eb43658b68802700140c0806b170d003e0028acd006a2c92006c005001e004c3b4800d000e00dc055801500ae01249418017115217e4161915a802f10c47ea82a502ed0056002800f164a2b340228aee8027003c0068007006e14bc9a3400f801e001400681ab002600140068007006e146c0d5830b0a6a217438c914125060fac09586e30dba0834242856f02aa00a435c8015003a109c2a28557012e0b0c7c9803b088a44a489d914d07962e4a007c005003e2b3415c800d002e161c593869309de003c2358049027e16dc56f400f800a003400b8b2709de161c3498007006e146c3b68b23036e4a8424285ed15fa003c2c8902b15bd005e0028007006e13c40068b090a360c2c29a885d0e3245043198b230d1e1b8c36e848500522bf4213853d0816005a00fc00515de00340d58013000a001c01b84f1001a343c577851b03560c2c29a885d0e32450431983eb1a521a3494186e3090a104c01484270a7a005e161913c801b00140068017003e009401e806718a600bc636403d800a003400b801f004a0bdc06285b10063001412991ab197619246c94025800a30ec6478d2b1a1e34b4176869d09b63e440de401f800a003400b8057000e00dc0a6862100b2007c941803105ee0b0c0124031800a019c6298c2d18da136c31d4025800a031418b91ab102a205c25491d71002477409280fb004a4ec445485f90b5a456c8718cb919ee1994172822b03d90096002831710361e9c40b91dd015a02ec8ba80db00ee0d0c45485f90b5a44ac1c08d4e803f00149418c3b13b6323c6958d0f1996340c38a82ed0d3a136c115904d0e5a230446391d7110a07a44018855016a069408080fd22b212bc01e84430f5a03cc251933e802f007c00380370a36003400b85870d260094002939f084217ac941803f018a0c5c12991ab102a205c65d8cf910020b9411581ed015a0b0c018403f800a019c63790fd185900c600280c5062e094c8ba8d69081a00fc1aa8d50804b001461d827d1995005e00280170a6a007c9418007006e146c0068031023a489c05680bb00ee15bc1ae802b004a314c6b28d39018a10648ba4025800a0c5c40d88190f4e1e14012806718b631ac1368c48804b))) (q (ReplayFast.packedGroup 6 0x8400d875302be0064009819b03aa016400b856f21aa0cbc0054009800a000400386d7001a13bc01082f7004a0ba40ac8053103e0052002c021003a0bcc002800f05d2009400480150626205c8ee800721521a4c4a18016801300140078021003a0bcc4614005803a002400684ef00420bfc00f874511b61e2c0024009800200a4270801d00420094003812306f202b400a800900360c5c40b88410022004c2958017004e16f42f285ed0b820cac137800a804f001c27080010a560d8428d8741010e1ab4195848c802300840128317102e1fa405692950ba6005a004c4e1024602b431b830b002e001440a8817103220143f487850012004c17385d3038e067c16991410c661afc1088165044e0852004c00700020de42b784f300120c2c00a863709c21c748f78237002211a40aa85930d26095415a912908963f5a002c0011fe60012003c007004d002e0058073000100a600c80290ec6007c00680250042478c9704029804a008400c8001000e13840138fa90b42004c006801f05ce10ca00cc00100e60062001c2df0006096a012c001004a01cc15e8010804b013c0004023860e1ba428e4005800a01a200fc0050db500760028ade8037001455c4019800a2c8a00bc005161100560028b12802700145514011800a2a32007c005164900360028b268017001457e40098dc611f2000c005001a001c01b80010552046408e80090022002c00980170032006c85488a91fca406478791bb002a2f3c17b8313102e477400782c3179e0bdc75182a90626205409a805501c600cc13292e90f6e0ebc06080308037001c01b80010232004400585f9111a411a00cc00505520d9c2ce815d0586099400c90a911523f9480c8f0f211e00cc071805525d204bc01487b7250e0bdc1d787930062030404440198bf2223445383990919005e0048001000e00dc7d582c2802b00141ce8d18802300140048001023a0aa40058011002a17e445491c31e1e46ec1c780171932350c6a782f70751005600580010232001c01b84df08620eac429401180020474003803723ee002c0048001001a0aa421280128017000408c8007006e489c046800926ba4a842a7800109c2046400380372592002c00a4009800a000408e811905520034003803700121dbc3b484f30032006c2fc88a9002219a4328866b0592007c76b910f0716440a008c005003200243b48001023a0464154800d0bf222a4008801d003e008c0128f0907123bf2012c38f07164692011cf0323660e348ce401f800a340c5f78c991a9e335c17b8038803b1dbc331866f003a123c00288a90bf2007c17b8023222a3b5c1c7910e803b001445485f9003a007c5e782f70626205c8ee800f004605f41f293710ebe0e3c76b401f800a2f9c577804d1a5500760568005080e22a400e8bcf05ee0c4c40b881b23ba1e9c007801f004700145f78c991a9e00e466b401d800a2f9c5778d191a0634ac34d8d0e8033001c01b8001023200243b787690c420202008c007006e09940ec8439044244547e99009213a062c81a4009800e00dc9138009114e012c0bb8001000e00dc0048119057d0026004876d0002046400380370022130c32e806707e1004600280090eda000491384e1023a0aa400883f1059a156468b801d076a340c64c8afd1a863544930869f04a6035c76b40118012000491380ad001a0474154869300220f743b6801700820bdc189881710361fa440087a70032019400e84070cde007e3af80e1071e0e1c8764019800a2fbc64c8565170d005e0028aef1a32340c4568b788023002c9648001023a001c01b801701f2132a004c001244e1bcc08c800d000e00dc2798009114e210c955804b0e9e008a004c76300020464003803700320024261852300be08fa004c00500320004913800907e2345c3b18007006e00340b1811d058600ec38c8010803b064c18f801d0ec20e048b9401d871a0dca00cc001244e00241f88d170ec6047408c8007006e132c26184fc802f0004003803702324d4a004c0050ec6000400681630de6047408c8007006e4b2400483dd0a460b0c113803b05921b9c24683f7002205fc16e828080230014113843902e61d7c5c3400980164b240038037001203e40154009800e4d4c01b4001805e004400481170002001c01b80172152229c2aa926f064e123200bc005003900460028001000e00dc3b480110a1a4a0a008c009000e00dc00c801109be10c4023817680230014000876f0bf222a40088005001200042fc88a9228e006400380370ed200348a791490dc61b9c30f8f5f215a413c0c28017170d0066003803700021da42798009022e0034049809502b6006400dc06325550066002876909e61d0c3b786370bf222a48278035201a00a40f381d90c461bd45e7806f22ae1afc97190ad1032159c03087850a1622943ec8169030a1c32004c005000e00dc02280050002001c01b8009003200240008007006e006c00f8fff0a92147c2d2401f800a001c01b80010012006c00c85f9111a184200dc0052296006c00ec5f90bfd006e8a880630dfa457200cd0a90bfd004e002801901362b345518b23164a0bdc34e8b36801300140008007006e1bcc3b787690012004c335801b215200f200dc4f30bf2229c0fe8458802700140048007006e00043b484f30ede003408f81110026) (q (ReplayFast.packedGroup 1 0xb0412f811100063ccc004800f0d4e002c1838023097d002e0008009001e489c056800500a2005411982c104be1a9c64b813f000e1b5c0068f33004a) (ReplayFast.packedGroup 0 0x100e600040028233000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41458 : (runProg 6 (evenMask 217) (s41458,get4 s41458 0) p41458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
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
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h84 h94 h102 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,Z7324,(R u1 Z3 1)⟩,⟨Z1181,Z4568,Z1181,Z1181⟩,⟨(R u103 Z2027 103),Z5490,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2792,Z6372,Z2792,Z2792⟩⟩,⟨⟨Z148,Z3769,Z7552,Z148⟩,⟨Z1388,(R (R Z4787 u72 72) u84 84),Z1388,Z1388⟩,⟨Z2233,Z5594,Z2233,Z2233⟩,⟨(R u49 Z2908 49),(R Z6636 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4015 u72 72) u102 102),(R Z7661 u24 24),(R u15 Z529 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z4866 u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5710 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u60 Z3062 60),(R Z6863 u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z991,(R Z4401 u112 112),(R Z7767 u64 64),Z991⟩,⟨Z1831,(R (R Z5373 u84 84) u102 102),Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z5852,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3328,(R Z7107 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7491,(R u65 Z27 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z4602 u102 102) u112 112),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R Z2053 u39 39),Z5519,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2821 103),(R Z6460 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R (R Z7577 u24 24) u64 64),(R u65 Z221 65)⟩,⟨Z1409,(R Z4807 u72 72),Z1409,Z1409⟩,⟨(R u60 Z2254 60),(R Z5621 u102 102),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2964,Z6704,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4043 u72 72),(R (R Z7686 u24 24) u64 64),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4893 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z5738 u96 96) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6952 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4451 u112 112),(R (R Z7802 u64 64) u108 108),(R u29 Z1044 29)⟩,⟨Z1854,(R Z5401 u84 84),Z1854,Z1854⟩,⟨(R (R Z2676 u84 84) u124 124),Z5992,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3392,Z7143,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,Z7512,(R u1 Z45 1)⟩,⟨Z1307,(R Z4656 u112 112),Z1307,Z1307⟩,⟨Z2139,(R Z5541 u96 96),Z2139,Z2139⟩,⟨(R (R Z2862 u24 24) u64 64),Z6520,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z302 15),Z3873,(R Z7605 u108 108),(R u15 Z302 15)⟩,⟨(R u76 Z1442 76),(R Z4826 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2318 109),Z5652,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3000 60),Z6807,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z894,(R (R Z4294 u84 84) u112 112),Z7710,Z894⟩,⟨(R Z1759 u102 102),(R Z5327 u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2530 49),Z5768,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3209 u94 94),(R Z7030 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z1116 u24 24),Z4512,(R Z7836 u64 64),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5427,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2737,Z6072,Z2737,Z2737⟩,⟨Z3464,(R Z7210 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3725,Z7533,(R u1 Z102 1)⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z4693 u112 112),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5571,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2879,(R Z6576 u108 108),Z2879,Z2879⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3959,(R Z7639 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R Z4845 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5676 u102 102),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3041,Z6834,Z3041,Z3041⟩⟩,⟨⟨(R Z933 u84 84),Z4356,(R Z7734 u108 108),(R Z933 u84 84)⟩,⟨(R u103 Z1809 103),(R (R Z5352 u84 84) u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),(R Z5805 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3263,Z7085,Z3263,Z3263⟩⟩,⟨⟨(R Z1145 u94 94),(R (R Z4536 u96 96) u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u103 Z2008 103),(R (R Z5455 u96 96) u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2762,(R Z6184 u74 74),Z2762,Z2762⟩,⟨Z3515,(R Z7285 u74 74),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7340 u24 24),(R u1 Z9 1)⟩,⟨Z1186,Z4576,Z1186,Z1186⟩,⟨Z2041,Z5497,Z2041,Z2041⟩,⟨(R Z2808 u39 39),Z6412,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z163 u12 12),Z3793,(R Z7556 u64 64),(R Z163 u12 12)⟩,⟨Z1394,(R (R Z4792 u72 72) u84 84),Z1394,Z1394⟩,⟨(R Z2237 u108 108),(R (R Z5599 u96 96) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4025 u72 72),(R (R Z7667 u24 24) u108 108),(R u76 Z541 76)⟩,⟨(R u93 Z1592 93),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),(R Z5716 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u60 Z3072 60),Z6871,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z998,Z4406,(R Z7776 u108 108),Z998⟩,⟨Z1835,(R Z5378 u84 84),Z1835,Z1835⟩,⟨(R u60 Z2637 60),Z5858,(R u60 Z2637 60),(R u60 Z2637 60)⟩,⟨Z3337,(R Z7112 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7495,(R u65 Z31 65)⟩,⟨Z1254,(R Z4607 u102 102),Z1254,Z1254⟩,⟨Z2083,(R Z5523 u102 102),Z2083,Z2083⟩,⟨Z2828,(R Z6472 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7583,(R u65 Z233 65)⟩,⟨Z1413,(R Z4812 u72 72),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z5634,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2982,Z6732,Z2982,Z2982⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4048 u72 72),Z7691,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4899 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z5743 u96 96) u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3179 u64 64),Z6966,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1065,Z4468,(R Z7807 u64 64),Z1065⟩,⟨Z1863,(R (R Z5408 u84 84) u112 112),Z1863,Z1863⟩,⟨(R (R Z2680 u84 84) u124 124),Z6008,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3397,(R Z7156 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3679,Z7516,(R u65 Z67 65)⟩,⟨Z1322,Z4668,Z1322,Z1322⟩,⟨Z2150,(R Z5546 u112 112),Z2150,Z2150⟩,⟨Z2867,Z6535,Z2867,Z2867⟩⟩,⟨⟨(R u15 Z317 15),Z3877,(R Z7611 u64 64),(R u15 Z317 15)⟩,⟨(R u29 Z1470 29),(R Z4831 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R Z5657 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3005 60),(R Z6817 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z901,(R Z4306 u84 84),(R Z7716 u108 108),Z901⟩,⟨(R Z1763 u102 102),(R (R Z5331 u84 84) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2550 113),Z5773,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3237,Z7054,Z3237,Z3237⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4518 u96 96) u102 102),(R Z7847 u64 64),(R Z1121 u24 24)⟩,⟨Z1930,(R Z5434 u102 102),Z1930,Z1930⟩,⟨Z2745,Z6092,Z2745,Z2745⟩,⟨Z3489,(R (R Z7215 u24 24) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7539 u108 108),(R u65 Z116 65)⟩,⟨Z1368,(R Z4701 u112 112),Z1368,Z1368⟩,⟨Z2197,Z5576,Z2197,Z2197⟩,⟨Z2883,Z6592,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u72 72),(R Z7643 u24 24),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5691,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3045,Z6840,Z3045,Z3045⟩⟩,⟨⟨Z959,Z4369,(R Z7741 u108 108),Z959⟩,⟨Z1819,(R (R Z5358 u84 84) u112 112),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R (R Z5810 u102 102) u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7089,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z1160,(R Z4540 u96 96),Z1160,Z1160⟩,⟨(R u103 Z2012 103),(R Z5460 u96 96),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2773,(R Z6204 u74 74),Z2773,Z2773⟩,⟨Z3528,(R Z7308 u24 24),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7369 u64 64),(R u65 Z19 65)⟩,⟨Z1193,(R Z4593 u102 102),Z1193,Z1193⟩,⟨Z2045,(R Z5502 u112 112),Z2045,Z2045⟩,⟨(R Z2812 u39 39),Z6428,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z167 u12 12),Z3801,(R Z7567 u24 24),(R Z167 u12 12)⟩,⟨Z1401,(R (R Z4798 u72 72) u84 84),Z1401,Z1401⟩,⟨Z2241,(R Z5604 u96 96),Z2241,Z2241⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4029 u72 72) u112 112),(R (R Z7671 u24 24) u108 108),(R u76 Z548 76)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z4883 u72 72),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z5721 u96 96) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6887,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z1005,Z4420,(R Z7786 u64 64),Z1005⟩,⟨Z1839,(R (R Z5384 u84 84) u102 102),Z1839,Z1839⟩,⟨(R u60 Z2645 60),(R Z5865 u112 112),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3352,Z7120,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R Z7502 u24 24),(R u1 Z36 1)⟩,⟨Z1278,(R Z4616 u102 102),Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z5531,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2832 103),(R Z6488 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z251,Z3837,Z7588,Z251⟩,⟨Z1418,(R Z4816 u72 72),Z1418,Z1418⟩,⟨(R u45 Z2303 45),Z5639,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2992,(R Z6794 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4270 u84 84) u96 96),(R Z7698 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R Z5315 u84 84),Z1729,Z1729⟩,⟨Z2522,(R Z5749 u96 96),Z2522,Z2522⟩,⟨Z3183,(R (R Z6981 u24 24) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4479 u102 102),(R Z7817 u64 64),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z5418,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2705,Z6024,Z2705,Z2705⟩,⟨Z3415,(R Z7202 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z7520,Z88⟩,⟨Z1330,(R Z4674 u112 112),Z1330,Z1330⟩,⟨Z2158,(R Z5553 u102 102),Z2158,Z2158⟩,⟨Z2871,(R Z6544 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3881,Z7625,(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1476 29),(R Z4836 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),(R Z5662 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3009 60),(R Z6821 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z907,Z4314,(R Z7722 u64 64),Z907⟩,⟨(R Z1788 u39 39),(R Z5338 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),(R Z5782 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3245,Z7059,Z3245,Z3245⟩⟩,⟨⟨Z1128,(R Z4528 u96 96),Z1128,Z1128⟩,⟨Z1943,(R Z5443 u96 96),Z1943,Z1943⟩,⟨Z2749,Z6128,Z2749,Z2749⟩,⟨Z3500,(R (R Z7232 u24 24) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7543,(R u65 Z126 65)⟩,⟨Z1376,(R Z4706 u112 112),Z1376,Z1376⟩,⟨Z2210,Z5582,Z2210,Z2210⟩,⟨Z2887,(R Z6604 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4002 u72 72),(R (R Z7651 u24 24) u64 64),(R (R Z480 u12 12) u14 14)⟩,⟨Z1553,(R (R Z4855 u72 72) u96 96),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5696,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3049 u124 124),Z6848,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z980,(R Z4378 u96 96),(R Z7747 u64 64),Z980⟩,⟨Z1823,(R (R Z5363 u84 84) u96 96),Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R Z5838 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3317,(R Z7095 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4550 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5474 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2782,(R Z6220 u74 74),Z2782,Z2782⟩,⟨Z3536,Z7312,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7396 u64 64),(R u65 Z23 65)⟩,⟨Z1198,(R Z4597 u102 102),Z1198,Z1198⟩,⟨Z2049,(R Z5512 u102 102),Z2049,Z2049⟩,⟨Z2817,(R Z6448 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z194,Z3816,(R (R Z7571 u24 24) u108 108),Z194⟩,⟨Z1405,(R (R Z4802 u72 72) u96 96),Z1405,Z1405⟩,⟨Z2247,(R Z5612 u112 112),Z2247,Z2247⟩,⟨Z2953,Z6684,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4034 u72 72),(R (R Z7677 u24 24) u64 64),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4888 u72 72),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z5733 u96 96) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6947 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4434 u102 102),(R Z7798 u108 108),(R Z1012 u24 24)⟩,⟨Z1847,(R (R Z5389 u84 84) u102 102),Z1847,Z1847⟩,⟨Z2651,(R Z5964 u74 74),Z2651,Z2651⟩,⟨Z3363,Z7137,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R Z7506 u24 24),(R u1 Z40 1)⟩,⟨(R u93 Z1292 93),Z4650,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z5536 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,Z6504,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z281 78),Z3861,Z7600,(R u78 Z281 78)⟩,⟨(R u60 Z1426 60),(R (R Z4821 u72 72) u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z5645 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u124 124),Z6800,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4286 u84 84),(R Z7705 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5321 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R (R Z5756 u102 102) u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3205,(R (R Z7021 u64 64) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z1101,(R Z4496 u112 112),(R Z7830 u108 108),Z1101⟩,⟨(R u45 Z1879 45),(R Z5422 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),Z6052,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3427,(R Z7206 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7524 u108 108),(R u1 Z92 1)⟩,⟨Z1348,Z4686,Z1348,Z1348⟩,⟨Z2170,(R Z5558 u102 102),Z2170,Z2170⟩,⟨Z2875,Z6560,Z2875,Z2875⟩⟩,⟨⟨Z366,Z3885,(R Z7635 u24 24),Z366⟩,⟨(R u93 Z1490 93),(R (R Z4840 u72 72) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z5671,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3016,(R (R Z6828 u24 24) u64 64),Z3016,Z3016⟩⟩,⟨⟨Z929,(R Z4336 u102 102),Z7730,Z929⟩,⟨(R u103 Z1798 103),(R (R Z5343 u84 84) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),(R Z5800 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3258,Z7066,Z3258,Z3258⟩⟩,⟨⟨Z1137,(R Z4532 u96 96),Z1137,Z1137⟩,⟨Z1949,Z5448,Z1949,Z1949⟩,⟨Z2754,Z6152,Z2754,Z2754⟩,⟨Z3506,(R Z7245 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7548 u108 108),(R u65 Z130 65)⟩,⟨Z1383,Z4730,Z1383,Z1383⟩,⟨Z2229,(R Z5589 u102 102),Z2229,Z2229⟩,⟨Z2891,Z6620,Z2891,Z2891⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4007 u72 72) u96 96),(R Z7657 u24 24),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1557 29),(R Z4861 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2446,(R Z5701 u112 112),Z2446,Z2446⟩,⟨(R u60 Z3055 60),(R Z6856 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4386 u102 102),(R (R Z7753 u64 64) u108 108),(R Z984 u84 84)⟩,⟨Z1827,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1827,Z1827⟩,⟨(R u113 Z2613 113),(R Z5843 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3323,(R Z7100 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z1175,(R Z4555 u102 102),Z1175,Z1175⟩,⟨(R u103 Z2023 103),(R Z5479 u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2786 u102 102),Z6260,(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3559,Z7318,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7334 u24 24),(R u1 Z4 1)⟩,⟨Z1182,(R Z4569 u112 112),Z1182,Z1182⟩,⟨(R u103 Z2028 103),Z5492,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2794,(R Z6400 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z153,Z3771,Z7553,Z153⟩,⟨Z1390,(R (R (R Z4788 u72 72) u84 84) u96 96),Z1390,Z1390⟩,⟨Z2234,Z5596,Z2234,Z2234⟩,⟨Z2916,(R Z6640 u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4016 u72 72) u102 102),(R Z7664 u24 24),(R u15 Z530 15)⟩,⟨(R u29 Z1568 29),(R Z4867 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5712 u96 96) u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u60 Z3066 60),(R Z6866 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z992,(R Z4402 u112 112),(R Z7769 u108 108),Z992⟩,⟨Z1832,(R Z5375 u84 84),Z1832,Z1832⟩,⟨Z2626,(R Z5853 u112 112),Z2626,Z2626⟩,⟨Z3331,(R Z7108 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7492,(R u65 Z28 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4603 u102 102) u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R Z2055 u39 39),Z5520,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2822,(R Z6464 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z226 65),Z3824,Z7579,(R u65 Z226 65)⟩,⟨Z1410,(R (R Z4808 u72 72) u112 112),Z1410,Z1410⟩,⟨(R u60 Z2256 60),(R Z5623 u102 102),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2965,(R Z6707 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R u78 (R (R Z722 u74 74) u77 77) 78) u94 94),(R Z4045 u72 72),(R (R Z7687 u24 24) u64 64),(R (R u78 (R (R Z722 u74 74) u77 77) 78) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4894 u72 72) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5739 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6953,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4452 u112 112),Z7803,(R u29 Z1050 29)⟩,⟨Z1856,(R Z5402 u84 84),Z1856,Z1856⟩,⟨(R Z2677 u84 84),Z5996,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3393,(R Z7145 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,Z7513,(R u65 Z62 65)⟩,⟨Z1316,Z4659,Z1316,Z1316⟩,⟨Z2140,(R Z5542 u102 102),Z2140,Z2140⟩,⟨(R (R Z2864 u24 24) u64 64),Z6524,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z305 15),Z3874,Z7606,(R u15 Z305 15)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R Z4827 u72 72) u96 96),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2319 109),(R Z5653 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3002 60),Z6810,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z895,(R (R Z4295 u84 84) u112 112),(R Z7711 u64 64),Z895⟩,⟨(R Z1760 u102 102),(R Z5328 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2531 49),(R Z5769 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3211,(R Z7035 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4513 u96 96),(R Z7841 u64 64),(R Z1117 u24 24)⟩,⟨Z1925,Z5429,Z1925,Z1925⟩,⟨Z2742,(R Z6076 u108 108),Z2742,Z2742⟩,⟨Z3465,(R Z7212 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,Z7536,(R u1 Z103 1)⟩,⟨(R (R Z1359 u74 74) u94 94),(R Z4694 u112 112),(R (R Z1359 u74 74) u94 94),(R (R Z1359 u74 74) u94 94)⟩,⟨(R Z2187 u74 74),(R Z5572 u112 112),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2880,Z6580,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3986 u72 72) u84 84),(R Z7640 u24 24),(R u1 Z408 1)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z4847 u72 72),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨Z2382,(R Z5678 u102 102),Z2382,Z2382⟩,⟨Z3042,Z6836,Z3042,Z3042⟩⟩,⟨⟨Z934,Z4362,Z7735,Z934⟩,⟨(R u103 Z1810 103),(R Z5353 u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),(R Z5806 u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3292,Z7086,Z3292,Z3292⟩⟩,⟨⟨(R Z1146 u94 94),(R Z4537 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 Z2009 103),(R Z5457 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2764,(R (R Z6188 u24 24) u74 74),Z2764,Z2764⟩,⟨Z3521,(R (R Z7286 u64 64) u74 74),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,(R (R Z7342 u24 24) u64 64),(R u1 Z11 1)⟩,⟨Z1187,Z4582,Z1187,Z1187⟩,⟨Z2042,Z5498,Z2042,Z2042⟩,⟨Z2809,Z6416,Z2809,Z2809⟩⟩,⟨⟨Z164,Z3794,Z7559,Z164⟩,⟨Z1395,(R (R Z4793 u72 72) u84 84),Z1395,Z1395⟩,⟨(R Z2238 u108 108),(R Z5601 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2933 113),Z6656,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4026 u72 72),(R (R Z7668 u24 24) u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1594 93),(R (R Z4872 u72 72) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),(R (R Z5718 u96 96) u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6873 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z999,Z4414,(R Z7780 u108 108),Z999⟩,⟨Z1836,(R Z5380 u84 84),Z1836,Z1836⟩,⟨(R u60 Z2639 60),Z5859,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3339,(R Z7116 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7499,(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R Z4608 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5525,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R Z6476 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z244 u77 77),Z3829,Z7584,(R Z244 u77 77)⟩,⟨Z1414,(R Z4813 u72 72),Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z5636,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,(R Z6736 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4254 u84 84),Z7694,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4900 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R Z6971 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4470 u96 96),Z7810,(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),(R (R Z5410 u84 84) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),Z6012,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3399,Z7161,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,Z7517,(R u65 Z68 65)⟩,⟨Z1323,Z4670,Z1323,Z1323⟩,⟨Z2151,Z5547,Z2151,Z2151⟩,⟨Z2868,Z6536,Z2868,Z2868⟩⟩,⟨⟨(R Z323 u39 39),Z3878,(R Z7612 u108 108),(R Z323 u39 39)⟩,⟨(R u29 Z1472 29),(R Z4832 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),(R (R Z5658 u96 96) u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3006 60),(R Z6818 u24 24),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z902,(R Z4308 u84 84),(R (R Z7717 u64 64) u108 108),Z902⟩,⟨Z1765,(R Z5334 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z5775,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3242,Z7055,Z3242,Z3242⟩⟩,⟨⟨Z1122,(R (R Z4519 u96 96) u102 102),(R Z7848 u64 64),Z1122⟩,⟨Z1936,Z5437,Z1936,Z1936⟩,⟨Z2746,Z6096,Z2746,Z2746⟩,⟨Z3493,(R Z7218 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7540,(R u65 Z117 65)⟩,⟨Z1369,(R Z4702 u112 112),Z1369,Z1369⟩,⟨Z2198,(R Z5577 u112 112),Z2198,Z2198⟩,⟨Z2884,Z6596,Z2884,Z2884⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z3997 u72 72),(R Z7644 u24 24),(R (R Z455 u74 74) u77 77)⟩,⟨(R u29 Z1505 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z5692,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3046 u124 124),(R Z6841 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z960,Z4370,Z7742,Z960⟩,⟨Z1820,(R Z5359 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z5812 u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7092,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z1161,(R Z4546 u96 96),Z1161,Z1161⟩,⟨(R u103 Z2013 103),(R Z5462 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,(R (R Z6208 u74 74) u108 108),Z2775,Z2775⟩,⟨Z3531,Z7309,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7381 u108 108),(R u65 Z20 65)⟩,⟨Z1195,(R Z4594 u102 102),Z1195,Z1195⟩,⟨Z2046,Z5509,Z2046,Z2046⟩,⟨(R Z2813 u39 39),Z6432,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u76 Z176 76),Z3810,(R Z7568 u24 24),(R u76 Z176 76)⟩,⟨Z1402,(R Z4799 u72 72),Z1402,Z1402⟩,⟨Z2243,(R Z5606 u96 96),Z2243,Z2243⟩,⟨Z2946,(R Z6672 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z554,(R (R Z4030 u72 72) u112 112),(R (R (R Z7672 u24 24) u64 64) u108 108),Z554⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4884 u72 72) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z5723 u96 96) u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6903 u74 74),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z1009,Z4422,Z7789,Z1009⟩,⟨Z1840,(R (R (R Z5385 u84 84) u102 102) u112 112),Z1840,Z1840⟩,⟨(R u60 Z2646 60),(R Z5868 u112 112),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3355,(R Z7121 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7503 u24 24),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),(R Z4618 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R Z5532 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2833 103),(R (R Z6492 u24 24) u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z263,Z3840,Z7597,Z263⟩,⟨(R u60 Z1420 60),(R (R Z4817 u72 72) u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2304 45),Z5641,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2993 u124 124),Z6795,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4276 u84 84),Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R (R Z5316 u84 84) u96 96),Z1730,Z1730⟩,⟨(R u49 Z2523 49),(R Z5752 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3195,(R Z6991 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1083 93),Z4491,(R Z7820 u108 108),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z5419,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),(R Z6028 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3417,(R (R Z7203 u24 24) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7521 u64 64),(R u1 Z89 1)⟩,⟨Z1335,(R Z4675 u112 112),Z1335,Z1335⟩,⟨Z2159,(R (R Z5554 u102 102) u112 112),Z2159,Z2159⟩,⟨Z2872,Z6548,Z2872,Z2872⟩⟩,⟨⟨Z354,Z3882,(R Z7632 u64 64),Z354⟩,⟨(R u29 Z1477 29),(R Z4837 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z5663 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3011,(R (R Z6822 u24 24) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z908,Z4318,Z7725,Z908⟩,⟨Z1789,(R Z5339 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z5796 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3246,Z7060,Z3246,Z3246⟩⟩,⟨⟨Z1131,(R Z4529 u96 96),Z1131,Z1131⟩,⟨Z1946,Z5444,Z1946,Z1946⟩,⟨Z2750,Z6132,Z2750,Z2750⟩,⟨Z3501,(R (R Z7235 u24 24) u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7544,(R u65 Z127 65)⟩,⟨Z1380,(R Z4707 u112 112),Z1380,Z1380⟩,⟨Z2211,Z5583,Z2211,Z2211⟩,⟨Z2888,Z6608,Z2888,Z2888⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4003 u72 72),(R Z7652 u24 24),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1554 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z5697,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3050 u124 124),(R Z6849 u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z981,(R Z4379 u96 96),(R Z7748 u108 108),Z981⟩,⟨Z1824,(R (R (R Z5364 u84 84) u96 96) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z5839,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4551 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2020 103),(R Z5475 u102 102),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2783 u102 102),(R Z6224 u74 74),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3538,(R Z7313 u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7397 u64 64),(R u65 Z24 65)⟩,⟨Z1199,(R Z4598 u102 102),Z1199,Z1199⟩,⟨Z2050,Z5514,Z2050,Z2050⟩,⟨Z2818,(R Z6451 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R Z7572 u24 24),(R u1 Z195 1)⟩,⟨Z1406,(R Z4803 u72 72),Z1406,Z1406⟩,⟨(R u60 Z2248 60),(R Z5618 u102 102),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2958 60),(R Z6688 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4035 u72 72),(R Z7680 u24 24),(R u76 Z599 76)⟩,⟨Z1659,(R (R Z4889 u72 72) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R Z5734 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6948,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4435 u102 102),(R Z7799 u108 108),(R Z1014 u24 24)⟩,⟨Z1848,(R Z5397 u84 84),Z1848,Z1848⟩,⟨Z2660,Z5980,Z2660,Z2660⟩,⟨Z3373,(R Z7138 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R Z7509 u24 24),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),Z4651,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R (R Z5537 u96 96) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R Z6508 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z290 78),Z3864,Z7602,(R u78 Z290 78)⟩,⟨(R u60 Z1428 60),(R Z4822 u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2314 109),(R Z5646 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2997,Z6801,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4288 u84 84),Z7706,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5322 u84 84) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2527 49),(R Z5757 u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3206 u94 94),Z7022,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z1102,Z4506,(R (R Z7831 u64 64) u108 108),Z1102⟩,⟨(R u45 Z1880 45),Z5424,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,(R Z6056 u24 24),Z2731,Z2731⟩,⟨Z3460,(R Z7207 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,Z7525,(R u1 Z99 1)⟩,⟨(R (R Z1354 u74 74) u94 94),Z4687,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2179,(R Z5567 u112 112),Z2179,Z2179⟩,⟨Z2876,Z6564,Z2876,Z2876⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3886,(R (R Z7636 u24 24) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),(R Z4842 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z5673 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3018,Z6829,Z3018,Z3018⟩⟩,⟨⟨(R Z930 u84 84),(R Z4350 u112 112),(R Z7731 u64 64),(R Z930 u84 84)⟩,⟨Z1799,(R Z5345 u84 84),Z1799,Z1799⟩,⟨Z2575,(R Z5801 u102 102),Z2575,Z2575⟩,⟨Z3259,Z7082,Z3259,Z3259⟩⟩,⟨⟨Z1140,(R (R Z4533 u96 96) u112 112),Z1140,Z1140⟩,⟨Z1950,(R Z5449 u112 112),Z1950,Z1950⟩,⟨Z2755,Z6160,Z2755,Z2755⟩,⟨Z3510,(R (R Z7247 u64 64) u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7549 u108 108),Z139⟩,⟨Z1384,Z4731,Z1384,Z1384⟩,⟨Z2230,Z5591,Z2230,Z2230⟩,⟨Z2892,Z6624,Z2892,Z2892⟩⟩,⟨⟨Z512,(R (R Z4008 u72 72) u96 96),(R Z7658 u24 24),Z512⟩,⟨(R u29 Z1564 29),(R Z4862 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),Z5704,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u60 Z3056 60),Z6857,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4388 u102 102),(R Z7758 u64 64),(R Z985 u84 84)⟩,⟨Z1828,(R (R Z5369 u84 84) u96 96),Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R Z5845 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨Z1177,(R Z4556 u102 102),Z1177,Z1177⟩,⟨(R u103 Z2024 103),(R Z5480 u102 102),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2787,(R Z6268 u108 108),Z2787,Z2787⟩,⟨Z3560,(R Z7319 u64 64),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7335 u24 24),(R u1 Z5 1)⟩,⟨Z1183,(R Z4571 u112 112),Z1183,Z1183⟩,⟨(R u103 Z2029 103),(R Z5494 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2796,(R Z6404 u24 24),Z2796,Z2796⟩⟩,⟨⟨Z160,Z3773,Z7554,Z160⟩,⟨Z1391,(R (R Z4789 u72 72) u84 84),Z1391,Z1391⟩,⟨Z2235,Z5597,Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R Z6644 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4022 u72 72),(R Z7665 u24 24),(R u15 Z531 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z4869 u72 72) u102 102),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5713 u96 96),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u60 Z3067 60),(R (R Z6868 u64 64) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z993,(R Z4403 u112 112),Z7770,Z993⟩,⟨Z1833,(R Z5376 u84 84),Z1833,Z1833⟩,⟨Z2628,(R Z5855 u112 112),Z2628,Z2628⟩,⟨Z3333,(R Z7109 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7493,(R u65 Z29 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R Z4604 u102 102) u112 112),(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u103 Z2062 103),(R Z5521 u96 96),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2823 103),(R (R Z6467 u24 24) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z227 65),Z3825,Z7580,(R u65 Z227 65)⟩,⟨Z1411,(R Z4809 u72 72),Z1411,Z1411⟩,⟨(R u60 Z2259 60),(R Z5624 u102 102),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2978,(R Z6708 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4046 u72 72),Z7688,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4896 u72 72) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5741 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,Z6954,Z3158,Z3158⟩⟩,⟨⟨(R u29 Z1056 29),Z4463,Z7805,(R u29 Z1056 29)⟩,⟨Z1857,(R (R Z5403 u84 84) u112 112),Z1857,Z1857⟩,⟨(R (R Z2678 u84 84) u124 124),Z6000,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3394,Z7150,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7514,(R u65 Z64 65)⟩,⟨Z1317,Z4660,Z1317,Z1317⟩,⟨Z2145,Z5544,Z2145,Z2145⟩,⟨(R (R Z2865 u24 24) u64 64),Z6528,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,Z7609,(R u15 Z308 15)⟩,⟨(R u29 Z1468 29),(R Z4828 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R (R Z5654 u96 96) u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3003 60),(R Z6811 u108 108),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z898,(R Z4298 u84 84),(R Z7712 u108 108),Z898⟩,⟨(R Z1761 u102 102),(R (R Z5329 u84 84) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2532 49),Z5770,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3234 u64 64),(R Z7039 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4516 u96 96),Z7844,(R Z1118 u24 24)⟩,⟨Z1927,Z5430,Z1927,Z1927⟩,⟨Z2743,Z6080,Z2743,Z2743⟩,⟨Z3467,(R Z7213 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,Z7537,(R u1 Z104 1)⟩,⟨Z1360,(R Z4695 u112 112),Z1360,Z1360⟩,⟨(R (R Z2188 u74 74) u108 108),Z5573,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2881,Z6584,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z420 1),(R Z3990 u72 72),(R Z7641 u24 24),(R u1 Z420 1)⟩,⟨(R u29 Z1501 29),(R Z4848 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z5679 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,(R Z6838 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z936,Z4366,Z7738,Z936⟩,⟨Z1815,(R (R Z5354 u84 84) u102 102),Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z5807 u102 102) u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7087,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R Z1147 u94 94),(R Z4538 u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u103 Z2010 103),(R Z5458 u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2769,(R Z6192 u74 74),Z2769,Z2769⟩,⟨Z3525,(R (R Z7291 u64 64) u74 74),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7350,(R u1 Z16 1)⟩,⟨Z1191,Z4583,Z1191,Z1191⟩,⟨Z2043,(R Z5499 u112 112),Z2043,Z2043⟩,⟨(R Z2810 u39 39),Z6420,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z165 u12 12),Z3799,(R Z7560 u64 64),(R Z165 u12 12)⟩,⟨Z1396,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1396,Z1396⟩,⟨(R Z2239 u108 108),(R Z5602 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4027 u72 72),(R (R Z7669 u24 24) u108 108),(R u76 Z546 76)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z4874 u72 72) u102 102),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2497 49),(R (R Z5719 u96 96) u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6876,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z1003,Z4415,(R (R Z7781 u64 64) u108 108),Z1003⟩,⟨Z1837,(R Z5381 u84 84),Z1837,Z1837⟩,⟨(R u60 Z2643 60),Z5862,(R u60 Z2643 60),(R u60 Z2643 60)⟩,⟨Z3341,(R (R Z7117 u24 24) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7500 u64 64),(R u65 Z34 65)⟩,⟨(R u29 Z1266 29),(R Z4614 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2089 45),(R Z5527 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2830 103),(R Z6480 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z247,Z3830,Z7585,Z247⟩,⟨Z1415,(R Z4814 u72 72),Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z5637,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R (R Z6752 u24 24) u74 74),Z2990,Z2990⟩⟩,⟨⟨Z830,(R Z4258 u84 84),(R Z7696 u64 64),Z830⟩,⟨Z1712,(R Z4903 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R (R Z6975 u24 24) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4471 u96 96),(R Z7811 u64 64),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),(R (R Z5411 u84 84) u112 112),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2688 49),Z6016,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3412,Z7165,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7518,(R u65 Z71 65)⟩,⟨Z1327,Z4671,Z1327,Z1327⟩,⟨Z2156,Z5549,Z2156,Z2156⟩,⟨Z2869,Z6539,Z2869,Z2869⟩⟩,⟨⟨(R u103 Z342 103),Z3879,(R (R Z7617 u64 64) u108 108),(R u103 Z342 103)⟩,⟨(R u29 Z1473 29),(R (R Z4833 u72 72) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5659 u96 96),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u60 Z3007 60),(R Z6819 u24 24),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z904,(R Z4310 u84 84),Z7718,Z904⟩,⟨(R Z1786 u39 39),(R (R Z5335 u84 84) u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),(R Z5779 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3243,(R Z7056 u24 24),Z3243,Z3243⟩⟩,⟨⟨Z1124,(R (R Z4520 u96 96) u102 102),Z1124,Z1124⟩,⟨Z1937,(R Z5438 u112 112),Z1937,Z1937⟩,⟨Z2747,Z6120,Z2747,Z2747⟩,⟨Z3496,(R (R Z7227 u24 24) u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7541,(R u65 Z118 65)⟩,⟨Z1370,(R Z4703 u112 112),Z1370,Z1370⟩,⟨Z2199,(R Z5579 u112 112),Z2199,Z2199⟩,⟨Z2885,(R Z6600 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z469,(R Z3998 u72 72),(R (R Z7645 u24 24) u108 108),Z469⟩,⟨(R u29 Z1507 29),(R (R Z4853 u72 72) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5693 u112 112),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3047 u124 124),Z6842,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z962,Z4374,Z7743,Z962⟩,⟨Z1821,(R Z5361 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z5813 u102 102),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7093,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z1164,(R Z4547 u96 96),Z1164,Z1164⟩,⟨(R u103 Z2015 103),(R Z5463 u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2778,(R Z6212 u74 74),Z2778,Z2778⟩,⟨Z3533,Z7310,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z7382 u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z1196,(R Z4595 u102 102),Z1196,Z1196⟩,⟨Z2047,(R Z5510 u96 96),Z2047,Z2047⟩,⟨Z2815,Z6436,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z182 76),Z3811,(R Z7569 u24 24),(R u76 Z182 76)⟩,⟨Z1403,(R Z4800 u72 72),Z1403,Z1403⟩,⟨Z2244,(R Z5607 u96 96),Z2244,Z2244⟩,⟨(R u60 Z2947 60),Z6676,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4031 u72 72) u112 112),(R Z7675 u24 24),(R Z564 u79 79)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4885 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z5724 u96 96) u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6918,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4426 u96 96),(R Z7796 u64 64),(R Z1010 u24 24)⟩,⟨Z1844,(R (R Z5386 u84 84) u102 102),Z1844,Z1844⟩,⟨Z2647,Z5956,Z2647,Z2647⟩,⟨Z3357,Z7122,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7504 u24 24),(R u1 Z38 1)⟩,⟨(R u93 Z1286 93),(R Z4619 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z5533 u96 96) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z6496,Z2835,Z2835⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z7598 u108 108),(R Z268 u14 14)⟩,⟨(R u60 Z1422 60),(R Z4819 u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2306 45),Z5642,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2994 u124 124),Z6798,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4277 u84 84) u102 102),Z7703,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,(R Z5317 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R Z5754 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3196,(R Z7009 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z1091,(R Z4494 u112 112),(R Z7825 u108 108),Z1091⟩,⟨(R Z1870 u108 108),(R Z5420 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6032,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3422,(R Z7204 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,Z7522,(R u1 Z90 1)⟩,⟨Z1337,(R Z4676 u112 112),Z1337,Z1337⟩,⟨Z2160,(R Z5555 u102 102),Z2160,Z2160⟩,⟨Z2873,Z6552,Z2873,Z2873⟩⟩,⟨⟨Z357,Z3883,(R Z7633 u24 24),Z357⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4838 u72 72) u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2332 45),Z5666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3012,(R Z6823 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z926,Z4322,(R Z7726 u64 64),Z926⟩,⟨(R u103 Z1796 103),(R (R Z5341 u84 84) u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),(R (R Z5797 u102 102) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3254,(R Z7061 u108 108),Z3254,Z3254⟩⟩,⟨⟨Z1133,(R Z4530 u96 96),Z1133,Z1133⟩,⟨Z1947,(R Z5445 u102 102),Z1947,Z1947⟩,⟨Z2751,Z6136,Z2751,Z2751⟩,⟨Z3503,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R Z7545 u64 64),(R u65 Z128 65)⟩,⟨Z1381,(R Z4708 u112 112),Z1381,Z1381⟩,⟨Z2212,Z5586,Z2212,Z2212⟩,⟨Z2889,Z6612,Z2889,Z2889⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4005 u72 72) u96 96),(R (R Z7653 u24 24) u108 108),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1555 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5698 u112 112),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3051,Z6850,Z3051,Z3051⟩⟩,⟨⟨Z982,(R Z4380 u96 96),(R Z7749 u108 108),Z982⟩,⟨Z1825,(R (R Z5366 u84 84) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z5841,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4552 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2021 103),(R (R Z5476 u102 102) u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2784 u102 102),(R Z6228 u74 74),(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3540,Z7314,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7489 u24 24),(R u65 Z25 65)⟩,⟨Z1200,(R Z4599 u102 102),Z1200,Z1200⟩,⟨(R Z2051 u39 39),(R Z5516 u112 112),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2819 103),(R Z6452 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R Z7575 u24 24),(R u1 Z207 1)⟩,⟨Z1407,(R (R Z4804 u72 72) u102 102),Z1407,Z1407⟩,⟨(R u60 Z2250 60),(R Z5619 u102 102),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2959 60),Z6692,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4041 u72 72),(R (R Z7681 u24 24) u64 64),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4890 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5736 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6950,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z1015 u24 24),Z4447,(R Z7800 u108 108),(R Z1015 u24 24)⟩,⟨Z1850,(R (R Z5398 u84 84) u112 112),Z1850,Z1850⟩,⟨Z2666,(R Z5984 u24 24),Z2666,Z2666⟩,⟨Z3382,Z7139,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7510 u24 24),(R u1 Z43 1)⟩,⟨(R u93 Z1299 93),Z4652,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,(R Z5538 u96 96),Z2133,Z2133⟩,⟨Z2846,Z6512,Z2846,Z2846⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3866,Z7603,(R (R Z296 u72 72) u102 102)⟩,⟨(R u60 Z1431 60),(R Z4824 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),Z5648,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u124 124),(R Z6805 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4290 u84 84),Z7707,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,(R Z5325 u84 84),Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R Z5759 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3207 u94 94),Z7028,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z1105,Z4507,(R (R Z7832 u64 64) u108 108),Z1105⟩,⟨(R Z1894 u39 39),Z5425,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2734,Z6064,Z2734,Z2734⟩,⟨Z3462,(R (R Z7208 u74 74) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z7531,(R u1 Z100 1)⟩,⟨(R Z1355 u94 94),Z4690,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2183 u108 108),Z5568,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2877,(R Z6568 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3950,(R Z7637 u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R Z4843 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),(R Z5674 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3037,Z6830,Z3037,Z3037⟩⟩,⟨⟨(R Z931 u84 84),(R Z4351 u112 112),(R Z7732 u64 64),(R Z931 u84 84)⟩,⟨Z1800,(R (R Z5347 u84 84) u112 112),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R (R Z5802 u102 102) u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3260,(R Z7083 u24 24),Z3260,Z3260⟩⟩,⟨⟨(R Z1142 u94 94),(R (R Z4534 u96 96) u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u103 Z2004 103),Z5452,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2756,(R Z6168 u64 64),Z2756,Z2756⟩,⟨Z3512,(R Z7252 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R Z7550 u108 108),Z141⟩,⟨Z1385,Z4732,Z1385,Z1385⟩,⟨Z2231,Z5592,Z2231,Z2231⟩,⟨Z2893,(R Z6628 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u15 Z524 15),(R Z4010 u72 72),(R (R Z7659 u24 24) u64 64),(R u15 Z524 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z4863 u72 72) u112 112),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2457 u16 16),Z5707,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u60 Z3060 60),Z6860,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z986 u84 84),Z4393,Z7761,(R Z986 u84 84)⟩,⟨Z1829,(R (R Z5371 u84 84) u96 96),Z1829,Z1829⟩,⟨(R u113 Z2615 113),(R Z5846 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3325,Z7105,Z3325,Z3325⟩⟩,⟨⟨Z1179,Z4562,Z1179,Z1179⟩,⟨(R u103 Z2025 103),Z5488,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2789,Z6272,Z2789,Z2789⟩,⟨Z3561,(R Z7320 u24 24),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R (R Z7336 u24 24) u108 108),(R u1 Z7 1)⟩,⟨Z1184,Z4575,Z1184,Z1184⟩,⟨Z2030,Z5495,Z2030,Z2030⟩,⟨Z2802,Z6408,Z2802,Z2802⟩⟩,⟨⟨(R Z162 u12 12),Z3774,Z7555,(R Z162 u12 12)⟩,⟨Z1393,(R (R (R Z4790 u72 72) u84 84) u102 102),Z1393,Z1393⟩,⟨(R Z2236 u108 108),(R Z5598 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2927 113),(R Z6648 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4024 u72 72),(R (R Z7666 u24 24) u64 64),(R Z536 u12 12)⟩,⟨(R u93 Z1590 93),(R (R Z4870 u72 72) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z5715 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u60 Z3068 60),Z6869,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z997,(R Z4404 u112 112),(R Z7775 u64 64),Z997⟩,⟨Z1834,(R (R Z5377 u84 84) u112 112),Z1834,Z1834⟩,⟨(R u60 Z2633 60),(R Z5856 u112 112),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3335,(R (R Z7111 u24 24) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7494 u108 108),(R u65 Z30 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R Z4606 u102 102),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z5522,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u103 Z2827 103),(R (R Z6468 u24 24) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7582,(R u65 Z232 65)⟩,⟨Z1412,(R Z4811 u72 72),Z1412,Z1412⟩,⟨(R Z2264 u12 12),(R Z5633 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2979,(R Z6712 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4047 u72 72),(R Z7690 u108 108),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4897 u72 72) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5742 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3176,Z6957,Z3176,Z3176⟩⟩,⟨⟨(R u29 Z1057 29),Z4466,Z7806,(R u29 Z1057 29)⟩,⟨Z1860,(R Z5406 u84 84),Z1860,Z1860⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6004 u108 108),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3395,(R Z7152 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R Z7515 u108 108),(R u65 Z65 65)⟩,⟨Z1321,Z4667,Z1321,Z1321⟩,⟨Z2149,Z5545,Z2149,Z2149⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6532 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z314 15),Z3876,Z7610,(R u15 Z314 15)⟩,⟨(R u29 Z1469 29),(R (R Z4829 u72 72) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z5656 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3004 60),Z6812,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z899,(R Z4300 u84 84),(R Z7715 u108 108),Z899⟩,⟨Z1762,(R Z5330 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z5772,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3235 u64 64),(R (R Z7041 u24 24) u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4517 u96 96) u102 102),Z7846,(R Z1119 u24 24)⟩,⟨Z1928,(R Z5432 u96 96),Z1928,Z1928⟩,⟨Z2744,Z6084,Z2744,Z2744⟩,⟨Z3488,(R (R Z7214 u64 64) u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7538 u64 64),(R u65 Z115 65)⟩,⟨Z1363,(R Z4696 u112 112),Z1363,Z1363⟩,⟨Z2189,Z5575,Z2189,Z2189⟩,⟨Z2882,Z6588,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z446 65),(R Z3994 u72 72),(R (R Z7642 u24 24) u64 64),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),(R (R Z4849 u72 72) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R Z5688 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨Z941,Z4368,(R Z7740 u64 64),Z941⟩,⟨Z1818,(R Z5356 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R (R Z5809 u102 102) u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7088 u108 108),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z1148,(R Z4539 u96 96),Z1148,Z1148⟩,⟨(R u103 Z2011 103),(R (R Z5459 u96 96) u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2771,(R Z6200 u74 74),Z2771,Z2771⟩,⟨Z3527,Z7307,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7362,(R u1 Z18 1)⟩,⟨Z1192,Z4588,Z1192,Z1192⟩,⟨Z2044,(R Z5501 u112 112),Z2044,Z2044⟩,⟨(R Z2811 u39 39),(R Z6424 u108 108),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z166 u12 12),Z3800,(R Z7565 u64 64),(R Z166 u12 12)⟩,⟨Z1400,(R (R Z4797 u72 72) u84 84),Z1400,Z1400⟩,⟨(R Z2240 u108 108),(R (R Z5603 u96 96) u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2939 113),Z6664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4028 u72 72),(R (R Z7670 u24 24) u108 108),(R u76 Z547 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4875 u72 72) u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2500 49),(R (R (R Z5720 u96 96) u102 102) u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6882 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z1004,Z4418,Z7785,Z1004⟩,⟨Z1838,(R (R Z5383 u84 84) u102 102),Z1838,Z1838⟩,⟨Z2644,(R Z5864 u112 112),Z2644,Z2644⟩,⟨Z3351,Z7119,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7501 u24 24),Z35⟩,⟨(R u29 Z1267 29),(R Z4615 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2090 45),Z5530,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2831,(R Z6484 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z250,Z3832,(R Z7587 u64 64),Z250⟩,⟨(R u60 Z1417 60),(R (R Z4815 u72 72) u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2302 45),(R Z5638 u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2991,Z6793,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4266 u84 84),Z7697,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5314 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R Z5748 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),(R Z6977 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4478 u102 102),(R Z7816 u64 64),(R u93 Z1077 93)⟩,⟨Z1867,(R Z5417 u84 84),Z1867,Z1867⟩,⟨(R u49 Z2693 49),Z6020,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3413,(R Z7174 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3691,Z7519,(R Z87 u74 74)⟩,⟨Z1329,Z4672,Z1329,Z1329⟩,⟨Z2157,(R Z5552 u102 102),Z2157,Z2157⟩,⟨Z2870,Z6540,Z2870,Z2870⟩⟩,⟨⟨(R u103 Z345 103),Z3880,(R Z7622 u64 64),(R u103 Z345 103)⟩,⟨(R u29 Z1474 29),(R Z4834 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z5661 u96 96),Z2329,Z2329⟩,⟨(R u60 Z3008 60),(R Z6820 u24 24),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z906,(R Z4312 u84 84),Z7720,Z906⟩,⟨(R Z1787 u39 39),(R Z5336 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),(R Z5781 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3244,Z7057,Z3244,Z3244⟩⟩,⟨⟨Z1127,(R Z4527 u96 96),Z1127,Z1127⟩,⟨Z1940,Z5441,Z1940,Z1940⟩,⟨Z2748,(R Z6124 u24 24),Z2748,Z2748⟩,⟨Z3498,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7542,(R u65 Z125 65)⟩,⟨Z1374,(R Z4704 u112 112),Z1374,Z1374⟩,⟨Z2209,(R Z5580 u112 112),Z2209,Z2209⟩,⟨Z2886,(R Z6603 u108 108),Z2886,Z2886⟩⟩,⟨⟨Z479,(R Z3999 u72 72),(R Z7646 u24 24),Z479⟩,⟨(R u29 Z1509 29),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5694,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3048 u124 124),(R Z6847 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z979,(R Z4377 u96 96),Z7744,Z979⟩,⟨Z1822,(R Z5362 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z5816 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7094 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z1167,(R Z4548 u96 96),Z1167,Z1167⟩,⟨(R u103 Z2016 103),(R Z5468 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2781 u102 102),(R Z6216 u74 74),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3534,Z7311,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z7390,(R u65 Z22 65)⟩,⟨Z1197,(R Z4596 u102 102),Z1197,Z1197⟩,⟨Z2048,Z5511,Z2048,Z2048⟩,⟨(R u103 Z2816 103),Z6440,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3813,(R Z7570 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1404,(R Z4801 u72 72),Z1404,Z1404⟩,⟨(R u60 Z2245 60),Z5610,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2949 60),Z6680,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4032 u72 72) u112 112),(R Z7676 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4887 u72 72),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5732 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6946,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4427 u96 96),(R Z7797 u108 108),(R Z1011 u24 24)⟩,⟨Z1845,(R (R Z5388 u84 84) u102 102),Z1845,Z1845⟩,⟨(R u60 Z2648 60),Z5960,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3359,Z7126,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7505 u24 24) u108 108),(R u1 Z39 1)⟩,⟨(R u93 Z1287 93),(R Z4620 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R Z5535 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6500,Z2840,Z2840⟩⟩,⟨⟨Z270,Z3860,Z7599,Z270⟩,⟨Z1424,(R Z4820 u72 72),Z1424,Z1424⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5643 u112 112),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2995 u124 124),(R Z6799 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4280 u84 84) u102 102),(R Z7704 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R Z5320 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2525 49),(R Z5755 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3198,(R Z7015 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z1095,(R Z4495 u112 112),(R (R Z7826 u64 64) u108 108),Z1095⟩,⟨Z1871,Z5421,Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z6036 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3424,(R Z7205 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,Z7523,(R u1 Z91 1)⟩,⟨Z1342,Z4680,Z1342,Z1342⟩,⟨Z2162,(R Z5557 u102 102),Z2162,Z2162⟩,⟨Z2874,Z6556,Z2874,Z2874⟩⟩,⟨⟨Z360,Z3884,(R Z7634 u24 24),Z360⟩,⟨(R u93 Z1489 93),(R Z4839 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),(R Z5667 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3015,(R Z6826 u24 24),Z3015,Z3015⟩⟩,⟨⟨Z927,(R Z4326 u96 96),Z7727,Z927⟩,⟨(R u103 Z1797 103),(R Z5342 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),(R Z5798 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3255,Z7062,Z3255,Z3255⟩⟩,⟨⟨Z1134,(R Z4531 u96 96),Z1134,Z1134⟩,⟨Z1948,Z5447,Z1948,Z1948⟩,⟨Z2753,Z6148,Z2753,Z2753⟩,⟨Z3505,(R Z7242 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7546 u108 108),(R u65 Z129 65)⟩,⟨Z1382,Z4718,Z1382,Z1382⟩,⟨Z2215,Z5588,Z2215,Z2215⟩,⟨Z2890,Z6616,Z2890,Z2890⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4006 u72 72) u96 96),(R Z7654 u24 24),(R Z483 u12 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z4859 u72 72) u102 102),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2440,(R Z5700 u112 112),Z2440,Z2440⟩,⟨(R u60 Z3054 60),(R Z6855 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4385 u102 102),(R Z7752 u108 108),(R Z983 u84 84)⟩,⟨Z1826,(R (R Z5367 u84 84) u96 96),Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z5842,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3320,Z7099,Z3320,Z3320⟩⟩,⟨⟨(R Z1173 u24 24),(R Z4553 u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5477 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2785 u102 102),(R (R Z6232 u64 64) u74 74),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3542,Z7317,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7490,(R u65 Z26 65)⟩,⟨Z1231,(R Z4600 u102 102),Z1231,Z1231⟩,⟨(R Z2052 u39 39),Z5517,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2820,(R Z6456 u24 24),Z2820,Z2820⟩⟩,⟨⟨(R Z218 u13 13),Z3821,(R Z7576 u24 24),(R Z218 u13 13)⟩,⟨Z1408,(R Z4806 u72 72),Z1408,Z1408⟩,⟨Z2253,(R (R Z5620 u102 102) u112 112),Z2253,Z2253⟩,⟨(R u60 Z2962 60),Z6696,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4042 u72 72),(R (R Z7684 u24 24) u64 64),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4892 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5737 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6951,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1042,(R Z4450 u112 112),(R Z7801 u108 108),Z1042⟩,⟨Z1851,(R Z5399 u84 84),Z1851,Z1851⟩,⟨(R Z2675 u124 124),Z5988,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3385,Z7142,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R (R Z7511 u24 24) u64 64),(R u1 Z44 1)⟩,⟨Z1304,(R Z4655 u112 112),Z1304,Z1304⟩,⟨Z2136,(R Z5540 u96 96),Z2136,Z2136⟩,⟨Z2852,Z6516,Z2852,Z2852⟩⟩,⟨⟨Z300,Z3868,(R Z7604 u64 64),Z300⟩,⟨(R Z1434 u12 12),(R Z4825 u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2316 109),Z5649,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z6806 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z883,(R Z4292 u84 84),Z7708,Z883⟩,⟨Z1753,(R Z5326 u84 84),Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z5760 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3208 u94 94),Z7029,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z1114,Z4511,Z7835,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5426 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2736,Z6068,Z2736,Z2736⟩,⟨Z3463,(R Z7209 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R Z7532 u108 108),(R u1 Z101 1)⟩,⟨(R (R Z1356 u74 74) u94 94),Z4692,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5570,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2878,Z6572,Z2878,Z2878⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3954 u112 112),(R Z7638 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R (R Z4844 u72 72) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5675 u102 102) u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3038,Z6833,Z3038,Z3038⟩⟩,⟨⟨(R Z932 u84 84),(R Z4352 u112 112),Z7733,(R Z932 u84 84)⟩,⟨(R u103 Z1808 103),(R Z5350 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),(R Z5803 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3261,Z7084,Z3261,Z3261⟩⟩,⟨⟨(R Z1143 u94 94),(R (R Z4535 u96 96) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u103 Z2007 103),(R Z5454 u96 96),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2757,(R Z6172 u74 74),Z2757,Z2757⟩,⟨Z3514,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z147,Z3767,(R (R Z7551 u64 64) u108 108),Z147⟩,⟨Z1386,(R (R Z4786 u72 72) u84 84),Z1386,Z1386⟩,⟨Z2232,(R Z5593 u112 112),Z2232,Z2232⟩,⟨(R u49 Z2895 49),(R Z6632 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4014 u72 72) u102 102),(R (R Z7660 u24 24) u108 108),(R u15 Z525 15)⟩,⟨(R u29 Z1566 29),(R Z4864 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5708 u96 96) u102 102),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u60 Z3061 60),(R Z6862 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z988,Z4396,(R Z7762 u64 64),Z988⟩,⟨Z1830,(R (R Z5372 u84 84) u96 96),Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z5849,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3327,(R Z7106 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z1180,Z4564,Z1180,Z1180⟩,⟨(R u103 Z2026 103),(R Z5489 u112 112),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2791,Z6284,Z2791,Z2791⟩,⟨Z3563,Z7323,Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41458 ok41458)
