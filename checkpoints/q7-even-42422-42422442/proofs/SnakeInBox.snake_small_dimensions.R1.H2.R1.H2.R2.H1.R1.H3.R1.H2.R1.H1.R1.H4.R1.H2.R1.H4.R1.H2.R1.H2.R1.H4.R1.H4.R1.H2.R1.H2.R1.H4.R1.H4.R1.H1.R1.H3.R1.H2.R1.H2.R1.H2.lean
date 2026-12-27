import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s26369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939293736) (lf 57349) (lf 57349)) (node (lf 103915728511117) (lf 1144013269854748702) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712331) (lf 747682760227078164) (lf 1712331) (lf 1712331)) (node (lf 136905641205973) (lf 9076734923155465437220) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9740205138888510980100) (lf 1135001672419401772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702591025301) (lf 7822230229749414133804) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 1130531062167699512) (lf 778333) (lf 778333)) (lf 136905708339384)) (node (node (lf 10182981046450943836164) (lf 136347495137296) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548443) (lf 7822338320538517733428) (lf 1548443) (lf 1548443)) (node (lf 1925283) (lf 9076626821371245559816) (lf 1925283) (lf 1925283)) (lf 3195157)) (node (node (lf 88255274378863047984037892) (lf 1135043453861691408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1761481) (lf 1144031961552781398) (lf 1761481) (lf 1761481)) (node (lf 139104127639725) (lf 882802293517877262) (lf 139104127639725) (lf 139104127639725)) (lf 3547567))) (node (node (node (lf 1335435) (lf 138549404860432) (lf 1335435) (lf 1335435)) (node (lf 11142328842320922066958) (lf 1135024762163740702) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436416017) (lf 1044920335768289302) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 8560172046994641551398) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 24740957888523) (lf 98966986031156) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633258023) (lf 7896161321232462676012) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056403) (lf 1130537660848177232) (lf 2056403) (lf 2056403)) (lf 1139548161054572732)) (node (node (lf 14429642899) (lf 819749693805658128) (lf 14429642899) (lf 14429642899)) (node (lf 4094009373) (lf 9150485880549023481910) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 792724803277864972) (lf 15638241477) (lf 15638241477)) (lf 3473695)) (node (node (lf 100617059360903) (lf 1116988373152940060) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416009) (lf 96767426232328) (lf 5436416009) (lf 5436416009)) (node (lf 8523735087) (lf 6789077440436839301140) (lf 8523735087) (lf 8523735087)) (lf 3342681))) (node (node (node (lf 11074084997) (lf 10939072542) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 954862082686615592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1107975678689460260) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 1044949474571255888) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112161729912964) (lf 1135019267223158860) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925158) (lf 9150395804158429397038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 1130538762238869612) (lf 16980353229) (lf 16980353229)) (lf 1040481)) (node (node (lf 1269787) (lf 98962489376784) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 9298122893429356281928) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 6051198666989325418510) (lf 16040927463) (lf 16040927463)) (lf 3457321)) (node (node (lf 10920940896786378440740) (lf 1144026463994478620) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15772262603) (lf 1130494775330652172) (lf 15772262603) (lf 15772262603)) (node (lf 893033) (lf 9076861015148939018260) (lf 893033) (lf 893033)) (lf 3244399))) (node (node (node (lf 9597689991) (lf 6442778659) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 116554675683368) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577716439) (lf 101166881374235) (lf 16577716439) (lf 16577716439)) (node (lf 8121147449) (lf 9076861048134287851600) (lf 8121147449) (lf 8121147449))) (node (node (lf 1225023080250851340) (lf 138546787385411) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1515703) (lf 9298122879135705120814) (lf 1515703) (lf 1515703)) (node (lf 827459) (lf 7674584199774221926408) (lf 827459) (lf 827459)) (lf 3211529)) (node (node (lf 86441664369572064459407374) (lf 954875276826345488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 680003) (lf 1135019264605683788) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 8781325797102559870990) (lf 136355080093924) (lf 136355080093924)) (lf 3359031)) (node (node (lf 59926403964965) (lf 109955994943518) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 747682759824424974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727329415253) (lf 828759099465728036) (lf 68727329415253) (lf 68727329415253)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 94568939094032) (lf 286727) (lf 286727)) (node (lf 130303739076749) (lf 1135017065582231582) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 1130517865612050452) (lf 16040730767) (lf 16040730767)) (node (lf 139104664461493) (lf 828759099599945766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9740205152083120300036) (lf 954858789453594670) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007711) (lf 1044942876092203076) (lf 1007711) (lf 1007711)) (lf 1007731)) (node (node (lf 12147925125) (lf 116553869934608) (lf 12147925125) (lf 12147925125)) (node (lf 1564827) (lf 9150539922645040398388) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 8559928838321111941132) (lf 7315726437) (lf 7315726437)) (lf 3162391)) (node (node (lf 125906229502117) (lf 6442696732) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 1135043453861691488) (lf 1892567) (lf 1892567)) (node (lf 130307497500845) (lf 1107982274886811662) (lf 130307497500845) (lf 130307497500845)) (lf 3293509))) (node (node (node (lf 872488965) (lf 94568939094044) (lf 872488965) (lf 872488965)) (node (lf 97318524510351) (lf 139646433230878) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027423944) (lf 1098963531296833558) (lf 14027423944) (lf 14027423944)) (node (lf 113038991888536552793096246) (lf 9002947947960004640806) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 42333143965709) (lf 1144013269854871604) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 963864884700430380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 1130534363923857512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523800687)) (node (node (lf 963870385950048390) (lf 94564442800144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548461) (lf 9298113876334496874550) (lf 1548461) (lf 1548461)) (node (lf 15906676901) (lf 936845488912203788) (lf 15906676901) (lf 15906676901)) (lf 3195173)) (node (node (lf 1035927981061849222) (lf 963869282075574300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012101) (lf 1130511267736879112) (lf 15638012101) (lf 15638012101)) (node (lf 16040943791) (lf 7674584206371291693076) (lf 16040943791) (lf 16040943791)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 100066497314846) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 918834384642424872) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 828753601303609382) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805189939383) (lf 1099005864239333480) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 25840603766799) (lf 1117009263874179139) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 900815589428756526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 792710509358055432) (lf 6510338079) (lf 6510338079)) (lf 991329)) (node (node (lf 1269899) (lf 900819985864507408) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 9298276015816687157320) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 7674512145478718750734) (lf 16577847527) (lf 16577847527)) (lf 3440941)) (node (node (lf 7181017131) (lf 1135023662652096540) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921869) (lf 882790748511567884) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385143260479568) (lf 8560036930209727168534) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3408241))) (node (node (node (lf 11208351879) (lf 138549404860456) (lf 11208351879) (lf 11208351879)) (node (lf 93089501971846011145191444) (lf 1117010363385823272) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510272597) (lf 138002669371472) (lf 6510272597) (lf 6510272597)) (lf 66528306077753)) (node (node (lf 1543675923) (lf 1135043456478969976) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 1144009971320225838) (lf 16711622837) (lf 16711622837)) (node (lf 843843) (lf 6789149491433807593480) (lf 843843) (lf 843843)) (lf 3326217)) (node (node (lf 352291) (lf 1144026463994478608) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080077512) (lf 6789140487533087719438) (lf 136355080077512) (lf 136355080077512)) (lf 3178809)) (node (node (lf 11068532865973856059428) (lf 94564442800158) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912724033677) (lf 828747553117241358) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329169461) (lf 7674674287159932289060) (lf 68727329169461) (lf 68727329169461)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 109955995164688) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1144026463994478622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1958031) (lf 1130533258775068692) (lf 1958031) (lf 1958031)) (node (lf 9298276040563618382004) (lf 1071953479478394918) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1138699) (lf 95668451147822) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 9298059827641410191404) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 1237015) (lf 95660598951952) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 9371909858729212428340) (lf 2056371) (lf 2056371)) (node (lf 7852630117) (lf 6125057699778824273932) (lf 7852630117) (lf 7852630117)) (lf 3391773)) (node (node (lf 1026915284114751620) (lf 6442778652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 129752774959212) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 9076626824669780443150) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539277))) (node (node (node (lf 1409392645) (lf 116553870237724) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221927) (lf 900814488306286632) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 96768030105636) (lf 16309215443) (lf 16309215443)) (node (lf 136905775538359) (lf 9003083055948826001446) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 81000834017446539126980612) (lf 1116992771199623222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 1135001672419639340) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 1130538761970434152) (lf 6510321693) (lf 6510321693)) (lf 1148555360443547838)) (node (node (lf 1237129) (lf 963865983540641808) (lf 1237129) (lf 1237129)) (node (lf 16980091053) (lf 1144014369366736950) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041038983332) (lf 7674674273965792755724) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162407)) (node (node (lf 57727112241189) (lf 100062001020956) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012041) (lf 1062934733338279944) (lf 15638012041) (lf 15638012041)) (node (lf 17114718383) (lf 8560036929110215540756) (lf 17114718383) (lf 17114718383)) (lf 3195235))) (node (node (node (lf 7231862348606289805445) (lf 10939531294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308936883) (lf 109957605818408) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 936839992360697894) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 8560226100085774745656) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745222795) (lf 1117010363385823299) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136297) (lf 918829987938271278) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 792711608869699592) (lf 1827031) (lf 1827031)) (lf 3260675)) (node (node (lf 10478164998020038606868) (lf 1135007169977434128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564849) (lf 9150539935839179931724) (lf 1564849) (lf 1564849)) (node (lf 16577781927) (lf 9076464695083194810382) (lf 16577781927) (lf 16577781927)) (lf 3408175)) (node (node (lf 11745468587) (lf 1135024762163740700) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1130533258238197772) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 9002839852772854530070) (lf 16577896691) (lf 16577896691)) (lf 3359091))) (node (node (node (lf 1368199) (lf 819749701120606252) (lf 1368199) (lf 1368199)) (node (lf 101716973740197) (lf 138546787385384) (lf 101716973740197) (lf 101716973740197)) (node (lf 8120967255) (lf 138004548419692) (lf 8120967255) (lf 8120967255)) (lf 8121032761)) (node (node (lf 12013723795) (lf 1144052854756982908) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 7822239241346715402292) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 936845488643768328) (lf 1892581) (lf 1892581)) (lf 3260687)) (node (node (lf 1400995) (lf 1144030862041055248) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 1117009263874277460) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726059) (lf 6789149494732342476814) (lf 15906726059) (lf 15906726059)) (lf 3326265)) (node (node (lf 97318390292645) (lf 1116988373152940062) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1130517865209397262) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028083) (lf 9076626836764408348708) (lf 139104933028083) (lf 139104933028083)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 6442737680) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 1135023662652096542) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 747682760361295894) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 8707691956389057855526) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 1135002771931029550) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 918828888426643500) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 1130531063778312272) (lf 1827027) (lf 1827027)) (lf 139104664527069)) (node (node (lf 47832447049751) (lf 136347495235600) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 9298276004821570879540) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517)) (lf 3522845)) (node (node (lf 30239724216359) (lf 94564442800156) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028805) (lf 698140414741495816) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 9076734911060837531662) (lf 1957999) (lf 1957999)) (lf 3178841))) (node (node (node (lf 4630683653) (lf 6442999836) (lf 4630683653) (lf 4630683653)) (node (lf 105015105872015) (lf 900815587817930792) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933445) (lf 936838892849070116) (lf 5704933445) (lf 5704933445)) (node (lf 136905775440087) (lf 1071957878195994680) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112159649513604) (lf 954875276826345539) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968418983) (lf 9372080991117006307372) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241755165) (lf 1130537662727225452) (lf 6241755165) (lf 6241755165)) (lf 1040509)) (node (node (lf 1515669) (lf 1144009971319816208) (lf 1515669) (lf 1515669)) (node (lf 8523341879) (lf 7822338331533634011208) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 9002839847275296391180) (lf 7047274535) (lf 7047274535)) (lf 3309863)) (node (node (lf 31338833158153) (lf 954875276826345500) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 1098963530357309448) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976913) (lf 8560117993903508357140) (lf 7449976913) (lf 7449976913)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 95668450738216) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 954875276826345512) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1062940781927301158) (lf 1761367) (lf 1761367)) (node (lf 8121147497) (lf 9003056044246666379320) (lf 8121147497) (lf 8121147497))) (node (node (lf 44531361898509) (lf 1144031961552699459) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405189058262892584) (lf 9298113871936450363438) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 794705) (lf 6789077433839769534472) (lf 794705) (lf 794705)) (lf 3350935)) (node (node (lf 52228882882575) (lf 109957605818384) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 9150548943038434689100) (lf 1515697) (lf 1515697)) (node (lf 108807751456828358694338600) (lf 6789077437138304417806) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391797)) (node (node (lf 15772016811) (lf 139646433230876) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 1130484879860072462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880243) (lf 7231871364596804927524) (lf 16577880243) (lf 16577880243)) (lf 3342709))) (node (node (node (lf 40134925950983) (lf 94568939520044) (lf 40134925950983) (lf 40134925950983)) (node (lf 134702322573461) (lf 1144052852273938472) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549291054145634376) (lf 135251742646390) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 136905641238713)) (node (node (lf 29139004465171) (lf 109955994845200) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558540946620442) (lf 900818887963639860) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 29139809902597) (lf 1144031961552699408) (lf 29139809902597) (lf 29139809902597)) (node (lf 1026937276964864197) (lf 9372062998708729348180) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8389500973) (lf 8707610878401625505806) (lf 8389500973) (lf 8389500973)) (lf 3473723)) (node (node (lf 130303739125925) (lf 963869282075574302) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1130533258372415502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576181) (lf 8560226089090658467876) (lf 139104664576181) (lf 139104664576181)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 10938974224) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 100062001020958) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827025) (lf 96767426330644) (lf 1827025) (lf 1827025)) (node (lf 136905641205941) (lf 8781695104366632828964) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79791760605864921497911300) (lf 1144008874291871788) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702859460757) (lf 7896017206044386557996) (lf 134702859460757) (lf 134702859460757)) (node (lf 761931) (lf 1062950677531951160) (lf 761931) (lf 761931)) (lf 136905574121656)) (node (node (lf 10182981059645083369476) (lf 138546786828304) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 918833286473154612) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (lf 3277077)) (node (node (lf 88255274414891845003001860) (lf 1144050653250650128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1892553) (lf 9298276023513268551766) (lf 1892553) (lf 1892553)) (node (lf 130307900154029) (lf 936845489046421518) (lf 130307900154029) (lf 130307900154029)) (lf 3178821))) (node (node (node (lf 1335443) (lf 138546787147792) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852366) (lf 1144031961552699422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223377) (lf 1130531059885998102) (lf 6510223377) (lf 6510223377)) (node (lf 113039213253971786519593046) (lf 8560226090190170095654) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 42334217674763) (lf 1116991671687995444) (lf 42334217674763) (lf 42334217674763)) (node (lf 65424633159703) (lf 954857685445673004) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 1130538760359821392) (lf 1728667) (lf 1728667)) (lf 1139548160517701820)) (node (node (lf 12282159239) (lf 900814488306286608) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 9298059833138968330294) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 6789149493632830849036) (lf 15638241445) (lf 15638241445)) (lf 3490079)) (node (node (lf 127005875364007) (lf 1144009971319816220) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 828747552714588168) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538450182190) (lf 6125057704176870785044) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 94568939094046) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 98962489376808) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 96768164585510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323415) (lf 1071971072335528016) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171471) (lf 1144026463994478659) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9297969756748374245422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1130538762373087342) (lf 1826911) (lf 1826911)) (lf 1024121)) (node (node (lf 237595) (lf 1116991671687872528) (lf 237595) (lf 237595)) (node (lf 1564847) (lf 1117002666804510792) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 6124985643284297842702) (lf 16577798375) (lf 16577798375)) (lf 3309867)) (node (node (lf 10920940888539839889416) (lf 963886874261880860) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1925323) (lf 96767426265100) (lf 1925323) (lf 1925323)) (node (lf 7315726417) (lf 7674584207470803320854) (lf 7315726417) (lf 7315726417)) (lf 3260783))) (node (node (node (lf 11208302727) (lf 10939531304) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 1135023662652096552) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967038103) (lf 101166882185272) (lf 14967038103) (lf 14967038103)) (node (lf 8121131113) (lf 9076861061328427384936) (lf 8121131113) (lf 8121131113))) (node (node (lf 1225023080250851336) (lf 139646433230883) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 827427) (lf 8560027915313891016712) (lf 827427) (lf 827427)) (lf 3227913)) (node (node (lf 1335331) (lf 963882476215304208) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1144026463994642508) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 9002686725987477143566) (lf 128108541542600) (lf 128108541542600)) (lf 3408183)) (node (node (lf 59927477723173) (lf 6442778654) (lf 59927477723173) (lf 59927477723173)) (node (lf 112713566560397) (lf 1130494775464869902) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 936845490522816548) (lf 68727597867061) (lf 68727597867061)) (lf 3277175)))) (node (node (node (node (lf 548871) (lf 95668450738192) (lf 548871) (lf 548871)) (node (lf 6936768500368374268044) (lf 963882476215304222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663119) (lf 1044920335634071572) (lf 1663119) (lf 1663119)) (node (lf 139104664330421) (lf 936845490657034278) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13490004103) (lf 954858784151855150) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 9371756731943835041836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 1130531062973005892) (lf 680011) (lf 680011)) (lf 2072827)) (node (node (lf 14295408773) (lf 6442696720) (lf 14295408773) (lf 14295408773)) (node (lf 2056383) (lf 9371900851529957670964) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 792714907673067532) (lf 7852597349) (lf 7852597349)) (lf 3277079)) (node (node (lf 125905692565637) (lf 136347495153692) (lf 125905692565637) (lf 125905692565637)) (node (lf 1761415) (lf 1144050653250650208) (lf 1761415) (lf 1761415)) (node (lf 139104127393965) (lf 7674674275065304383502) (lf 139104127393965) (lf 139104127393965)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 95668450738204) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221931) (lf 1135043453861691422) (lf 131403519221931) (lf 131403519221931)) (node (lf 5839167571) (lf 1107970730551590934) (lf 5839167571) (lf 5839167571)) (node (lf 113039213253971785714155574) (lf 9076734924254977064998) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 42334217707533) (lf 900819985864613942) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730988573316399126) (lf 9298122878036193493036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 1099005862830047336) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718)) (node (node (lf 1237141) (lf 1116987273641295888) (lf 1237141) (lf 1237141)) (node (lf 2072765) (lf 963870382258569270) (lf 2072765) (lf 2072765)) (node (lf 16443547845) (lf 1044931879969292300) (lf 16443547845) (lf 16443547845)) (lf 3260709)) (node (node (lf 8486322024707295297670) (lf 98962489376796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1130517864806744072) (lf 13490495625) (lf 13490495625)) (node (lf 17114718439) (lf 8560027921910960783380) (lf 17114718439) (lf 17114718439)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 116553870237726) (lf 11074183301) (lf 11074183301)) (node (lf 3557187603) (lf 100062001020968) (lf 3557187603) (lf 3557187603)) (node (lf 134704470204565) (lf 1130504672680280102) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968363734) (lf 1108015262517346412) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 25840603750407) (lf 1135023662652096579) (lf 25840603750407) (lf 25840603750407)) (node (lf 1515577) (lf 9150485876150976970798) (lf 1515577) (lf 1515577)) (node (lf 8523604055) (lf 6789032397843495747592) (lf 8523604055) (lf 8523604055)) (lf 3162371)) (node (node (lf 33537050976269) (lf 918834384642424848) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 9372062992111659581512) (lf 17114325167) (lf 17114325167)) (node (lf 1958119) (lf 8707529813608332689422) (lf 1958119) (lf 1958119)) (lf 3457325)) (node (node (lf 3154468875) (lf 1144030862041055260) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 1130517865075179532) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 828759098526203926) (lf 1990771) (lf 1990771)) (lf 3457393))) (node (node (node (lf 1171591) (lf 139648916504616) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337380) (lf 1135024762163740712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167561) (lf 127555161251944) (lf 5839167561) (lf 5839167561)) (lf 8121131065)) (node (node (lf 5570207763) (lf 1135043453861691459) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 9298276001523035996206) (lf 16711622837) (lf 16711622837)) (node (lf 942187) (lf 8560036922513145774088) (lf 942187) (lf 942187)) (lf 3195149)) (node (node (lf 417827) (lf 116554675683344) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 963886874932985940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925227) (lf 7674584203072756809742) (lf 1925227) (lf 1925227)) (lf 3211577)) (node (node (lf 11068532857727317475340) (lf 1116987273641295902) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 882790748645785614) (lf 130306155323533) (lf 130306155323533)) (node (lf 112434676557187077582389332) (lf 8560118002699601379364) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 116559171977232) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 963886874261880862) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159822) (lf 1098963531162615828) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9150688575524852891828) (lf 1107982276497424422) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1006739467) (lf 95663954616366) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 1098986071620747332) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 30238650327059) (lf 109955994943504) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 1116991671688233012) (lf 1400987) (lf 1400987)) (node (lf 7315693637) (lf 792723703766220812) (lf 7315693637) (lf 7315693637)) (lf 3440925)) (node (node (lf 1026919682161262724) (lf 136347495235612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 698134917183275016) (lf 5436416069) (lf 5436416069)) (node (lf 1135037413930401964) (lf 7674728318260832927758) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 117653515821084) (lf 2483134469) (lf 2483134469)) (node (lf 105015240155279) (lf 918828887084204072) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672231) (lf 936849889374634040) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 112711552835723) (lf 1135007172595253302) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 1144008871808598060) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 1071986464089030764) (lf 6241820749) (lf 6241820749)) (lf 1148555359906676926)) (node (node (lf 1515671) (lf 95663954444304) (lf 1515671) (lf 1515671)) (node (lf 1564735) (lf 9298276005921082507318) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 8560117989505461846028) (lf 1892455) (lf 1892455)) (lf 3211559)) (node (node (lf 31338833174537) (lf 109957605818396) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696983726) (lf 828759098391986196) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309923))) (node (node (node (lf 1105927) (lf 138546787147806) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 1117002666804314152) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 1130517866820010022) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 9002947957855609290808) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 1135024762163740707) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119913) (lf 9371864819434403758126) (lf 66524279119913) (lf 66524279119913)) (node (lf 17114587351) (lf 6789041405042750504968) (lf 17114587351) (lf 17114587351)) (lf 3293443)) (node (node (lf 10478164998020038606860) (lf 918844280247222288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685090993) (lf 9298113888429124780108) (lf 12685090993) (lf 12685090993)) (node (lf 1892519) (lf 6051207674188580175886) (lf 1892519) (lf 1892519)) (lf 3457327)) (node (node (lf 11611234443) (lf 1144031961552699420) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 1098963530625744908) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443662547) (lf 9076861016248450646038) (lf 16443662547) (lf 16443662547)) (lf 3195253))) (node (node (node (lf 1122313) (lf 918828892922937388) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 139646433230888) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510256201) (lf 130853696135278) (lf 6510256201) (lf 6510256201)) (lf 136905775554793)) (node (node (lf 14161436819) (lf 1144052852273938499) (lf 14161436819) (lf 14161436819)) (node (lf 516147) (lf 819754094670823476) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 1044931879700856840) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 1466531) (lf 117654187327504) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1135023662652194900) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 7231871352502177021966) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359035)) (node (node (lf 97318390292621) (lf 1144009971319816222) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 1044920335231418382) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905641320661) (lf 7674728330355460833316) (lf 136905641320661) (lf 136905641320661)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 10939531280) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 1144030862041055262) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 96767426347030) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 8781478932684030279718) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7453250302387237781643) (lf 1144009973803499566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 9150503889449974857772) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1062963871671484496) (lf 2056415) (lf 2056415)) (lf 139104664527037)) (node (node (lf 10256777031044682629126) (lf 138546786926608) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074925) (lf 9372062981116543303732) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 88858040197222780681601030) (lf 1116987273641295900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 738675560167014408) (lf 4899512329) (lf 4899512329)) (node (lf 7449960495) (lf 9076842997451894620174) (lf 7449960495) (lf 7449960495)) (lf 3211609))) (node (node (node (lf 4630814725) (lf 136347495456796) (lf 4630814725) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 95663954444328) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7852433477) (lf 1130517866685792292) (lf 7852433477) (lf 7852433477)) (node (lf 136905775440055) (lf 1098979475960266808) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 918828891447050372) (lf 963882476215304259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322663) (lf 7822230230848925761582) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 1108015258624950299) (lf 8389369885) (lf 8389369885)) (lf 8523849825)) (node (node (lf 12416360585) (lf 900818886352863248) (lf 12416360585) (lf 12416360585)) (node (lf 4228243487) (lf 9371864833728054919240) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 9076626823570268815372) (lf 7986864231) (lf 7986864231)) (lf 3326247)) (node (node (lf 57728185999397) (lf 963882476215304220) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249731208) (lf 1107970729612066824) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 909417) (lf 8707691946493453205524) (lf 909417) (lf 909417)) (lf 3309929))) (node (node (node (lf 1543626759) (lf 100066497314856) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579237) (lf 112156629106728) (lf 31339638579237) (lf 31339638579237)) (node (lf 7986667543) (lf 1130533259983028262) (lf 7986667543) (lf 7986667543)) (node (lf 8121147449) (lf 9003074058645175894072) (lf 8121147449) (lf 8121147449))) (node (node (lf 44531361898505) (lf 136350381572192) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639157) (lf 9371900848231422787630) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 6125057697579801018376) (lf 843877) (lf 843877)) (lf 3482023)) (node (node (lf 10551816850382935736334) (lf 1117002666804314128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 104466222612656) (lf 9298122895628379537484) (lf 104466222612656) (lf 104466222612656)) (node (lf 136904835915977) (lf 7231799294908138962958) (lf 136904835915977) (lf 136904835915977)) (lf 3424565)) (node (node (lf 8633859947400709554314) (lf 1135043453861691420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 698140415144149006) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16309182643) (lf 7674593222366639472676) (lf 16309182643) (lf 16309182643)) (lf 3162487))) (node (node (node (lf 22541129293829) (lf 1116987276527599660) (lf 22541129293829) (lf 22541129293829)) (node (lf 103916265447589) (lf 783720899605282860) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248285167688) (lf 882806692436803640) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 1121531563521933496)) (node (node (lf 46731190509587) (lf 116553869918224) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564861) (lf 9150485879449511854132) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (lf 3490065)) (node (node (lf 55528894308389) (lf 136347495694352) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 9372081013107238862932) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315497005) (lf 8781397854696597929998) (lf 7315497005) (lf 7315497005)) (lf 3506491)) (node (node (lf 103915728511141) (lf 98962489376798) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 1098963530759962638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028069) (lf 8707800041680603316260) (lf 139104933028069) (lf 139104933028069)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 10939072528) (lf 548869) (lf 548869)) (node (lf 103915460010125) (lf 1116992771199516702) (lf 103915460010125) (lf 103915460010125)) (node (lf 1958097) (lf 828747553519894548) (lf 1958097) (lf 1958097)) (node (lf 136905641074869) (lf 9003074047650059616292) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9740205152082650513412) (lf 1144008871808360492) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702322458773) (lf 810742497369554988) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 1130533261190987832) (lf 1007709) (lf 1007709)) (lf 1024123)) (node (node (lf 12147925139) (lf 139646432673808) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 9150503893848021368884) (lf 1564851) (lf 1564851)) (node (lf 1089999768121016482) (lf 9076861008551869251592) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3293461)) (node (node (lf 88255274414894044026257412) (lf 1144052852273938448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646727) (lf 9372062999808240975958) (lf 1646727) (lf 1646727)) (node (lf 139104127590605) (lf 1044931880103510030) (lf 139104127590605) (lf 139104127590605)) (lf 3195205))) (node (node (node (lf 729663413244969092) (lf 139646432993296) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11142328850567594819598) (lf 136347495694366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396644407632368042000) (lf 1062934734277804054) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 113039213253971786519593014) (lf 8707800042780114944038) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15944059559941) (lf 1135006073083625524) (lf 15944059559941) (lf 15944059559941)) (node (lf 93694038668630720082395158) (lf 9298113870836938735660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 1062977065811017832) (lf 2056395) (lf 2056395)) (lf 9335178535360133824700)) (node (node (lf 14429642887) (lf 954857684640038928) (lf 14429642887) (lf 14429642887)) (node (lf 8389107741) (lf 918834385984782390) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 8560036924712169029644) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 1035927981531652258) (lf 918833285130780700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028745) (lf 1130504670667014152) (lf 7047028745) (lf 7047028745)) (node (lf 17114718443) (lf 792723704303091732) (lf 17114718443) (lf 17114718443)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 95668450738206) (lf 10000375941) (lf 10000375941)) (node (lf 11879694508) (lf 1135006070465789992) (lf 11879694508) (lf 11879694508)) (node (lf 117112149942421) (lf 138000521805862) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310323383) (lf 1107999869354557520) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 17043571204107) (lf 963886874261880867) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076626847213796245654) (lf 9371756733043346669614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 5534653800828964536328) (lf 6510338135) (lf 6510338135)) (lf 8389599329)) (node (node (lf 253979) (lf 1135006070465789968) (lf 253979) (lf 253979)) (node (lf 2089151) (lf 1135017065582428232) (lf 2089151) (lf 2089151)) (node (lf 1908967) (lf 792714907807285262) (lf 1908967) (lf 1908967)) (lf 3375405)) (node (node (lf 1400875) (lf 116554675683356) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 828739301008433164) (lf 1663115) (lf 1663115)) (node (lf 893009) (lf 792724803948953622) (lf 893009) (lf 893009)) (lf 3285391))) (node (node (node (lf 1122439) (lf 6442999848) (lf 1122439) (lf 1122439)) (node (lf 64325255864341) (lf 1144030862041055272) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650839) (lf 107763951951940) (lf 16577650839) (lf 16577650839)) (node (lf 991349) (lf 9076870070726705397868) (lf 991349) (lf 991349))) (node (node (lf 1225023080250834952) (lf 139648916504672) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16711622839) (lf 1116988373153349678) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 8707601867903835865096) (lf 876647) (lf 876647)) (lf 3260681)) (node (node (lf 303139) (lf 112156629106704) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 9298276018015710412876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117020816129425608) (lf 9076473702282449567758) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424567)) (node (node (lf 59926403915789) (lf 136347495235614) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 96767426281486) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528305913909) (lf 1044931881579905060) (lf 66528305913909) (lf 66528305913909)) (lf 3309943)))) (node (node (node (node (lf 155659) (lf 98966985670672) (lf 155659) (lf 155659)) (node (lf 8707709976289488486564) (lf 112156629106718) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1958111) (lf 1130531059751780372) (lf 1958111) (lf 1958111)) (node (lf 9298276040563618513108) (lf 1044931881714122790) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13490004101) (lf 963865983540813870) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 819749696624312364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608356753915930) (lf 1062957274601717828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089211)) (node (node (lf 14295670933) (lf 136347495153680) (lf 14295670933) (lf 14295670933)) (node (lf 1466539) (lf 963869282746941492) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 6789068428839538032652) (lf 7047258181) (lf 7047258181)) (lf 3326231)) (node (node (lf 810742502000967812) (lf 139646432690204) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1892487) (lf 1144052852273938528) (lf 1892487) (lf 1892487)) (node (lf 1135037413930598604) (lf 8560117990604973473806) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 98966985670684) (lf 2483101701) (lf 2483101701)) (node (lf 105015240155303) (lf 1144050653250650142) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 747687708499165220) (lf 14430150867) (lf 14430150867)) (node (lf 140204444672243) (lf 8707908129171172032550) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 42334217805837) (lf 100066497658934) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957927) (lf 9371909854331165917228) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1130537662458789992) (lf 6510321749) (lf 6510321749)) (lf 1148555360443678942)) (node (node (lf 10134659209) (lf 1144008871808172048) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 1116992771199860790) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1062946278478807052) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 31338833174565) (lf 1116991671687872540) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638077641) (lf 1044920334828765192) (lf 15638077641) (lf 15638077641)) (node (lf 140203773452463) (lf 6789149498030877360148) (lf 140203773452463) (lf 140203773452463)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 117653515821086) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 918844280247222312) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 882796796832153638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968363702) (lf 8560172056890246201400) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9961376916589078724614) (lf 1144030862041055299) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339772813353) (lf 9298059828740921819182) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054815) (lf 9076428662987640897544) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 10478020865789331144716) (lf 100062001020944) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819308721) (lf 9372081006510169096264) (lf 12819308721) (lf 12819308721)) (node (lf 16040911015) (lf 8781316789903305113614) (lf 16040911015) (lf 16040911015)) (lf 3506477)) (node (node (lf 7181033515) (lf 117654187327516) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710733) (lf 1044920335097200652) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 936845489583292438) (lf 7986913395) (lf 7986913395)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 783720904101576748) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 1144031961552699432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120885333) (lf 138004279984232) (lf 8120885333) (lf 8120885333)) (lf 991337)) (node (node (lf 10134659219) (lf 1144050655733727352) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 9372062977818008420398) (lf 2039993) (lf 2039993)) (node (lf 942147) (lf 8707610875103090622472) (lf 942147) (lf 942147)) (lf 3162383)) (node (node (lf 1351843) (lf 1117009263874179088) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 9298122900026426048596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 8560027918612425900046) (lf 7449976939) (lf 7449976939)) (lf 3277113)) (node (node (lf 11068532865973856059404) (lf 1144008871808172062) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306960629957) (lf 1130511268139532302) (lf 130306960629957) (lf 130306960629957)) (node (lf 112434528969722038816768052) (lf 8707691955289546227748) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 116553870237712) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 116554675683358) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 1107970730417373204) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 7674674288259443916838) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9597722763) (lf 1116988376039227438) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 7822338316140471222316) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 1107993270875504708) (lf 2056413) (lf 2056413)) (lf 8389566573)) (node (node (lf 47830836371475) (lf 112155286634512) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 1135006070466150452) (lf 2056363) (lf 2056363)) (node (lf 7315693605) (lf 6789140486433576091660) (lf 7315693605) (lf 7315693605)) (lf 3473693)) (node (node (lf 8412526040113556504708) (lf 139646432772124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 698136016694919176) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298226494919463764140) (lf 8560226076996030562318) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 117653516083228) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 94564442800168) (lf 131403519221903) (lf 131403519221903)) (node (lf 1089988771796639890) (lf 1130504672546062372) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672215) (lf 1044936280431722552) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 112711552835717) (lf 1144014371850010678) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669463) (lf 9298276000423524368428) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 1130534364192292972) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 12416376969) (lf 1116988373152940048) (lf 12416376969) (lf 12416376969)) (node (lf 4228309039) (lf 9372062982216054931510) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 8707691942095406694412) (lf 7449944167) (lf 7449944167)) (lf 3227943)) (node (node (lf 57728185999399) (lf 1135017065582231580) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 1071941932593037320) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976937) (lf 936845489449074708) (lf 7449976937) (lf 7449976937)) (lf 3342691))) (node (node (node (lf 1006706695) (lf 139646432993310) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 1135017065582231592) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 1044926383417786406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147509) (lf 8707908139066776682552) (lf 8121147509) (lf 8121147509))) (node (node (lf 95667109314694) (lf 1135024762163740739) (lf 95667109314694) (lf 95667109314694)) (node (lf 11511308765289750364200) (lf 954858784957300782) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2089183) (lf 8559928836122088685576) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 85837127663780156267462668) (lf 954873077803057168) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548473) (lf 9371900864724097204300) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 6124994650483552600078) (lf 1908841) (lf 1908841)) (lf 3506479)) (node (node (lf 15772000427) (lf 136347495694364) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1107970729880502284) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 792724804888477732) (lf 16443662515) (lf 16443662515)) (lf 3277173))) (node (node (node (lf 22541129293831) (lf 954857689941966892) (lf 22541129293831) (lf 22541129293831)) (node (lf 99517816152213) (lf 1135043453861691432) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967253) (lf 138004682637422) (lf 8120967253) (lf 8120967253)) (lf 136905775554745)) (node (node (lf 7748434236364146507923) (lf 2013495312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 9297978767246163886132) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 1071953477465128968) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 1351717) (lf 1117010363385823248) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1144030862041153620) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941613) (lf 7674593210272011567118) (lf 1941613) (lf 1941613)) (lf 3391803)) (node (node (lf 130304007577771) (lf 819754091852234782) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 1130531059349127182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905641320629) (lf 8560172045895129923620) (lf 136905641320629) (lf 136905641320629)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 6442999824) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 117654187327518) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223433) (lf 828747553654112278) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 9002839861568947552294) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1155085) (lf 1144009971319988270) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 9298077842039919706156) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 1130533262801600592) (lf 1826971) (lf 1826971)) (lf 1139548161054703836)) (node (node (lf 10256777044238822162438) (lf 139646432772112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 9372080995515052818484) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 8781388846397831544844) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 88859811084653856798556166) (lf 1144008871808172060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 747682759421771784) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 9076861011850404134926) (lf 8523735143) (lf 8523735143)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 138546787147804) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 1116988373152940072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704818709) (lf 1044925283906158628) (lf 5704818709) (lf 5704818709)) (node (lf 136905775308983) (lf 1107986675215024184) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 112161729912970) (lf 112161125564492) (lf 112161729912970) (lf 112161729912970)) (node (lf 135801968320663) (lf 7896017207143898185774) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 1108015261108060268) (lf 14832804045) (lf 14832804045)) (lf 1040505)) (node (node (lf 1515657) (lf 918833285130780688) (lf 1515657) (lf 1515657)) (node (lf 8523341871) (lf 9150539933640156676168) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 9076861010750892507148) (lf 7449927719) (lf 7449927719)) (lf 3375401)) (node (node (lf 57727112224777) (lf 112156629106716) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181279307) (lf 698139315498287116) (lf 7181279307) (lf 7181279307)) (node (lf 7449944145) (lf 8781478922788425629716) (lf 7449944145) (lf 7449944145)) (lf 3342697))) (node (node (node (lf 2617368583) (lf 109962102112296) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579221) (lf 1117004865827602472) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650899) (lf 1130534359494672422) (lf 16577650899) (lf 16577650899)) (node (lf 8121147497) (lf 9076861034940148318264) (lf 8121147497) (lf 8121147497))) (node (node (lf 44531361882121) (lf 138546787385379) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639157) (lf 963865984212058158) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 792723703497785352) (lf 876645) (lf 876645)) (lf 3514795)) (node (node (lf 10551960982613777399830) (lf 1135017065582231568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 9371909871923351961676) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 7674521152677973508110) (lf 136904835899593) (lf 136904835899593)) (lf 3473717)) (node (node (lf 1417261) (lf 1144050653250650140) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 1130485979371716622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224480056519836713138) (lf 8560036937906308562980) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3211639))) (node (node (node (lf 40134926016521) (lf 1116987273641484332) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716973625493) (lf 9371729710346070769708) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549304248956272712) (lf 1130517868027969592) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 136905708437688)) (node (node (lf 29139004465157) (lf 117653515763728) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548467) (lf 9298059832039456702516) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 8781478916191355863048) (lf 1892515) (lf 1892515)) (lf 3522833)) (node (node (lf 55528894341157) (lf 138546787385360) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276696404100) (lf 1117010363385905238) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 110016824868412175078228012) (lf 9076545759876487626766) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3522875)) (node (node (lf 97318390243469) (lf 1116991671687872542) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 698140415546802196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028053) (lf 8781587017975575740452) (lf 139104933028053) (lf 139104933028053)) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 4496621584) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 109957605818398) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712271) (lf 882790749048438804) (lf 1712271) (lf 1712271)) (node (lf 139104664461525) (lf 9076861023945032040484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9740205152083120300038) (lf 810743601377476654) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 6936804533563976614036) (lf 9150395803058917769260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778315) (lf 1130517868833275972) (lf 778315) (lf 778315)) (lf 1040507)) (node (node (lf 14295408787) (lf 109955994861584) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 954862083492184116) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 792711609138135052) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 99517413499013) (lf 117653515780124) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052487) (lf 9372081014206750490710) (lf 14430052487) (lf 14430052487)) (node (lf 139104127590573) (lf 1071953477867782158) (lf 139104127590573) (lf 139104127590573)) (lf 3260741))) (node (node (node (lf 1089541) (lf 10939072540) (lf 1089541) (lf 1089541)) (node (lf 97318524510375) (lf 138546787385374) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 1130533258909286422) (lf 14027432137) (lf 14027432137)) (node (lf 113039213253971786519461942) (lf 8781587019075087368230) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 24740957921293) (lf 1144013272338382900) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855654) (lf 9371900847131911159852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 1130533264412213352) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 14429905047) (lf 963864884028997648) (lf 14429905047) (lf 14429905047)) (node (lf 1548469) (lf 954863183003811894) (lf 1548469) (lf 1548469)) (node (lf 15906676933) (lf 828759097855115276) (lf 15906676933) (lf 15906676933)) (lf 3178789)) (node (node (lf 1035923583015338118) (lf 954862082686615580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399365) (lf 882790748243132424) (lf 14027399365) (lf 14027399365)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 98966985670686) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 900819985864507432) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 828753594659684379) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 1071984266475061352) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 17043571204103) (lf 963886874261880899) (lf 17043571204103) (lf 17043571204103)) (node (lf 9076653869361651826838) (lf 819750796135940142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620447) (lf 6124949611188743929864) (lf 8523620447) (lf 8523620447)) (lf 1024097)) (node (node (lf 1269907) (lf 1144013269854748688) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1144024264971386952) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 6789068429939049660430) (lf 15638257831) (lf 15638257831)) (lf 3391789)) (node (node (lf 3154485291) (lf 1117009263874179100) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 828747552983023628) (lf 1679437) (lf 1679437)) (node (lf 860241) (lf 7674593214670058078230) (lf 860241) (lf 860241)) (lf 3342703))) (node (node (node (lf 10134610055) (lf 136350381572136) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 117654187327528) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 114361021718608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 9076897092324469669996) (lf 8121131113) (lf 8121131113))) (node (node (lf 1204243) (lf 139646433230915) (lf 1204243) (lf 1204243)) (node (lf 1515701) (lf 1135002771931267118) (lf 1515701) (lf 1515701)) (node (lf 942183) (lf 792724803009429512) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 319523) (lf 1117004865827602448) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 9372062994310682837068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 6125057700878335901710) (lf 136355080093896) (lf 136355080093896)) (lf 3473719)) (node (node (lf 11068316684945203691532) (lf 963864884028997662) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323589) (lf 138000521609230) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329300565) (lf 1062946280089419812) (lf 68727329300565) (lf 68727329300565)) (lf 3342711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 1117004865827602462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1826959) (lf 1062934734143586324) (lf 1826959) (lf 1826959)) (node (lf 9298276040563618513076) (lf 1062946280223637542) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 109960357789828) (lf 95663954444323) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 900814489917128748) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (lf 2056435)) (node (node (lf 954862087049461892) (lf 138546786844688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 9298122882434240004148) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 6789077436038792790028) (lf 7047258149) (lf 7047258149)) (lf 3375389)) (node (node (lf 1026919682631049378) (lf 109955994943516) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200129670) (lf 9372081032898448162936) (lf 126458200129670) (lf 126458200129670)) (node (lf 1135037413930598572) (lf 9002839848374808018958) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 100066497314844) (lf 4630585349) (lf 4630585349)) (node (lf 97318524477583) (lf 1144052852273938462) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 96768030367780) (lf 16309199059) (lf 16309199059)) (node (lf 136905775538391) (lf 9076861025044543668262) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 80999653353768227677749252) (lf 1116992774085738550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 1116987273641721900) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389402717) (lf 1108013062084804712) (lf 8389402717) (lf 8389402717)) (lf 1148555360443678910)) (node (node (lf 12416376981) (lf 819750793317302288) (lf 12416376981) (lf 12416376981)) (node (lf 16980091061) (lf 1135007169977778230) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 7231952416195958210572) (lf 15369543845) (lf 15369543845)) (lf 3326245)) (node (node (lf 22542605918217) (lf 1144013269854748700) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 1130531058946473992) (lf 14027399305) (lf 14027399305)) (node (lf 16040911023) (lf 7674593213570546450452) (lf 16040911023) (lf 16040911023)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 117653516083230) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 954873077803057192) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 1130511269750145062) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 8707746009480191049784) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9961448974183116652550) (lf 117658683703382) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524279136309) (lf 9371846805035894243374) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523603999) (lf 6051171642093026263048) (lf 8523603999) (lf 8523603999)) (lf 3219847)) (node (node (lf 10478164980977407000588) (lf 1116992771199516688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564857) (lf 954875277631717452) (lf 1564857) (lf 1564857)) (node (lf 2023655) (lf 9002677718788222386190) (lf 2023655) (lf 2023655)) (lf 3359023)) (node (node (lf 90068884478223274941366282) (lf 1117010363385823260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162629) (lf 1062934733606715404) (lf 59928820162629) (lf 59928820162629)) (node (lf 111830139851395719213236274) (lf 1107982275423682582) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3539313))) (node (node (node (lf 1237127) (lf 810742501865848876) (lf 1237127) (lf 1237127)) (node (lf 93091568025196665124454420) (lf 136347495694376) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510272585) (lf 129754184507500) (lf 6510272585) (lf 6510272585)) (lf 991289)) (node (node (lf 12013707411) (lf 1144050653250650179) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 9372080992216517935150) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 828759097586679816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303)) (node (node (lf 1368227) (lf 1135023662652096528) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 9371909876321398472788) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 792724803412082702) (lf 16040960235) (lf 16040960235)) (lf 3309881)) (node (node (lf 11068532865973856010252) (lf 95663954444318) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 121509793800333) (lf 936833944174329870) (lf 121509793800333) (lf 121509793800333)) (node (lf 112434676557187076642734132) (lf 8781478931584518651940) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 117653516083216) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 1117009263874179102) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223437) (lf 738675561106538518) (lf 6510223437) (lf 6510223437)) (node (lf 9298276040562678857908) (lf 8560118003799113007142) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11476770955) (lf 1135002774548742190) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796951) (lf 7896125292435443646508) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810587) (lf 1044949473161969744) (lf 1810587) (lf 1810587)) (lf 114852565098911132447113276)) (node (node (lf 30238650327047) (lf 6442778640) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056347) (lf 1144013269855109172) (lf 2056347) (lf 2056347)) (node (lf 7852564549) (lf 7674584201973245181964) (lf 7852564549) (lf 7852564549)) (lf 3490077)) (node (node (lf 1368103) (lf 963864884028997660) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 698139315229851656) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413527748780) (lf 8781587005880947834894) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539285))) (node (node (node (lf 2483200005) (lf 10939531292) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 1144008871808172072) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 882795697320525860) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 1062950678941237304) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 94567463469188) (lf 918844286085726280) (lf 94567463469188) (lf 94567463469188)) (node (lf 100617327796375) (lf 9372062976718496792620) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 1099008061853302892) (lf 6241820701) (lf 6241820701)) (lf 8523849849)) (node (node (lf 1220745) (lf 1135002771930857488) (lf 1220745) (lf 1220745)) (node (lf 4228309023) (lf 9372080996614564446262) (lf 4228309023) (lf 4228309023)) (node (lf 7986815079) (lf 8781478918390379118604) (lf 7986815079) (lf 7986815079)) (lf 3260711)) (node (node (lf 57727112241161) (lf 1144024264971190300) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1130534357481406472) (lf 128106595131529) (lf 128106595131529)) (node (lf 909421) (lf 7674674278363839266836) (lf 909421) (lf 909421)) (lf 3178857))) (node (node (node (lf 1543577607) (lf 94568939094056) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1144024264971190312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 1130531060959739942) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393785) (lf 8781695115361749106744) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9346855575561) (lf 1144031961552699427) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405189058262908968) (lf 9150539919346505515054) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 794717) (lf 6789068426640514777096) (lf 794717) (lf 794717)) (lf 3326211)) (node (node (lf 34636696838159) (lf 963880277192015888) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 963882476886474828) (lf 1548465) (lf 1548465)) (node (lf 8121032745) (lf 792716007318929422) (lf 8121032745) (lf 8121032745)) (lf 3375413)) (node (node (lf 11745452171) (lf 138546787385372) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 698139315632504846) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 6789149506826970382372) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 40133315338247) (lf 963864884028997667) (lf 40133315338247) (lf 40133315338247)) (node (lf 134702322573477) (lf 1144050653250650152) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120967241) (lf 134152231018612) (lf 8120967241) (lf 8120967241)) (lf 136905775456441)) (node (node (lf 1220629) (lf 98959536390160) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 7822320306140008218676) (lf 417835) (lf 417835)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131)) (lf 3440913)) (node (node (lf 29140078370853) (lf 1135024762163740688) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 9298276022413756923988) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792478797) (lf 8560036925811680657422) (lf 68726792478797) (lf 68726792478797)) (lf 3440955)) (node (node (lf 95119232770189) (lf 954862082686615582) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1062934733740933134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664576213) (lf 8707745998485074772004) (lf 139104664576213) (lf 139104664576213)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 136350381572112) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852390) (lf 1117010363385823262) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750363153) (lf 882790749182656534) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975162455) (lf 7674728331454972461094) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15944059559947) (lf 819754099167117364) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239992635415) (lf 9371864818334892130348) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728715) (lf 1130534362313244752) (lf 1728715) (lf 1728715)) (lf 1139548161054703804)) (node (node (lf 12282159251) (lf 810742494416699408) (lf 12282159251) (lf 12282159251)) (node (lf 8389107765) (lf 900819987475267638) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 9076536751577721241612) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 88859811120682653817520134) (lf 95663954444316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 1130494775062216712) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 9076870019049658892302) (lf 7449927727) (lf 7449927727)) (lf 3293529))) (node (node (node (lf 10000343173) (lf 139646432993308) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 1144009971319816232) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7852433429) (lf 1062939682415673380) (lf 7852433429) (lf 7852433429)) (node (lf 140204310421719) (lf 936856486444400708) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 918828891447050372) (lf 1117004865827602499) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010591510958326464662) (lf 810743596881182766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 1108015258960576620) (lf 16980353237) (lf 16980353237)) (lf 8523817057)) (node (node (lf 101165137297544) (lf 954862082686615568) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523341855) (lf 9371900862525073948744) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 5534689832924518449166) (lf 7986798631) (lf 7986798631)) (lf 3424553)) (node (node (lf 57728185999369) (lf 1117004865827602460) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679563) (lf 738675560435449868) (lf 1679563) (lf 1679563)) (node (lf 909393) (lf 9076626827968315326484) (lf 909393) (lf 909393)) (lf 3195245))) (node (node (node (lf 2617434119) (lf 112161125400616) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 1135019264605519912) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 1098969578946330662) (lf 14430134423) (lf 14430134423)) (node (lf 66528440295481) (lf 9076861041537218084932) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224988445433233416) (lf 138549404860512) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136901614297269) (lf 9150548926545760272430) (lf 136901614297269) (lf 136901614297269)) (node (lf 942181) (lf 6789140484234552836104) (lf 942181) (lf 942181)) (lf 3178761)) (node (node (lf 10551960982613777399822) (lf 1144024264971190288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 1117004865827766348) (lf 614467) (lf 614467)) (node (lf 1117020816129425608) (lf 8559964868217642598414) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506485)) (node (node (lf 24741897609229) (lf 1144052852273938460) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 738675560569667598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 8707610890496253411364) (lf 2007157) (lf 2007157)) (lf 3228023))) (node (node (node (lf 9740061023700435124228) (lf 1135001675037114412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549304248956256328) (lf 1044936279022436408) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 1121531563521933496)) (node (node (lf 46732801187861) (lf 6442680336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 9371846808334429126708) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 9002839845076273135624) (lf 1990891) (lf 1990891)) (lf 3178773)) (node (node (lf 88253503491431971867082756) (lf 139646433230864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276964839556) (lf 1135024762163822678) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 139104127639757) (lf 828759097989333006) (lf 139104127639757) (lf 139104127639757)) (lf 3350935)) (node (node (lf 130304007577765) (lf 1135006070465789982) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 738675560972320788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028021) (lf 9002947946860493013028) (lf 139104933028021) (lf 139104933028021)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p26369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae11781a688073a443b54239825600246a442378d36154c06e80551b0608dc71f8ec700a6049c1c784110752390c2dd8e40846f154c0b78053034e037402a869b1b06319c634855302de0fb403a807700e608dc11c876d05620af415b8e331c8a0c641b180530256049c6da838f087a19841dd8a9d1bc6148c00382590652063a003c0070002100c16a476d8d360374757469b8aa605bc02981a70d361db402a80531d8e0adc2038553024e0e3c1d38bed17d62f6234dc55302de014c34d81a6953b146c0058001087a09841b58ea105a928de73589bf0156266a34dc55300a62a741c783ad084e10143b684071d8e0adc15e82b100ea01dc02a800b000204ac6a28a3717ea143434d85370ab235343dc843d0d9e1e141b54bf597e62fd45ecc3571d711a6e29d800b00021434742872f0ab20f5c3dc86cf0f0a0dac21e843b17b22f5c6a08d4b1a9e3ae40ff85290d36165a6a2cd9b1b22367c75e8d50953b0e040938ec4946f198432e8d8c8d6b1a3435a476d8aa60154029840717ce2f943b68ecf1b011db602a807700ea154c029876d071e04ac0998d868edb0e0409581331a891c063e2876c87db03741f6829300ae016402a80530e0237346e38d5d1d451c06149805700b201547638d5488bf05b40278024888f0dfc213837c80130984004440382061c043b540098012000429a86710a1e3b421f6ca9d0526037403a807700b2015402983ed1d46100c70f8c511aea314c06a840b081e04ac0998013003e36bc70a812908b2119422f83811c5612a4330844706fa14ac290867f14a5100e1498ea3080e35cc2018401074e04cc6b883e5071e153c2a28d7d0cc23b521f6ced3153a0a4c06e805900aa014c76b8e0b18a235d4629823304520fb409480f106ae0c621f6c05901ba01547698a9d1dae35d403b80751c3e04ac6d781331c2a382c11a8e27081e102c6298c5108b2119422f83811c5612a4330844707da38942da8e230a420df40278ddb03ca28da1f6c52707da0de2745c52707da0dfa223c437088e3a2c1328e289daf016402a8053080e35cc1d38401080a100c6bd83e5071e15146bb85b51af20f9c21443e5874e2f845f183e49dab1a045294ed385263b1a745c00700023a2a380c7ed0e011f5e36a87d69da315640c18e910f713b3e1d3838f0802100c1f2c45f09520f942144ecd8a5e013c1bd4d898f561e2254eca9d0526037402b805900a636247668ea31b8d3b36095813301ba01dc02c805500a63a8c6ba8daf1c2a035400f812908b2119408086611c5536261498a9d1b12015c02c805500a63a8c6aac4071aa9362609581331b11040621e800700020402745c1031d1611ea748c7ed0e51362603a807700b201540298ea3080e10146a18d711af610f46c48d77075a3a42765c45908f53b262e8864e9d3b03bc18c472f8a6a143400480011d3a156405587bd03021b6636c872e9d8f014c75d4ec5826604ac03a807700b201540298407080a3aec6b88d431af610f46c48d771d2315141c7845908ca3a446be4ec1804a3afe0a4809a9d7b10f46c44eb9845a089c18c4eaf80b2014c75e4d898016000428685350ce23aba6a2c07700b2015402984071ade35fc6a28553087a0e3c22c84651b123a463308e91078e10a26c3c00b0002101c20283ad1afe35146c28d870ce210f428685351d5d3ace2868eaf8ab2174c1b5410188f63a443cd87ed01521c04080479d8f8a1e72584c265161135766ae822f1b8d2a7606e807500ee02747598eaf01520d0c149805700b2014c51b8ebf1d8a3ae47608a9d15313b161a18ec7077e0d8c7628dcd07ee04ac26084bd1b6a10f455186bb15493b1621386c1151d2a7635d835b06562a7275fc057146e0d0c149805900a63b147648eb983a20ca4105816d1d7e3ae2764cea5153d3b161a18ec51d8f0ca40e8820b02da3b1c74a8e0a9d8f0744756c4071d593b161df834306c63b142138dcd07ee04ac25e8db5087a3a945534ec59d4a2a4a75fc1331d7d3b0e00f81289d8304cc42b8ebf9d2a371251bc343048628d43608ea5146d3abe03a8eae9d7b382c75dc16f1d293ae61a18e9e9d6f05bc0d44eb58a8e06a2759c075014e3aba6abc4071aad3ac634686b29d5f3abc36089909d5f0d0c75289949d5b101411f4e858cba14dc7424eab8bb21412083c10702160092754c40718cd3a9e25e844e9d4b1a3426a85b10d653a8e0b7855303553a863c287ed0ed53a7e194835a9d3b14d47424e9b8f0e1c0e3e287029d173a2c3804e998d161a8a74bc7ed0f093a562a981a88e8f1fcc3a34e938f121eac3964e91801600041b38e8f88f63a363c28e8b8fda1e6a744c75b0fd21c4a3d7c4ef0f5e1e0a743c68d0d5d3a1600580010a1a0da42ac85d38f0a1fb43dc44358ba610d2741c56f0b1d15a60e8823c8acf159c27885688f97152432646db8db61f2a164c2c9061a0902740c17102e60c6273fc68b0662162c35247118db61be407046fb8fe61c4236ec6dd0df51d663f987589cfb15e40f64e7b828612ec0a84e798a560df2393c7271cef1fac39847538f9a1d4a3a7c7f90e9d39d621684508fe31fcc3f8471b8ff21c6a391c7ad0e451fde3fc87f68f5f1fac3d74e738dba1c5a738c143014e054c737c0e11cdb1c443f986f49cd739ac54d80a9125539ae05380ad12cd39a62b983130951) (q (ReplayFast.packedGroup 6 0x59c2a282930c56067c16a8dc309d214fc12c8e011de20da47748ee69e030a4c14c8ef51dff11946e140ed8a8a05bc0768de907ca370c0d4805705260acc0438e010dbe116c3f58709023a03a409c8da881db03b46fd4efd8f4211ea77dc43b087e37cc6a48da89df31bec38e40ed82de03b46e64ef783b20c6277ac545071e193c1d485d11be63bb46ff4ef3878615ca076c545052619bc3158dc301da37cc1d4836881db00bc07680891aa335443c24369824e0e3a076c35d005e0dac1b4843d011210dc1eb8da90dce345c07687ab008a1dbc16a8259021d18ae1498057010e1b9c3d5876f05ad189e31584e70c4d3bc62a2863d1ddf19cc1c78dff075237cc776c02f1da93bae02b8eeb1be60d74017836b06d23ba421b843d07ae38046d48d1708b6011408e80e7021d3bae1d4895a9dd300bc1b58ed5086e37fc28f8d729dcf0ea46f94ee58a8e0f926aacd55010d29a61728a689dc708c411b4ee18cda156276fc5c11bf53b7609c8de8840308040f983189db713fc2d940bb840602ec1e383f11be600bc1b44ed9802200642848dfb0a1a080c6f983f101753b5e28485589da300ac7684ed586ba145c769c43b06d53b460958da89a9b0eac6a64ecf80e20eac7624ec7885a119a762c043011d3af62e8852b0a093aee09b8da89d6710f41b54eaf80ae047400180849d4b0a8c39a4ea1805a00a468b4e958f760214742c7ab0dcd0b1e2a78065071d0b161628305058d391621684529c87147c33c85649c57016c049800e806f059401b473582ce387a377c7350fc21bba713c16703660674712cd530109387e29c805f033d1cde2e886750c9d1c2e0b380e90532067c08e873705231f14385428d85220bf41464dcd80e23a526e3c34b1d4936d61d986178a42157a004c637001118460b680470319165e30b84f50c21164e2cb84f30b251d2e3e6874a9b5f071c1114d9f8a5e06526cdc445095136662b785b2812b025405b4d97868e0afa6cac5030049364e2788d9189e616ca6c3c0ab137936063bf87bc8303059401981e5030135f604a80d49af7025405d4d759d020c642ec82569ae717443094d658aa206aa1f0c34307c11df617c87810ef91d963f487649ac7025405c4d61829202e26afc7ed0fa535760b881d30049356e14d819e8fab1f143ea4d59849a0c626abc16f0a9a14126aac19f1aa739dc36f472981061ca46a8c7ed0dc1353e73b87b68f2b1fa43ca4d4d80860df26a5c5050d1e175c2544d49809a0df26a2c5410ac135061ae83689a7f125c25383f698a305940c04bf586ba14341ca836897e307d418c403784c2143c01b818297df14341cc855897db0b5439887eb0ed102660e8809901a9030630586a0817b02f400980c097bb10640704bdb897a0dbc1fb4a9d8d1a134c32386b08edb0d14346862d0d61181e30385f70a09120e2b7869a87c30744121823e87bb0f7424183e08d671a341a286b28e5f1ae43618b8a8e0b1ae451446d58d862752351c4c10d451b3e1e1869109aa169435983070ae51a6e34586a10d46174429285048cff05b4020852d04fe064a32cc00f0d9e1b3221ac68d0c5a1ac424c85dc881f14841bc440b8a46158a200c79d0dc90fb6287818087cb05bc15881a880130d247434007800e037402b805900aa014c0048dcd1b8e3574085c16f0aa6069a04dc6d50e090026003805700b201546aa8009000e015c02a8407080a3582004c55302de014c0d383e5000e015c02a8053045e00243298ebb00ee357c3388d59056619646b24077875a159a004c3e5045e001c03a807700ae0154763809b056604e41728d651a7e294c29d83ad074e357c6ad843d0011026e1f2822f1d8e001c02a805717b62f74113855302de01d403b809d00e6014c200809b027e102c1f680251abe013408583ad1ab6293c2b1843b0a3e358a1f6c00700aa015c1178bdb013a089c04d8bdd02de01d403b805308160094026804b07da356a205c25317b10fb63978d5287cb001c02b80551aad08de0b78547034d08ce31484df0ab1002e28f85608013002c0008eb2800f08dc1f680dd00ea01dc02c805502661a6c1f28d751c2a19bc0998e15025636bc6298c5100a619fc20584110012388c2a2838f0752387c54e843d1bb6001c0b6852304b2064c0c78013002a07c40fd81ff01aa04a42b982330a0a08a612a8318801310447138c5318a2014c0048ebd1bb6387c0b6804f0a5e103c06a845f046608a40788bed0631103e2088e271d7a387c0048ddb081e102c00f876d0a5e013c0b68c5318a207fc0ca8259000e10dc21f8e8b1c5210d4254476d9c4e16d4712467f824e0e0452343e5826608dc02c805500a6101c6b883e50cc219c46be8d7708ca1db21f2c23700aa016420381331ae204ac6a1807500ee014c1f284051af61db46bb80091d7a359c6b9816d074e013c297838f14a6111c0c9854f0c0a19fa3b6c3ad08c715141c743e5846e015402c84070256350c03b845908c604046b9840107c91a6e11b80dd00b201546b78239880e382a11bcec7046e1a6c2a9816f07da037403a807700a61db40d38055057a36641588d8b0cc204ac6a48bf117de154c0298127071e0adc0b782311d72365c11c83a91b262a7421e8d6b000e148c0fd8259031d08e602a80731b2a0eec11c8d6b0a5e013c5f6c1fb03211db62a9816f00a6) (ReplayFast.packedGroup 6 0x8dc0d4856b0c4f0adc5ec45a3877e104a2b5cef11bd2378c0d98ddb1dc637f4005807b1de6380429d854702de06a411b822d0526084c3298dc30586116c12a8ed31bfe147c28286a90ad6189c3f187c50f86168a769c5cd0c521f743ed87ed0fd61e143cc8ed29de3002c3298de31de23c246f486791bfe0fbc04286e10dd21fb43bf87850f423b4a778c05900aa3bc46ed4f0987de002c04286e70f561ce47848e011dde3c546ed4eef82ce3bba78ac00b07de0214788c6e70f561dbc2a2865302de06a414982d69e171aa43134f098dd21dfc3d086e10fda1e141f786530ce637fc769ced31daa3c221f7c3ef1d413bfe14d82991dfe3802780c1331b851ebe3c2843d0fda1e6c23f456d86b2378a15cc56d0f5d002e00582b91bb6378c0d98f009e0f03a408e42b98572378a779c54702de069c11381a9187630e4712c35705750ae67718dfd0a8e0da42db8dfa8017002c02c80551de6376a005c2b91c02002c6ed8f071d423892783c00b1bb60ae470083ef1c4b378c712853f02ce067c14d8f0186b237a2005cefb1a2e002c1f7c545187630e4013802f005637cc6d4852107520dec1be83ef07c60e3c22284ea9df7035c779cde31de33ba46b5400b810a3c5c6f985450dc21fb43c28ed5001637fa774c22f046d3b9e27e80249aab1aa42d146af8a3a01241d4846187e20dea15cc2b91bb61abc2a18c3b1872009c0178ea11be614841d4838f06f6117423083ef07c612a2357c0591aaa1abc6f44d5580b2021437086e70fda1eac3c287390ede19bc7808d4980b2059c2a1819f05aa13a412c8ee911633c546f946af91620212315c139010a00ac6d444eb89a212a215cc543187630e40b781a703523c5c15c82bd1be6370c1ae802f00ae021437087ed0f0a3ba476a836b1bfe10dc6f1851f0ba218341978eb881db011405c40879bf203b428380870c4618ac6fd84eb1bd219e46ff85171de118ae31180870a2237fc33c8f071bd1188e2838f0a810f138c26f84db0c56194c6a48dfb1dce38043578ddb00b235546f486791bfe151404385170dd21b9c6f9877f0f560ea43f38739071e067422c82130c461a9c3548d991bf9355602c829b1aa91abe7738de3046e08b43574eeb8d82188a773c62b0ca6141c2a186731bfe145c0008df30dd21dfc3d083a91df5356e31685049a9318ac32984e309be136c28885131bfe37cc33986791c0237a400086e90dce1dfc3d587e70e720ea46a48ddb00b2356a6a4c16f0a8e0e3c22c8eeb0c5118ae773862a85770ae415d83188c57141c6fd85131be615146a440ed9bf203b4779851d1e4213ac6f486791bfe18ac6ed80591e223bc66f985450f8f0ea42b144eb9de23804329851d0366376c6f1816f0a8e06a40d38ee30526084c1178dfd0ac635ac29d8055075237cc01780810dd21dfc3e387e70d52189427585a29de314742a186771bd206cc6ed816f03520af47788dc30ac61e1402b83a90fda37cc370802f01013c867738ef29e1f1dfc3f34f058a861582779cdfb0a8a3c3c3298ef31c023c146ed81b31bd219e46ff85cd0d2a1f5c6f98f1f87523c7629085628faf00bc21d8ed50bd61e263eb87889e0b3c146fd4f1b87523c662908f138a8a158a779c545187619dc6f481b31bb6378c0b781a9034e3b8c31e8631044e0e3c2ae8ef30a093c3e2a28f171be600bc7898ddb00b2158428f8f0f1bfd3c4e2a28f129e2f151478ac3a90c2d3c4e0b781a71bc608bc6b580550ac2148428f8df31bfe3c460178f0f9daa3c366a880809e1715142b0428188960a043094f098a4237ca04bc045012e07cc05b4f078366376c782cde31dc616dc6fe40ed9bf203b428e8ee70ca63c146f486791bfe18ac6ed8059010e1b8437487ed0efe1e143d08ed28c5715140b7862a9e0b3b9c329851d00021b8437486e70fda1dfc3d587850f421ce47828ddb02ce01647698dff0ce63bbc7004ed38a8a3bec1d48df306ba00bc7694efb871e3bec7654f058a8a05bc78281a89df710dc77d4f059dce3c140b78545034e0d1c357ce011876378c7718dfd0d5e1aa448e4f0582de000437087ed0f0a3c0e2a28ef103513bd60b380591ddf14fc6ad4eeb852606a2044c56f0b210006043800101113b9e2a283689a930ea42af4b21856606a2315c2e503510da628e856081db37e46fd80ed1bb601641b48de9010e1b843f687d31a9222c433b86791c0237fc2e686950bd610dc21d843f1be618ac6d448b19a921b843f68785164222c45294d498dc21fb43c2865316423524458c3a91be60d74017836b087a22c46d48e01054604be0978dc29a9315146a48e010caa390c6ff4d498ca622c430b8df291630d744584b2180b2059c37086e70fda1eac3c28739033e13a429f8e010ace0ea46f988b1805e0dac76a843d1dd237fc1408da886d301642a280870dc21b9c3f687ab0f0a1f4c39c876f0cde0da445882990536370c70084651ddd22c60b3819f05aa139c29f8e010ce637fc34a82650bd636a421b843b1be618ae1d485211a910da61b48059010e1b843f687850dce1eac39c866f0ede18ac6e188b1053638042328ef4916301640b3819f11620b54590853f04b20ea47008ee91be518ae02c80870dc21fb43c286e70f5619bc36f87eb0e121dbc14c82d504b23baa1b4c059010e1b843f687850dce1eac39c866f0ede))) (q (ReplayFast.packedGroup 6 0xe940b78dcd05620a4c2b28dc30bd71dfc374870d1d5d15de336800a8acb1f9c3de800b05260acc70085370cba08ca158c16f0561157e005816f1b9a0acc700865d08b629a2295c02b0109139e068802489bb3b44042445d80b211740b78dda88bb016402b8ddb1b860ac61588dcc850317442958280888b154459043ef9b021ba2116cd510109002e005822d1b861f1c09a8ce0845b002c6fc84e70cf237fc33b8e010b9a08b429f865300be116c15186290fce1dfc3868f071b521f1c09d8ce086db01bc232838e845b376c0058df90a8a01c40b781a905ca139a005cdf90a8a002c1c88de9045a376c0b383ef00ca0e3c22c8eff088a194c2b285070a42147c28e8df31bfe37ec1ae843b08ba38042e684dd0a7e18a43ee87ed0f621e143e984ef06da15dc2f544dd804e023a22ec22d1bb637a46fc85650a3e37fc2908df30876111400583910a8a0fbc032838f1dfe18f409b845c895312f4228445d9bfe37a46d4828d08a6099457844459bd213746ff866b1bf20fbc222855e801b003406744458a421e7a1f7c45d002237e4670800b07de0e6c6f9852107220df41bd84bd1bd201bc6e1822d1bb60a643298c3b18720efc32b840d0952111409f4657836601640b38dfd0a7a1dba22ecce1045a376c6f48df90a8a002c1c88c3b18720e3c22c8eff09a21c1c6ff86571c02119422e839b1be6148409f804d06fa0dec224870a8e0f37a41168ddb1bf215140058391071e3bfc67083ef0ca606cc02c86731c021da4777455f9bf2151400583910abd195e0d980590a7e195c3e144dd80160e446fc854509b908b66f48df90a8a002c1c8816f00e20e3c11686530fbe06a431e8e010fca37fc2e681371b5209947678da91bfe37cc37687d9024e1dfc6e187070c451f966fc854500160e4428f85628fbf33843e3cdf900160e6c6f985210ac91efe14987da8acb37e42a2800b0722158a116c00b072237e42a28de907de08b42b2851f1bfe19ac3cfc1370f3d0fbe6fc800b19c20e6c1f747739d8a37ca385c3bf09511bb628b84410bd9189e0d9829b17da3bba2bec0cf09d31fac37644e780160e442b38df889cb1c2c75d419b8ff21dcc17c400b9bf2002c2b680711bb6059c0328ce100de370c0298011003237a40d982991bc6189c3e384e509b613a429f8e010ce637fc273819b0e661cc43f687eb0f7e1e1436f8085005e3a8405d8df3016e37ec29083a906f6077434a83c70af9139e037806500e2376c6708de90366014c3138dc30f8e14fc7008673027e37fc14c853d1bfa139c26d86530a8a084c3ef8637070a291a3efc06519c2004461d8c390b6613cc1e1856f070a10346fd86950fae37cc1bd837d097a366a3e3c653053206cc0b3876f833e1da639887eb0ed20b5a313cddb1bd206cc6e182990c4e136c29f8e011e2e37cc01780850dc21b9c3f687ab0f0a1ce43b7866f1a91189e0d9829902ce15140cf87310fd61b7c042802f1161188e07484e3887a00e40814457887e11ea080c4f90ac1022628e8088801737e40058ce10c4604f4098854507620e3c22c8dc31bd2023c22b8043007e00f46f98da91a2e189c08086530aca147c271479f9be636a421e8de91bfe0a342298b0888af0a4c14c845689c736a46f48dff051a19ac27146278cde189a311c00b19c237e409e854507620e3c3e384651c0237a4311865308b204b40938da90fb6376c77f853f11561e7c78e8df28fb705bc6e647c78c4615141d88137071e37a43e38ddb0cc23bfc4a447c7871e36a4268816f1b9a18f4233842d011e2554021843d1be51f0e77785cd0c523c3c39d46618c7a0b12311c6230cc204d46f446618a8a0ec41c7862308ca38043308f170aca37cc28f8dff08762cf40968e448c4704f46f48dc307621f0c6ed82990c451f0e6f4854507620e3c11685651be6147c6ff866b08762cf409b8e4488af376c0b78eb488a7114c24884568f3f10f401c847b0f361e7c3f687ab0f0a1f941b584df0c511e66194820a8c4f03a421e811d08f61c343bf87a08c4737a4047891312b6252401f82d31276093419382868c2f35f46b544e384ca2bea26ec51f0ac908b62a383b70c2d021e3f58708801737e404385450016141c11686230cf237fc28b87c71be50fbe78b8df2845b0fbc00584e309b637a41168d17000e035c77d8d6b1bb606cc713808504261b9c3d587390ad6067c6e182931dfe3b0c06a422d9bd2188c329800b187630e426e80750366376c6f1816f1de608dc6e6822d0f32189c6e147998526380426f84db0222116c1618629049a094c3ed87e70fd61dfc3cc870d08f6047421b80e91b521f06022810e89bb188c1f785450016138c26d84dd1bb6016404286e70f561ce4777819f1c023bfc339838f1bfe0ea428b8df289bb188c32983ef0016137c26d816f0f86370c5ec8e011e22021402a8d6b09ba1f0420887e11bfa1f7c35486250526373226ec4db09ba35f420882131aaa37f25ecc16f057a37323e1c65307de015c04286e90efe1f9c3e18e01053a116c31447c38dc21fb43c2816f1e05188e311800a8ad7138c26d853b8532067a230c04908c1002e00586531de201ec2b586791bfe19dc7008de30a76376c780853f08b60a8c769453b8a8a05bc1f28ee30352370c6fe829308b614ec769456b9de230ec61c8de90366376c6f1816f0a8e) (q (ReplayFast.packedGroup 6 0x5140ad415f828a057a34bc6850d2d06160b2818482ff05940bf418382ca060a0a9c14302a505560a18154829b050c0a6414f8286053a1b2c35d06c90d9e1ae836682c305140b0415d828a05720cec16703391aae34386aa89bb0e6426e47258f021c9238cc7810e311bf63c086fc8d471dfc351473f8efe1dc2374c77f0dd11a963d586a48e771f343c747378f9a1d0237cc7cd0df11cc63f4875a8e2f1fa439f46d18fe61b42358c7f30d611c363f9878c8b9f1fe42e746d38ff21b4a385c7f90ec11c263e287e28dd71f843c946e78fda1baa356c7eb0d59173e3e885ce89df1ed427746d78f6613ba246c7a909191b4e3d1848c8da31e9424642f98ef60be2366c77705f11b2e3bc82f88d631dd417c41cf8e86073a007c6d1001d1ab6365800e8d4b1b4c00746a38dae003a28ac16d1b3d060628a81808d431a2c3514037837600da1f2c06d07c9102e2a3840a81eb051c07a45dd8d1e17720edc17103b51a7e34686ac8d3b1a3435841a782de069a0d2c16f034906560b68194832705b40c9418f82da063a0c8c16d032115ce34885728ceb1a2c350466b8d161a7a315c68b0d39095e0b98256831b05b40c646258d161a921b6c54f06d9185e0368ee48bd701a4774457786922a722b6c0711d4515962608e7e8a770fa41bd41ab861a0c1c160419f89d21e0a005c3990355000e0018131001502ee29c81670176067a272c2790631137e031816f0ed5002e00584e50006018c2b684df07220e643b944e58ada139223fced51d1a11fa222c48d05f211143d34233873208ca272c0031b86376c02f800b0a7237a426f81b50722139429d800289bf370c001800b1bd219c426f8ddb02ce14e40da82991c3e1cec3bf87a10f7a2fbc2ac8df30a0e0eac6a6843708f614ee22c845b058e380226fcde302de154c0018065034e08c433544dd807208ca230c52708c1117638b82f9088b1eb43bd4387836a14ea15ec3bf07f50ab62a482818ade14120d5c03917de174c11941a9836a197c77780bb9a9e1562001c00b19c2000c0df8de908ba02ec0018ce1001606fc6f481b71bb601c40028e010cba0ac46e1845b1bc605bc2a981a7046237f46e682931e0e1c343bf87e71e1504be10980ce823705bc1598551034902ee6d4800b19c2000c0df8edc812305bc0d481a7055a3ae2002c16f0889000e670800b074a33841c38ddb00b206ac0488da9025e02446d48ce103560e1c6ed8577001614e46f184dd1be6000c2ac8ed70a0e142c6fd8dff0c2e3a8404286e70f561ce47528e010cea0a02001c0911b52002c67082bd070e376c2bb853909ba37cc026816708b21ee43db87bb0fda1fac3d587850e121cc4373819d010a0004109800500063a8405d811a8123338415e83871bb615dc005853908b214ac374877f0f421ef43f3847d0ab2137c0488dc308ca3bac70040919bc633841c38ddb0aee002c29c84dd1be614ac374877f0f7a15642838ed71bf6185c68b81670dce1eac39c819d0426138437087ed0d9a00ac074800f1c5602446b5855f80d603521c3c1ab057a11642b28ce084670d742868eb283570af422c8de319c2002c6f48671070e014c02c805700aa376c6e18d6b02de154c232822f1c0206ac14982330efe1ba400080071afa345a1c3c55f025637a40058671057a33846e185eb1c0218941c380711bb63bfc529863d148d189615e800b1bd219c46708dc30bd63804312854f1bc618ac39b85350a7237f46ed82310356191c3854737801613743e38df28c57002c6708dc3057a11643db87bb0fd61eac38487310dce14ec75787bf1bb518966f4816f1bb63bfc433863d10b5157e6f48ce1001619c415e84591b5214ac374877f0f421ef43f3847d027e119470085370ab2137c77542bd857a04cc2af46178016080c1f887c30b21157e6e182bd0abe376c2bb8ce100ae18ac00585390dd21b9c3bf87ab0f7a1ce42ac8ea50a16380430b8dfe8abf157c15e46178016185c6ed86e70f561ce439a82930a9e1cda30bc55105661cda15ec61702560af226ec02f1d2a2fba15ecce1057a376c02c800b0a72059c30b806f1bd219c46d4852b0dd21b9c3bf87ab0f7a1ce45f7819f1dde37cc1498e010a9e1f640118128857b338415e80551ad6104433542bd8c2e338426e800b057a380429b861700de154c6f486711bc61ba43bf87bd0fce156476b84df1bf619ac0b782310ade06ac2d982930d4e1892335c7b100150af600585550c2e01bc2a9838f077605bc6708de90ce2378c15e866b045e37f46b5853500aa1f6426e461799c237a400586711b86015c2f58e010c2e376c14c87690a7517ae22d85ea8c2f338430b8dc300ae0214750852b1b52378c61d8c39012e38943ed47dd803e043a3ecc6e90efe1ef43e346178dd21dfc3de800b0aaa01c42a9838f077605bc6f486711bc61f1c29a8dfd0462359430b87dd0d061f623eec00b0c8216946ab85c10a4e37ea3eccedb0c951f4e2248d9a8c2f002c30b8ebc8f8f002c2ac8ed70a1637ec6ff8ebd0f8715bc3d8c5bb1bf917ae32f829d0bd608ce29b82328f3f11041b5c35d06d51dbe0b3819e8a77059c29c853a8e1716cc30bc56f1dbd02ee05d80c90c2d1c1e19783188cd708c415e465781ae020a15ec06d02de0af46b240bb9bc6338400580191db202ec76f42338f7a1f9c11945658016) (ReplayFast.packedGroup 6 0xd340ed8079001e34142a38367010a1b9438083ad00ee1f6c20585630ca60a4c703851f05aa098c73343678a8e0e442b3840b0ac6194c70385070a3e1f6c733829304c6060c20182d483b7003c682805900aa38bc2f58d9c81cf039c1cd81da86a7003c682802d0e723a1404283910736397c02484ec869b3984148c5bf1cc909ee00783a11a09076e2908e5e819f14f402c80db0123086c0418d53033901e6732800f1a0a330465e80790022076c731827b019e34f40238e07035e06e47178e4b1cba151c1a9809084f709ec11bc2371cbd09ee29080e6846f003c1cd8d04819f392c0ed8e63004e00440078d05046e38bc0d78e07009e012c72f8dc1001e341406780dd01ae3984138c4071b39033e0078d0500b2020437086df1d2e13a40678d9d080e39841e88366819f003c68280590126086c0674237801e34142f582371b3a084c02a809301ae02042be86de83b7009c008800f1a0a06f4703804f0096011c72f8dc11a7a14340078d05073a06f47038e4b037e39740db8e2f198232f41a685531b3a024402a80d703f609ec040818f0dc214b474b879f1ccd01e60078d05198232f40ed8d3d04e201e470382911cc606dc0df8e2f1cba1fac725429180f2381c29180e787223c4a03cc00f1a0a01e403e83911a7a330465e81bd035e06e47318e2f1c9639740b785470bd6185c6ce8dd3012601c43ed8091034e118c14982ff0426116426880cf0de20a4408e846701ce127c7604271801e34140148cc1197a09c46ce805501ae020437086df0dce13a43f48e63036e06fc0de8e2f1cba392c70387eb80e2154c04881fb04f606323f4c00f1a0a035c04980550fd2381c0d78e2f00e204bc11b47e98a8a003c68280290a4606440ee80b1078e1edc72f83d11cc21f961d685628f6f0ea41bd4271869a09c4731434d80d6003c68281b71c5e392c117810a84e3003c6828cc1197a392c2f58e2f035e06cc7038e5d0a46064c0c881fb03e209c41a6831883b7003c68281db1c0e392c0dc87e483b7003c68287e91cba076c71781b70f6d1fa60078d05037e1ede7258e63055f07f43db41db998232f40ed8e4a840b0bac2b041db840a07f40c8861109e213cc13880911d7200640d281db055e0c62102c27b04091f9e1e88a4c8fc714b40c947d7821a39d207ac12101e91ede29181908db310b4275467f8076146c2f682610f161b640c145ed887a0daa102c205031913b6290853a89bf14bc0c9400f801e392a1c3c05b04c21dc205dc043076a023a018c52f0321003e05d8e2f0f0a3994031800f1a7a00f404783b1075e398c2de8e60801f02ec71787db0526018c09b8dc109be36740498031070e0ebc3b5808f08b2010c02081271cbe381c6e9835d02ca016c074800f02390e1e05d8e2f0f0a399426f8e61070e0ec42de8e62870f018c3b584d102621edc23340bb826202ec73187d7026e3704032854507621f8c1c7808f1cbe1344020843d08ce381c2168a4f027a06b472e40bb8fae137c1c381b11c0e0104032808f075602ea1c3c5390fae137c6ce805d026e37043f38e07008213b472e86710016397c297819103fa34f404980310262374c074838689db137c6ce81371b821f5c3f38e07008214e402e81670cfe399c333843f0a16002c2ac8e5f0f7214bc6af8191032607f412c8d3d0bda024c01884ed0cb203a409a8dd28fcf143c3ef80370fcb0d6472e47df8a723a443dc8ee08fb301040c647d787221f5c73183991cbe019476247d78722137c6ce805d02ce04dc6e087d71cbe01942a2808f0ac6010401e851f1c0e34f4733826701261f643b8c03906ba03a43b886228faf01943f145a389a2168a3e8c0650fc11cae1d5808e89bf1f443958061198232f43eb8e0700821f7c73181b51c5e137c11784f11d4606440c9824d03f607c41a083188fbf0ec43958061011e0104703813d1cba1f5e0dd81ad1cc617ac717472b80c204dc6e087d71cc61f8c72f80390fbe0104703851b027a397413081830e561c0c31187d88fc7010c1db808e8fbf01843ef8e630fc30ec404747df8fbe01841d7808e8faf1f5c3efc5c71cc11f660988dd28faf1024096c5bb1cc902ee72f87d71b3a017429c813d1cba19c405d800b053237040968dd28faf06d43e8c13d1cb91f3629c81b703390ffe02c81b70a550fe61fc849307fd0d9e01c83668e1317c428246298b9a3b5431487090f0d067e04983d1033d1f1e1a0835a8f8b1d2c36547c3849a0a1a3dfc1d90a091ede24f84128f6b03d401247b38a820da23d8c43d08f51ebe1ac8d1486cf10f41b347ad8a3e150c33985608f570efc1fa47a98f5e13723d3c1150cb102ee28686710175067e067819f06cd19a628586690ab11e9601c8ed48f4700f4047479384820c3415f47758eea37823c7c43d16711e361df83f68f0b018c3b947338e4a1232270c4d912b10e1e0b38299070e06d405d873309c21962225c44b1cf11e060328462801f0a4400742c9868e0b223bfc77f05a20b344fe477f940a0b4c4fa477b87a235023bcc51d0ac51dde34185d10d011bbe06786ef03391dd66f281b51ba91dce118854d034d1dc6381800e8ed7154c1c7476987361f5a3b0c3211ce106a629c81a88c4f0164313475b8d2239a23a1c3231cf91d062a085628ad7017c2b543ed82ca0fb2060c68b018105460a1815082b7)))) (q (q (ReplayFast.packedGroup 6 0x3a1410c487390e6013c0218b9a90e72e9c0208c3687ab0c04189820f094e051c24b814918de2f0c5848c2f03ca0f541fd83fd004a05bc62184fd09ee215c0d8834d18d50f5661781e5028e052443983d507ae319c632802502de13dc621837b076a2e840d788569613051c0a4816d004921ce0a3814910e60092150c1c70d0e07b40bf87450fee1d3c35582a1043d030625f832f01812bee13f818e95e302b40a9495b88e611d44ad46d1898e1a1c0a184b10da12a760eb823e94d317e4304850494a712c452741ef80fa03920f5c1ef05e207aa527c321014e054a4fac3bf07f9256631a84d30d3922ae268812108cd191e32388aa92930d2c75845518aa2069249dc32b1d3124560348ea29163071c2bd80ad03d922ae09382c290cf1cc4135485b89a61aca1e2c3c51d7d201e29481908ff313ec76d47f383361d140f447eb8bfe0a223f4c7b704451f7e26a86b28fa714a40c747cd8c6e1a723dbc7230ea91e060cc821c82ab1d3473981548efb071c0f647078e621d22380c5ff0ce906860d08d968daf1a9436b46e78aae1b96149819905a2385c2be8e5682c30cdc26681190c36058415486578eca1c7a2bec54d034915ae034823e8a5706bc70645158a52064a285c199054d138611287530ecd11e612481990d961d4c10f445782ea082a225c3070419112624383de881b3a241374403863612cc05680ff02a90fbe2a381a487c7044430c82c287a7148c0c743c9815603240af8bdd06fb1be43904039887a00e4747836a85b30ec43c0427b8c2618341268706846f03bc12b414b8a1e00b437086df1d2239dc1f681830f9a0c6c0e3814a8433100c042414b8a7201643e6814b0edd01de3a88222801f003c20880768297092419a822301f71d4c365402b805614ac6a8823280ff199c22b400f801e34142be8e2f00fe03ec0d7814b0096381a07dc07f027203ea10ac5390ce22fba07dce5d042a003c6828d9d00aa03ec72f802f0432020c37287010dbe39dc3708e9700fe15f4717812b1ba60b1414c856b129a0b5c23a836a843336740078d0501b6216a10ac23701f701fc026814b01f5076e287802d0a72015437086df1d2239dc1f681830f9a1dbc124831b042a08640bfc19b0e8a07b20a5c07f0afa38bc0078d05035e06cc0db8e071cba076c73140fb81f634f46ce800f1a0a05fc73182911cc2036c13d814a82ff03ec69e857d1c5e003c6828d9d074a05fc0a580db1c9639841f480bd03ba07f4703802d0fbe0fb20a5c14b0cad05fe07d8d3d00fe0134283850f0a16381c7338285032a07f4725414b8afa38bc0078d051b3a015436f8e7705b2398c29c814b0ede1fcc0bf8e5c85b303ec69e807f009a01dc6608cbd0a420ea43db837d07c610343e9414b9d0a1eec2be8e2f001e341429c83a51dc103ee03f804d0afa38bc6ce800f1a0a03ec73181b70a72052c2258e670a160e94333840b07de15620a5c57d1c5e003c68280fb1cc614e46ce81b70722102c36f8e7700aa1dbc0bf814b1cb905fe2be8e2f00fe0a640958dd2829715f4717800f1a0a367407d8e630a7206dc2058e850f761fcc77040fb8a4201fc02687b7077e01fc290804d07520df422487b700ee027420283fa815f00ac1cd85ec80ff37040078d050fd639742be8e2f036600ac6ce8055015e1fe473080db00fe1b7c73b80fb033a392c109824481f736740078d0500aa15f47178dc100561fac72e81b30ff2398406d807f0dc23a5c26d83a10fd203ec731800f1a0a36743fc8e6101b60ea427040fb801e34146e0802b0afa38bc3f58e5d0366367402a87f91cc2036c03f86e50e021b8474880af006e381c027851504b219c416c40eb8a5a063a066c52f009e0642058c047032102be42d8e4b1b82003c682802b0fd639742be8e2f036607746ce805501b601fc3708e9102fe381c1948cc1197a090c0f8880712220d4410a82190632091c0078d051b8200ac2be8e2f0fd639740d98d9d00aa036c03f86e50f3a1b7c27486e10dce059c65d8cbf03ba07f469e8093016202bc32c83c707a20f241e9814b01d603ec72f877d1d9a12341c880cd099a132423c417f84c205fa42dce610ff3101403b47f38a0e143c2858e071cce013c1e043538a5e0d4a3f6ce8500fd1fae1ac8e4a8fd317b472f47e78baa095a3cfc4d50d3915f62be8e4a8de3012c29682850325195e00780011a090dfe297804f06fd15f603b853b8462153403881a689db08bc122440b8052015432b4403800e00021e0c27f03250d4e027837c825b0e9c116407780ee04b473142918a420ecc116c0490a75076e29180e784fa064a03bc0771c95024628d8d4080f314f401480d7012101de03b80e700f20a4478c8e611a7a003c6828e5f07f20e5c3f340e7801e341407381db1cbe14842a2834c83b7003c68280771a7a00a40ed8079045a0a440078d0500ee34f40148ed51cce147c78942918522381c1a98391001e341403b8d3d0052076c03c80dd01061b8474b83670752397a1b3c51b0ef50a462a285230ac60a441a9c3ad1cc10d361d9856285ab043414542af878215ca138c3d1122901de0078d0500ee009c01682af1c0d01de1a681db00f239940078d0500ee38bc29e82710dbe02141c88545080e158c6ce85230436381c1a9819c84e3399429e834d03b601e473b819d043609c203bc3591cba) (q (ReplayFast.packedGroup 6 0x2fdc20a84a7092e02741fd8147029201ac22f82711919052e1b98bb1005203741b68b91028230fc1b38ca5074606f41ca8c5900b216f40a58082872b0db45fb809d07270524034818106f708bc06a4367987e0d9c646839306260274180821106f50e4e1b983a117610dee1b98bb101ba10542538497013a0fec1d4850e86cf0dcc5d8802901ba0db45fb839706ce31bc3c585eb0dd2316402c81af01050dce1b68bf7082a129c24b809d07f601844918181046a08bc6598c5906f632341e88373187e16f465283930fc20dec6468497094600fc6078395089e1e3a1cac03f181e0dec646849709460ec4652844f03620f521b9c14702920dca1b6c39506da2ec41d8877a872b10542538497013a0fec1b68bb1093a030c1bd8c8d07a2019420984db18b2051c180830f0946052429f8025007e01046078c3f072a32943a0851f196e0a3c22a826708822c021cac3d103620e54526453f89ee22dc3a0839519490dee03280430e4e0eac27b837a89b70db45d880c3082a129c04e849d00c606043c2841286db02741b684db0a7701c401944db86da030c20a84a7093a102e29d841286db316453f83a10816354c04980d900aa31643778cb306da30940148415094e125c04e83fb06120c3c20586e11d2e152c547876f0e6a14fc652800f09b60afc78f8a4907a23232547c02905320a8c641800f09b61dee2e38ca487830f040c9827d08a1136e2a586771e3e158464685070ef50db662c802900aa2a3c1d0840b0dc21b7c74b836d1cee1dbc1498aa086db136c29c853f194a32f41b683a90ef63232550c055028e01bc0948465001e3bbc0998c828ddf086c29e86ee951f316453fc1b319060d646374a59899e057a4dccc59036e3292491c14900c2035247cc0710215217673589009003310c0db8c6a8fdb15bc2a68309061e147414087b31aae18c416147e58cee3c123d8c033178601ac5f280d700ca2e82289c4f700490ed62938043076a144a393c147029219e602180248a1f254c47c80ad12450dce0b68041004908f6189830902920354208823c850b0e44047428182de147418784a30ade1ecc28286790cee177210cc5f10ce9085633c856082c71c9c0ce40a1805a00a45df405f8c7e1a72026c285021d00de2b78d56806706045e1837318d601346318033174200a40df83a504321b847428e971d221eec338803718ca143476a821517de1f9463b8c430a6614d463c85250ba205bc1408c72806f051c0a4845f006e30bc012850f02de156429c8c4280670dcc635804d18c619c45e1818106260c04050816302da05bc1058c2f188600cc28781bb0a72017c42e855910ae1ee40568e971a820eac632416386e631ac0268c63030202840b18147029200920b1c043008200fc6328c2f180606ec33f40a1873226e452c405f82da209c0d88c2e809b2f0c1b98c6b0302013452c813318360c4c0a38301029200940b6816302de082c6178c43006606c402f813d02722e846018219104e215c40080e90dc2028432c404d86e631ac5e1849d09461fb4621800518f20ac460d8467009a1da61c8876a809b116c32e8769009a04f45d0404d809a051c0a481bd185e117c0258c65180602bc74687b08ed301343b487e494b30e441cc839f18ca319c518c5270a251fb63f683a507322e844dcc04318c91fb63f68539009a2f0c7708769804e1ee43dd8e971d0a1da410c8ba08fdb06c40db8c2f00822e823f2c5370cba15623b4c043007e319426e8c02809b14342878c65009e30ba01bc04f009a30bc01b8c028dd7051c0a48d948a270f9c1bd4373828e05241b9851300491b8e0d980848b9717f433a451386e6118c0c0851d0a262e841d885628a272f0c0b68c2f02de310c1808313041606bc42b8827014e2012231c14702923b9a1b9c18106e610962a2851d0fc9103e172835a86e70dcc632840f1742005c0c0851d1a7e1514212856f0f6614142c686530b961a4c2f88c770a2e1da2212cc730b7e319a207c18106e63194020803f18060c04189820b1786125c251843d089e103c6338d3f07a226e453f440f8a3a0ee478943d5887a29621b9c18117860c4c180804f0086082c6178ba106e60ea42a280431742013424b84a307aa0f9c6da840f0b2617f422843d598ce03741d080010dc61bac63384d913662a3c056842486e7127425181b9035e318c62180050c2e119c1d4846283030c4c180820f07aa31bc5e1851318ca010c5d0804f185e009c189830903020e841d28c6718d6101c2a28ead17ca015406b87ed035e069c621418180862e840268c03009e30bc0f28027093a128c0c081bd037206bc1b98c6b18c6310c00286170a8e31e42338c1b1d6e116c4cb8aa101fe0b745414181964206021b9c0431742013c617804d092e128c1b98451146206f40dc81af18d6318c62185471c85144e5e18c6f07aa129c24b84a306c60f5c1fe851303ca30bc0258c03089e10f44dcc9b9014e2582289c497094e0d8c1fe8bc318de0f5c1ea83010626083c289804b18060d8c24b84a31671144e24b84a706c60ff45e18c6f07ae0f5401383010626083c53f805102722e8461783d70a26318c0dc81810e5a36241cd8d4094ff30bc01f8c0314fe098409e8c6294ff0c041878a7e967b101c5fb4a7f94fe04f41434b39889e10f454a47ed83021fb43964b218e5a) (ReplayFast.packedGroup 6 0x301c5de83a50a6e1974776843b0c520d74049878b1426044c351408180b62f345e98bc900ff0e9432e8eed0b9a0ea202dc05501ae024c3b88c8919260e9403f84010101015e24e84a308ce009c4398b9717262e645ca8bbb06ba188c21e80e90126016c22d86ff118a1ab2006c04306d6003402b8bac810f01a41254057808601c43b985bb17690036021836b00e204bc021836b05620dcc1478c3d005a015c24e84a3000a32bc2338393001a1b7c3b48080801b116c02b84e9010e23e43ed8213045e0a4c1cb800d02390e4e097804306d60ac41b9828f04960e5c06b80db179a325c1a6c20307d602f2147c04306d604bc14784a7093a128c088834d002200143b9846711f21dac11783a708250d36021836d06d50a3e0de836b186e0a3c09c8bfe851f06f426e843d0f0e1e741478c4100e20012147c3a50cba11ec158845b182d04be021812f069a0a3c1c9434d97460d345d6412f80860d9c02681ff0096011c0088027009e1dcc276812f176a16ec5d6412f80860d9c1ca805507622f34644839b0126035c04086df09d204bc47c43b180aa0e940df8c05178e31ec26e80d71e190d9e1b38bad173a06d45d1439597e606fc5f4437b872a2e6c5ce81ad174508ce0a4823286d70dec1b58bac87531e24376439797e606f45ef4373984206f460b436786ce0dca1cac395037206cc6164395989206bc619439398fe06f4619428f837e0a3a1bdc37b18aa06bc61e437b836e06f4616437398fe06dc624436b973a06c45cd4367837e06cc62a434d837606fc5cd428f975a06e461e42718a8e1de2125c14906f508ce10180b6811b14a41048190808704c409b8043076202320c2cc03087a3192046c08d03070194047408d811a052a021c13d04960104021809b021731fc61e81ad18a9026e04d81bb036a30b204dcc3303623122021c03d0082010c013809b030a30746028011007a00cc0218c7b004e08cc3c1808702161f6c0c1822f052611645f4805b1e0d0616008803d0066010403981bb17fe21cc2868671073200e422c818281370c0418782871842302c63f8c3d179a03a41308c890a36302c24b84a3089e138c21e809b127e269c39680a70309092e09e8147029209c463f8c6b030230f40d6824b18a909c609e8271051e310c0da8c62851f051c0a4824a84e304f40a38149030209c40dd81b104963122138c147029230cc0da8c2d049705bc031802483b70fac6b041838f0a129c24e810b0ed608bc1d784128303010402641598a3a16420a5c51d1e25028e0a381490a2501360ff8806806300c464d814b051e076c646804d187e00ec0a583910062326c1d68ca5037a0604042818104e2303c0268c3f0062326c0a583ad194a06f40ed8c8d0a3600ec0b2835d07222e440a381410dc23a5c748836b1a82060c1f68437096610e412c831b0f822f3c0ef80ab079602b405186590496101c5fb88f502b204ac612415982ae056422241818062060464d4271809a30fc0188c9b02960eb465281bd03b632341c8802b0303015459e404d83b632340a583910062326c0268011004e011c020804b03022ec460783ad194a1374138878b0dd20ffc0408c5900aa042c1178bf684e301340208bb1008e2f3c06b827117ed01360188c9b029601341d68ca4809b052c0188c9b009a0a3e1d78bb0809b076c646850d0aaa05b40a58391028e0524017836d004a26e4029802b181e02143708e9706d63bb421b804d196d076e0188c9b074e052e0a5837302960d341478c8d0062326c1b380d703b62f3a1b3c393051e32341b38f1b13710d9e1c980c318b200c464d831306120d9c488840504810d9e0188c9b04360d9a1c9c07102950dce0358bf686cf1014659428f98de052c147834d80ca2ec2147c14b051e01c462c428f82960d64147806f18490a3e088828f032e0c241878c83057e06cc14c8a46851f0a3c1cd8bb0851f01940a542718062101c64d414b829632940188c9b080a16ec65941db80920fa46b0416386260c040a480b9017a011c106414b8296058c3d18bb082c7052c0b18c5903b600c464d8291191a0c4c1848407080a2fdc659824104360e6c51c41db835e30fc0238b0882c700c464d814b052232341808497061e128c2a3836d008e01142b18c3f181e147c65b828f08aa099c2208af7127e01f4520414b8062326c20381810852129c189814706020c2424b814907fa117c290834d042215042a38241048900c60a58bcf04e2012401880650e5500c65d883a104e2052c5e7804906da31645d8836702c62fdc02a80db006230fc0168b910282020c06781db196632942a58f1e86db051c0a4816f00e200921b3c163006230fc20a84a7093a06bc637840b18b109c620a8497094e0fd4646816317ee00c461f814b179e0c4c180849d04e235840ee820d002200f45d880db072e01541b381af18b21dcc20943678a3600ec3948c5082c700c461f814b179e10542538497029231bc13881dd00d60d9c06a8c8d07ea084c11a822f0076146c6b08cb318b200f429e8bb1035e01640b18c5086cf052c5e7804918de052403580d508c608d46598f1f0b7a3292138c4a7092e052405e80b700920fd2018c14b179e105401881fd18dd00c602384a7092e052405f803107e9052e04e836d17ee052c1c98c5882970dcc5d88a7f02960dcc5d880dd06da))) (q (q (ReplayFast.packedGroup 6 0x9442fa8434884b12d44e243c3878615ca14fc21d053e056a205c7f10d2d0e8632283a0880f0c640e281ec88030c34127824100d600921ffce810f7e0c621f8c0691d6d0fb6128831887d703240af43e9938a02345a743e795ca032451243d586323a040ea85048797296c04689908793135434f43c780c63a8a1d8c36f07e90ea61b78452874716b428243a18c821412157c1d5055d0e5e341867d0aba02121cac4cd02bd0e4e2138bda870b109c15e437d86de1eaa1b9c119099a05721b8c10d08a50db625d8a4e86d70dc429843698a0a0ad40d182c0861f0c3410842b58c6218ec28242b180e60392156c5df0c0a1a5c25a8b74851f1344209428186760f22138c0590dc5092e1cc87a8847b0d243234233886622aa0e7c6890b9d05a60b481ce842b0c840ca4141865e0502097c325025d047626a811c809b019402642058a5a2bea02bc52900ad015613c805483b701c43b5419d868a1acc156869c832b12e45784185865e0434305828a830712dc527408d897202320b5c60508a1055e0af837d01c505062ff866a825f12ec0a9411d8b5618cc34f411b88360382074c4b90152033e07086f30dea1c6c386844902bd02be2c586a08143152c048c5a50a0902360548152811701ac6be40858c66356a03cc2950439015e02382090329015607787e6809b0ebc3d1403b897a0efc36c403199a236140db8d6e80570cf41114005800200c40228232800300045d0803b006201341c880550066358401583f100090156045804d830600ee008803d006500ae0a48209016d00166178c6500760012013c147029221640124005801a00c40a480b9016e0f1c0ee8209185e146c6a08e9318a10006002803100020e841cd8c6701423192000c02700d62f94002836d00de306c621805902ce003401587b11786000401480930dc20e2c1c28957120e20443d3402b804e0c24002836d062601ac11d801d18860164015854500621474006849d00f21abc0428c650dc21b7c74b8e771daa023463b8c730ade16cc28285d10d39009e002836d18860164015800d0062051c0a48033004a01e4357816d18ca30bc28d839b010a1b8474b8e91012231441e380ae800b0044019804918ca0e6c0088033008a300c0238c2f00923194015800d0062009c002867f18c5009e00880270056003401884251886319c0268c73019e08f45f2404d8a8a0044019831306120134208823a800b001402b4053893a0c24758404d802e147418084970ade16cc029858d016a163a015c02b074a00ac0268031072211841cd8c88805731ac0268055005600c46328c670a4e04b2015c0e900aa01340068c4318ce016408d80450056300a08dc1db006103a602a80e9080a319a074c31306123aa411f88f880ab01340748049008a00346328c0302362f9402a802a823710442de8c7281d3013408e812f0062052405b80e91d26046a097cd610099047602680790061046e1e383eb07e2319c5fa8c6481d3003401881dd04120fb46174079829201e2057c1dd017d01e6013802f005a319461783f1041202fa029c69b093a0c2434e404d80f200cc038804d00d600440068031080a02840298c4281430e9c518405398e6028401980530f62023439c8e85010631ac1ce8c64811b14f40ce821b17c9021e1d3808680f331ac2e38c66809b00cc3d8800d18d601e463383a3009901e65e1803300d62f940388c4300a60034018808d00f21014639408d87220e74632808787ce3b32026c38512250036018800d009a021c400808d00da14ea046cc6b037a30ba043c04317410136021804d00da00cc5d0808d00e2021a046c08d0a3a1f92046c08d009a01b40378032811b1514026806d0066004428e8193040a1474026806d006600440c98043174205b41898309061e128c1618369010e01a40d2823f0ade14142fa85dc810f310c0d98c6280db011c046404d80862e84021804d185e06e4631806d00ae0c4c184811b0ad60012036c5470501015e184849d00ae31e430b8c1b0a8e0c4c24b84a300e223e41b68281006608fc2338049008a3aa40c2845b09b211345b540578a8e147410a404d988630bc0d78ba0801b00c4006806d009a010c1ac837a809b01b428e804d03fe012c0c7808700ae081428e8301092e13e433a858e810f14740ff818f009a016c023808709f2163c2c885ff1a7e109c2b340878a3a07fc0c7804d00b6011c3bc85610bfe164c2138d3e80db129c24e808704e202042a38773046201b43f681a481030eb4209407f822204fa02dc04f0099015e0218301061e0dec14581ff07a500360188043028e04bc00681750a5201340ff804b15f60044013804f031e096402b805b10e62eb45cb8bb90a1a0e642f6843d0cce1e1c381879d0faa188c3768b990b9a2eec15a8ecb0251016e02d807f0266308203fc1b70266306202dc05b181632ac6448517015d016e0db83a51802317c0408c4c80af00c4006852903fe063c12c812f15f60134027804b08a6009c008804702ea010c24e830909460ac404380050ee61ad4233805700fe016c5f98bd717f62fac1d2808181023bb203fcc21183e2ff4615807f1851016e02d845b195e325460a850d015f02bc040ce9b0c45016e0a0805b02d205ac43b8833109a235c19081570d0e1fca02dc081182a016c5ea408180aa114c0408c0b1826) (ReplayFast.packedGroup 6 0x19fc11c87051022066406484111add08e608f806f06821cf437f867f04721c144088199019235ba11cc11f00de0d0433f873d0dfe20440cc8e110b7e08e237fc35100dd1ab626989488cbb091c75c406f85ce01ba2f0cdc70e5d01be03782430bc1185e12682be80df0b9c03745e78fea1a5a037c06f0bc30cb41ad459f99a2341c06e8d828b37334466480d919e1158666884db037e361229ecce71ade035c690443f813235f4107443583320b44704406f86b223e403743978d860f9a142cccf19a606ec66a40a58d021cba037c06f014a047c142824d057e0cb4098812b050e06240f8872f0d1a0c3c1b38318850b09341608617057e0cb4098812b05160a1c339816d06ce1972052c06f023e1ae453984b510b101be052806f023e1d54397828510650c3e2b08d450a863a1a142c199022e1b0c064833511b62754192810302322df42698eb10d3a16642a4863f044a1d4437d8e7b025e1b8c07b809d0b4a14140c48589061d040e26a8102822f1b0c512406180c2023c00980d482070cdc0ad87210e3e1d4c3b2822509ba16643a040a580de216408f406f823e1cb4037843512b2045c4ac8435020602944ac8435066a0a141cb80c90232233c4e6832509aa024475885270b3210fa1cbc959086a214450e84d501221a742798527072e0434503846b142910fe11280f70a7a1d42155c5990fbd0a1619a82850192056c390871f0ea61d9411284dd0b3218647434285866a10d44c4885109aa024434e86190555045e4488ac715ba27bc4cf833702321334192887302b9040e4ac8435033202964568a03165626c41ca832510e501be329825900de1cf44088335033221dc08886b911c6239c4ec8a29064a12ec0648113022e029409f80f7021a39ec5ba870f0e2a1c643a7829f0df21fd4112859b0396167c2db85bf0d2e038c2f385e100f61b5a052c4bb064a11640398137116e029404f86a30d5a1e8437f81031a86018406a847d00260a12081c07308b2040c23e843f0842038c37986f50e9e1fc411285b70d2d22de0978e6d01bd21de19a81990d72276451483250192056c38e87210e3e1fc43a98765044a13742db8619055a19f22f5c6190cf901be037812990221cf419a81990d7204a44ec8b81145201cc19283950e3a1bec2f5813e82531ae45c08a29072a1334064872102ae1d4c2df822480df04c409588110e7a0cb40cc8877050e07f40f8806f025122ae5f18be1063104a6094801f028e035418c8b9f17c6035c5e04877849e01bc094472d823e218c4c883250cfe10d44ac872d10e71c7437d8e7b01ee149c048c4d5023a024475848598d8629ba426c863056920ce3618ae490231ae457447558d862cb2155c3250a4e185c07b82471cf60aac385870e8e7b1ae459846ef8ba2067233fc6b914e514c61288288896b093431b82c0852f1664758411f85ce0cb45138297049a0d041ad824315ce0cec08f84cf07d6162c2d08723032e1ffc16082ef8c321aaa08fca27065a0a5c1a0835b04862b9c064833b049a29c43778b8d0aee2dfc1ca87210ea60bbc0cb82c10c6e047a177c225043a16dc0e2800d0631047e538824d065a0b0415f8645024604ac098811f050e14c41b381890ac10a5e513832d165e0cdc14b835b068a0d0c5c68ae70dd2162a14bca27165e0cdc538832d04862b9c374858b171a0d145138b2f066e2b9c2c58b8d0192058417b824705de087414f87550e1e1cf4391815b0cfe0a5c5c489d70aae1e0c25a81c08b1703241f585a10b161c820b0c0c9066e05845c4867f0e421d4c11285990a3519fe064839502be2dfc261867e89c313542704161866e0b440b08b7f09a6138634e8eb10c321664270850a80cf019c04c48078afa154474346e98dd22cba400c11102b91fce2d087e88fdb2b941f58a248fcb02345278a988fc327a40c18a148f833be41f542b1856204fa224c60508911efe38d87ab87d6289a3d4c605021a0a323d3c18316e51e8e2cc86aa861f0cb418782868f3b01cc09f478f8aea19aa3c5c0890d051e263a280e10b8a1df23c1c0f7021a054425b8b728ef716ac282438d871a00923b8c41b16ad1dbe143831902ea07140f3476b83b20f0a067c41b0966033a3b4c59904491d0630c86b4853f1c6c064829f0912057a39acae5144a0e545be472d89da28ea395c619054d1ca62c085870a091c9e5468183164d1c4656a8199164d166e0e6859b04451bbe346868b17191bb66e38b8c8dd329c40cc8ae68dc727540468b5e8dbf28ec06489e28d5f1f6c12046898922127c1fe467f8c6a1a72338cdc714e5197615a86478d22075418c4617865a06243018288853f051438d874f053e066a1f5c4cf07d517b6559836d13b117ae07b8e7a8b9f18dc3cf45ad8e8627a22c5c753044915ae274899e8a7f2624064899e8a7b1bec73d453b826e0a32298c32d06320a1c0c38d5c8a4f0624301828c8a37135475845178e221c82289c9e906da2622287ca7b06da267a231c463151913b64f1839514cd13a64c483951399139e19d815e89c7034c27344dd843a0bdc1554397872e021226dcd7f122a382225ac175050d0e56064833b072911ee3a5871488c70db44d8446193620234592445f9c6e1a5471d43b1897a0ec2224c28d019a114a1cbc603072d111612885dc88730a24145804b032110de43c8504886b)) (q (ReplayFast.packedGroup 6 0x1bc3c487e5868a1efe122835a8f131e2450347a786da1e9a3d5cb8b067a168411147818d862aba212c6bd171101e63438078853f0cd419e8b30847b08f414f84250f021eac42885128f570d140e3860b064e032414b87ab106e144a3d5c7450e1e0c8405385ad03da1e862ba86a0852f0cec38d874f02be088c26182968f030a7c212860b0bfe269c3c087a10192071c19080a70f562dd425b81830ec21c3c38a874f0e96088c2dc81ec8f570fac38e86fb03061af45b847a193b21af44ea45ad8642060c1f444258bfe224421285138f421f7a212cae50d7a2ba21bec3511a4d0a7e30485f90c1617fc193806f133221e44f48a7b155e2a8c064833b096e1af45598345053e057c38e87210df61d4c26a83451d6206742cc86a104460bc43f2429f89861e84758423d8bbe01bc5188789068a1eac0e3823d144e248c289847b0b5908f603785df1462071c3c480c9067610944eb895706420df438d829f072a2cbc5bf824d04790df619086f30e1e1d140708183149e02343be841508422dcc2558b610aea0df45a24425867603240e38425049a08f4578856b0d861c844ea8753096a065c10e442586460cec0e385df15e226c414f85790d861fbc4ea86970c0a10923d5c78900de2ac41a2806f10f21b0c55786030bea02423c4c06f134e2a3c3d58af713ae2e3451387bf12ae0c84064878895ef2a3c11c8af1838e029c550c36d0e2a1d2c3a14a8f956229fe35c8ab280f301e41f54a4988f6079a03cc71d0e421ac43a98078948f04ac1434a4183763832518cae7133e29ec28784bb064a15e42f3c7190bcd281e4088ae69373269c5388a35132229cc4f187c18f820db24d3c33b067a28a24abcab1014e275a4a4c9d9014e2aca49fcce919b606ec675492393d2029c4c4445d82861172489c71d0e421bec37c80df122229c40978990922306646b881b91acd1eae379871b12221eac5c649118dea1bec379871b0a260fac2f649078942125422748f595ce267c53d850f11cf029c471c71511af1d2c0f548cf965e118c5988a030e1e231619e88778e360faa439c715014e071c3a581e68f8f029c68347a18b4a1e82325cd7d0022358a295c64b1bca14ac679464b8c9606dc0de8dd48343048c0d0477b81ae33ba3b4c0c909b51d061a1835a8897112c1ad464b99ba06c4673406f85ce0cb403785558686090c1ad448797160b4459842ef8bfe05042ba85c907be155424382ef0cf509ee35e8a6e8413153c325414f8a9a16ca074c7c7166101be037832d029e0d1406080af0c9203a44318a3b0dbe278c530899114b60cec054877b019d03a6037814f0c920d1410480e910a2159450140e9829e0d14037832d06b619241048741061e1da4060868b06760324074827b02de159213dc24d065a0b0430b8641025604c4143828b06ce07c413d475593aa2d7c3aa873481d301bc324832d015e0d144568b251362106c074877b8aea19ac49d85f9091e3ac4367877a8ed32244563856589aa3ac434e85a507410826037814f0c920cb41a2835b0aca21444f782ab04120c3c3738a248acb0a4c403806f0c920cb40578565061e21cc0cc876905a2155c70b476981920cdc4ea8b5f0206106c054811901c22df437984d30e9e1da47584873865a02bc448899f15ca2b441688557015234cc10184d50cd61b3c75887a18b5629a2324c32d0c12161c33545658e8201ba0a7c14f00de1d043c0806f065a02bc2b2814f06a21e8419d80c90e8221cc4728b3116c62764126841b015203a407085750de619ac49d871b092e056c1ca864702222e045348649058521ce064833b00de0cb405783eb0e3a1c8437d87530d7a1b8c2d082f100551f1e35e8b2c8e831d040b982088f4301bc4488ae904121af457245658aca21440a7806f04121e0651486bd1449159619b806f065a02bc2b28a3b0dbe29cc52d83eb08361c8437c80e1015226422b2c293029e1e040b781a5122a3a8c2a38019002201bc19680af0aca08244ec80b915d22d8c5c580a90192155c6844781829e1e04574806f065a02bc5b1841b033203244728337041227645c580e905a216dc70d8e15081235c23c0c565029d1d0619685ff028207fc1444565866e1cb403788910e82082619685ff0282161c2c081ff0512094434185050a8619f20a7c06f065a053c4f78a290b4208243e38a028413278c4f7832d052606641e38e0905a228942ff856506b628341828209015226221e3c1a50afa0f1c2a38cf51c7206fc7234209865a382469082d1144a17fc0a082090511053e0a7806f065a02bc1ad833306822b1c5988b25136203241f58755815210d620d8516829f01bc1968337029e28ec36f8a7307d61c7439086fb0ea6168411180af05e20f2a0a7c2930ada053c3a08ae9086a2e2a3a0c6bd066e2b94396c1990b15053e0378337065a17fc2b286750cd60d6c2478493095615d42c38581060a0a2c07b867d0d0618642a185630b660204061814f13b22d8c20d80e8829f0cdc2678a590e3a1c8439186fb0ea61ffc35586ff02a2053c178878115a11bfe2d0899e829f02a40a7411f864a0232037c06f068601bc1a2811e8ac30c9473d411f80de0d3c08f42398d72276208fc06f068208e40cb86ff023e19fc0d28915078e151c382881101921582222c4310c5e17d422242398dfe01bc1a0811f0e7a) (ReplayFast.packedGroup 6 0xd0c067806f0d1605fc0028ccb178e04dc2128e811a1a0c34127809504ea1e3406980d10cf1025621383b50ace34bc699866d049500160bf82ad065e060426086750bf21a842ba8585047a0d0c1ad868b00de0d340028173061a01bc11e8275012a08d401e8cfd0b7e33da0bfc06f055a033c0c0832f0d42130433a87e90bf215d42c2823d06860d6c060868b0872050c19082ef01860ffc1898687084a2e4c07483191d720ce40e28cc7052a05fa212c13708490ffe03782ad0182033c21c82ef0186060419786a1098219d42fc85750b0a08f41a1835b0d160014189c173061a09d2177c0df0de61bd438d86fb0fc2025e19f8a58812b025413a40058162025c0028318830308f41a182ad065e0d6c067806f017a167c3f482ef199604dc2128313030219aa189c251048e03a419c806f0b3e02f45e28687055a182413b8d15062634d42c8838d89f2193469d86a90ade34da189c1e303c21ac437a85c501c90bbe03780cf017a167c3f4823d06860ab4197835b018210e419085ad0e2a1be43a580e501be105406182ef0cea19ac24784930f7e060420987db04a2331c3e580e905363332177c2ad0c1217e4037859f047a0d0c197868b05de0c34189817103ae1dbc0848105071a0ffa21cc43913210bbe15686090bf201bc2cf823d0686037c06186af0b521644224893b117a0bba21cc9b105a22752177c4ab0bc21be406f80c304eb1e0c35740cf80de08f41a182ad065e17fc0a08675087203041ad84c1061a09340c082ef019e28a45598b3116ea2d8c19b86591601033e03782ad065e17fc33a84c10b3e02f421c824d061a12ac0a085750182194c11e83430d26096406784e31a7209d40ba802d0a320a340848e8b1a5e0e6c76a843b0f0e1f542f7427580de34540f580cd04ea1d346978d0d1ce6110452789c489c708f41a182ad00de0cbc2ff8439061a093433a84c10b3e033c03782ad065e17fc33a84c10b3e10e4127824d061a05cc25581410aea08f42f0874b03d605d4146810909c617d2067c2ad065e17fc33a84c1028215d4060806f047a27a45518a99067e033c32cc0c30beb1e2c35742ef80de0ab419785ff0cea13042cf80bd0182127c1778cca830304dc0c0828c893f2acc5ba8b6313b2060c736844885df01bc156832f0bfe19d4260859f05de12ac249848f028208f424f85e18ffa1c543908a4f1362262419c84cf14b2057406184a7853a1e8c357449f8df2039406f841501861e2c20942ef855a0cbc2ff8675098212ac0a08575018201bc11e89e915462a6419f841b019e039406186f30dea1bf435787f70e1a1f3c2cc82ee88ab12f41fe849f08a910965c88041050d0ab62f0823d0dda178421285e1047a29c415682db064e01bc46f8347049a10e42fa8b4f0946125c24e84a7001a15d42d4875a8bc308f459e82ad05b60c9c1a3824d00de17843c0872f0daa0c8c34680a706da1c543a58659093a1acc34e82310b4e185c0958b910516005c1d0465985b60c9c1a3824d1d721dbc09586168bc308f459e82ad05b60c9c1a3824d00de10e42f0823d068e09340378a7f0cb22d3c2bc86b9001a29ca32cc3470d7223942fa443988720a2429186828bc312d423ec2310011112620d80ab01c90ab65cd823d05ce0ab42248b891b8e2e72224c5e104790ab611e806f0ca60ab446e88e115622cbc4eb8a71144e112403a807b00fa0cdc3878dc70e362e3452c84cf018a057408981190cb211f2156c23d1b8e1c145d0873d064601bc19b86b9129217b4539870f0e2a1c642bc870b0e961fd43a181eb055a0bdc0dc81af0e5619f223ec79b08f92e860378a7e973708f46e38b9b173f1cbc5c48b9d8d7a2e325cdc23d1b8e0b9c0378b9b15622cbc4ab89d7144e2e342248337099e1c3c38a871b0df20574072811908422dfc1c08b44973708f41a182e7064e08f403786b9156623944ec89490bda29cc19188b70e2a1c642bc80c30df21d2c3fa800d055a07b407281c5082a106c21083ed16c62d1c34183bf0cfa15742ad8783051e194259ec2e716792a864ea8b2515412e661b78ea6972f14942c746b589a61ad25cac65705492e46143828b03212df6267815696d714a42c746218c421aaa2fac24d0c0617d41b44b4f8d223bda3c1c5a90b5e1412224c32100de1e9c3c18448967b08f43a0c3270e810fb634783ec96732ce411f4a9d812a02dc00c81d7153a2ce611d854d1d6d2c9655780a713a91c06197870087e719d41f980bc8b3f2c844cc80a91531166e2cd859f01ae036c6944b21814e361a11ec2e704791eae4d387ab14492c2638d874f02b608740888197057d2c062bd80ab019d2bee055811a81630a2c05882868fe71fb45c547cd86921f32145c2870a5a0a2a3dbc1110f391eae0648b8b0f561edc1f547e98d7a2aba3f2c0c90fe60faa3dfc2890a5210e23c4c5990fd108f60378789065e1f943df8789047a0cbc33a84c1137a01bc4cc80ab0cd615d406089c5133e276419e8afb13111efe03787bf0f120cbc11e80c10cd619d42ba84c1151e2a6458087e515652c06054806f01822a8c19e89e915f7032406747bf80de29ec0538789065e08f4060866b15aa15d40c187150e9607ac0ba8289060a1efa547c321014e071c2d68a3188f607b2503c0a7038e079a491c0c9052d10de26a8eb10b4a16ac21b4789864e))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc19b8e3b06a22044361880715ca38744ac8add023213346e8815d02621c7467f8759043b06bc1354103833238ec70e83510aa2069440385470cf61cba078c005059a0b4455f89fb1626066406480f106b60d1405240f186a202944ac8b0d0232040a02ac5df00aa03c451a8a71043a2642078c0550bbe03c45468b2f043a26c2078c00500aa03ac07885df000a0d0c1118249059a08f4558895713ae05dc18d826b1a2a30cc61a875d0ebe02f43a58e7303d6079c3d3814d0b8a17040e280f7000637ac18c82910fce03cc753423d8bbe371c11c818584460c7c166824914fe05dc0c2836c8447001458a89ab150a08760538579030103c602a80f10411074e0028199157e09240e94209800a290c51a8a3b14e2292c4c88249038e0c8c1b683350d0a1172078c055048a03c20f1c17710e5078618f868504921b3417c84790eca39cc28586a90bd9074e18f8a7b0a1e05dc0c2c8670e2505860028b1513562afc4fd8a85162e269c3e040f180aa00141ad8333068a03c407d80791c12066455f8a7b133e05dc0538de10c220df207dc8cf158d01e600282cd13562afc4fd8a85162e050c19080c9038e01e2078c551034a151c27d84f10d02183a02ac55500a901be744826c80ab01bc1ad85df000a01540e280f1148628ec53889e31496264436f8101063e0924342814506760a5c25d86cb0fde1d4c34b85b7044503c60e280f1100e03ec0518ae681f707540b881c5000a03ec0b08af31362280c18f80c9052e1c3c26a8e7b0d3a3ac407f86c30ba216ac5938235165905860fa81f103a607142af8199066a1a140b0831f059a311c155847882c3066400289fb01920a5c4888d790de6171407140fb8d0a001455f899f158e27bc18f824902860cdc17c8e731cf603fc36184d515aa2b943b68601012103c600281e30d0a1cf440889a7033201ac4fd898914520c7c0a185a108f101ae34281450192029410e831f049203ea02ac06f06b6078402a82110a4a01ac431810109aa1bbc34e406b8a4a15d4002800d00d61a3474083190baa0822035c00503c61cf40358ea31022066438280c9014a0b346258d710632035400f87e6814b0014045c6b9162d01ae0f1881100d6029202ac5df013a015453889910dbe060413a812e80ab07840458807040602740028185047a028c6be80548147001458a8b2f0dd2289c124816080ab022c403868d000a028c1bd831900aa1f9c078813e84eb1c5437c824b8b8a0382051c08b100e1a3404e85df000a01cc09b803d011e028c74083190baa1f9c079801f01722e642cb824b1362280c06488b6849706644ac824b122622dc2b5424b8a7e060421380910b8a17042ae8e228147128c0518d610dd62e6430a423d8bbe001455f8891133e2b9c563831f059a092409787130e621354367826d0d3a3ac407f86c30ba2152456a8ae5046b180428241858d1a006c3f3820100ca0dea045c09d0202078c04580050e7a20440cc80a51d461c1406489111ae222dc16689aa814b1cf4002801b0fce06142a881a50a8e02920f0c00502da14b43f18013002a004406a87e71d4600140f0868d0632127434e85d10413024430741e1820207840f1cae7171a0cf40bf41e18e7a20440c2c19911560324382406f8bbe00141838333068a0d4408081590aea05fc39e806f0416027411c818189760c942f3812e80df01b43f180410026004475180d50a7a01bc0cc82cd157d05fe57386e9171a162c5134159841e083402387e2820319fc53840d38192289a068c4cf02b9033e047813e8163008400b80b8812b34c467b80d71b1501be693877b1afd01462d383a2800b0b9c11e8dc7047a0d0c156832f0d1601bc002824d030a02c40288ab314e627644a48b750642060c38a874b012a15d40068406812b01bc53982ad065e1a844ec8ab316ea060c38a874b1292127c5b1857b1a6a06e40f5405180de00140678051012a01bc11e82ad065e0d0c126868b06b615d413d800d1d72185c088812b050e05d43f481eb0e8a1c6c35e8a25099e0cfc0ae40b1849a02c4084812b016e365c161814903ae0aea028c2ad000a033c11e832f049a0d0c345835b0cd624ec2fc84971d72185c16081270411001606782ad065e001402884c10d4216142bf86750bf203444728a730a0a01f41c18b4681a30ab4067832f000a014426086750d4217e42bf85850d7a236c35e8a6f0a0a01f41c18b4280a30ab403780bd0b3e01445598a7317162d8c24385570af634cc69a80d30a3a0402028c06f0b3e02f415680c10fd201442ba80d101a613fc1c640d38b22056430485291a6634e468a81bd0cc629ba068c4390b5a1c543a580d103d5014603780bd0b3e1fa411e8343055a0cbc1ad868b0cd624ec24b80511a6a03a419c80d3063208ac2db8d3681a701bc2cf80bd178a1a1c12382771a2a078c0f0819b0e1e1af4371405180de167c05e82ad018210e419085ad0e2a1d2c02881c503ce03460dc827a80a30ab4197868b1d0219ac03980c1063209dc13c82ad0c1217e411e87830ed61abc068822f080229a4028838306f1001615680c100de08f41a1832f000a2acc4728b7513b2252424f818306421304350857f0e2a19d42ba8a690df21d2c2d780df03da030c0e286ae800b033c0378005012b1af45924005855a0cbc0c084c10cea17e43508585047a) (q (ReplayFast.packedGroup 6 0x19f40758002825f0cfc26780e5025e1bcc0cb871b100202920cec33f099e001458a831d0ff61ff43ff86fb0df21c8c0a680e502ba03dc3db4103805601541a0835b05fa0bfc19489570dda001458a8ab102ee040c04b871d0e421d1c37c824b03d5040e19f84cf000a2c545588177018608ec11f81970b32040c0f587450e361fdc0ae83e30d55040e0028b15156205dc2e2857b0b822d84097807d02062d12097c0e503861c5c37b411f805604bc121811e82ff1a3431b80090d3a08ac24e831904aa014433e851f0d0104be015805506820d6c194811f823e1ae46e389d8823f371c0028a7f0116045e0bb85790339040e2138e4107a6000a071cb1705a62e2a052c2c50cc218645bf84cb0d55028e3618b128057028c1228055068200140528b1511be2b9c4eb8a27063a03240158b8d0aee2dfc1ca871d0e421bec37c808d042e2d845b984bd01c601f45a2836f077e1594213858907e900ae19d80c9000a2c5418e85a1099e0fac35e858b0e3a1c843918b890df61d6437c87530ffe023410b802b0d562d845b982f70c3219f42ef80e303660872071c4bd01be038c04e841508421e341b78b44814b01541a080a50d7227642e786d4814b01541a080a3014a09140818577023e056c0bf812f042e027408b80c90aee0d0426a86b30d3a16ac2d286410d86236c3aa8b710a0a0efc25e83750b120ff20bfc70f0e361b0c39a415b8682173a093c22505ea088208fc5cf1065040e02a834101460294408872f048a12ec18f812302fe047c0978217013a269c35c870511ca2e045b18b750192056c26684bd0e3a1fc409382bd070a10540818b4682ff1c3c38d86b90e0a0e545c041278aea160c2c48697056a088a091c12711f21982052c005014a1b0c2e78b12814701541a0800502fe028c58a8ae713ae2ac4513831d028606140e380c906761d143a58b090e36091c0af84890d95028e0518af706820d6c17e81230f02071c3618aa0814729ec2bc80a282b703241ca83eb02be056c5c084c302222dd431e8ec6847306e46b642238bbe19f2091c63700120b04161854d0246069a0c2c177140d05fe02a812986823a7a07dc12709a23b1a078c9ab05a6275202ac0f1132229c40028a4300aa0bec1948357146a082405385790302067413382631b66349c0228a9c81e30154002832906ae04a402a83570652001407889ab1362266416681771bc203ac3e9845e81e30154194817f00aa0d5c17d82ff01f60ca40788dc706520612078c005150a029c0788d270c222a746f08011007a2ce467781bd035e38d4704854707e1074e300868281f70154002832906ae03ec094cb15165e0b340f140fb80aa0d5c00280fb1356267c4d88199059a14fc26d40fb80aa0bec194823906ae088c0948ac7151a118c07d8a03038e248c3874129830a201c70481990252074a111c005044508e6002817f059a088e55f8af11509085e18e84b701fe05420f1cb151562255c0bb8d270c2237820d2c33706e501ae1698b2c80ab01ac538805502031ae43384055834a01ac51d8a4b14e201540698351020221644f18335000a290c124895914ce13b408c871f0eca17ac15441a580d628ec538899109760014521831f149601541678a6f01a60d44080895909da1c7437d87f1079639ec09780f704ca03fc04e869714c215d41d484550cfa1a0c1ba86330ac5034e1ad8345020101ae035805506860d6c12180d31562255c4eb8a271b8e2e342678b2f066e001458a831d059a092435e8b89034a293c3d3814d095603dc228867d0d0639d42eb81e18a8619420d2c005162a05dc38787150e261c6c37c874b0e6205740f582690222171407b82b081a701ac1a1835b048605fc0698dc70309067605388e306d9061653f8177047229fc0c280a706da1a5447140d3800a034a078c0f102ff001457989b1151a118c2bc817711cd03c600282cd01a71ae46e38b16814700140788abe80f3013c26f406b80d62cbc0028b15059a01e41a88b2f15ce0cd4051817e80f31ba457380d309b501ae002806b00f22bcc5468ac708c626c418f81e280f301ac02a824500f10586389873104d104a634a80f080f30d6c199834500f2058471d8c610d2a03c40cc81e109b6382410b83c681e329ec0bb88f480d7015403580f106a226c425d800515e60c7c5638a030e7a04a40ce85e90bc62c9c59689590cfa1a0c5958633072a1c7437d84611cf603dc1d4845306ea158a0cecac7140603240028af3063e363c3618b2d09aa25647588b2b08120e54729871d0b8a102a094c33b019226c425d800515e60c7c1698b2d12b22cac1ca84cd0e3a1bec3f884611cf603dc07f8265164e1a5c1d485c5163e040e03e815681e30d6c1a2873c80d7015408180f10446178c124823d06a201ac346880702520cd40cc84e118920e5c34a8e8109aa38643b6819d0a3a1a0a094cae513de256419b867d15ba1864077c119099a0aa432b815c80d720440cc83350e5e1c1403581c501de15440d285470cf503be34a800d0e5e00146258e19063207fc6eb82671b5a04ac07781290cfa18bc12b423d86b60d14408870503321da2111c005157e06641118351047909d600a8256847b001455f8199066a27ec06480a50d1a201c34a8c4909c238641238bf084472afc26d80c913f5040e02a80f1000a040c55f8249063e) (ReplayFast.packedGroup 6 0xb0405e89bd0892106c0d981bf0587172468886a9044e0aec68f42c186560b8c063812903460b12158c05502ee0cac0e782ad05c61a2c1a38005014e0af42ba800d03d63a043a2874d0e3639cc3f082b1047d0af6195868b0d4224ec33580bd092e03ac2fd85f11d02346c2db87831a39067619582ad05c60d1c00282a1106e26240ce8b210d42031c09487d31be21aa46f785410d01067619581c3106e0ab41718347000a06740f587d30e8a345438d80bd0563025c0638129018604bc0d185af04810a863458055000a029c0ce85750fa6003468a8e81017a0d340808129000613ec2df87831bdd0676350866b017a03ac68a40fd81fa1af45728aaf038e1eaa07ec245000a1ae407e8abf150a26ac58a832b055a168419e817f033a2bca07ec6b9048a015434380fd06560ab40e781ab05da0a841668a8d13622b1c03b8a0285430cac1ad8055000a0ac435084c10fa619d46f085df02ee0a82158c59f017a0df2156c32b05530d0420742a193322a3455181e3849201ba07ec0550d0e00144eb8ab115ce050c18e81c70b420cf407e847903c60b8c597429f8656073a14ac54f1a95040e3fd87510d5618640814291838e0c6c358427b85ee092450181e7158d0866198821884f33a0419888de84970cc418c415f8a521632037c31d00de085a069c021003a035202fc5810b0e0e8202ac24b1b8e017c194800500aa02bc4c88a4314b61b7c18e815e80ab015453786c314e1015602a805f06520bb4069405580aa29c442c827585c6029202ac35900a909b6568833b141909562ed843304ad092e53982550496017c1988243068609ec133c2ed06b5098e5ab80a9139909864d580a91605097e00f80150171097635e8b1284b71754104425594e626440028a43063a278c36f80970e3a1bec1e5805f065202bc125c6b914e1057e054815e847f0c7410b83e8847b132c3104225866202ba0e7c4bf0b95040e17b8247020501be07f806e839300f405c417d89e216ca0a6c197024d017e02f8a3482270214080c4c1029903f6053814301f9031e31d812880bf264402f89e3018e0cfc33840c780be040419589e310c200145218865014e0c846e38a73047a296c1e584b90af6106c38a87130ec21be43a5873b0e620314063844903da07ac1ee83df005e0bdc0e4817d0916073c11f82630225073e07f8225039e298211fc32b064209b42ef8675097e10ec530423d93c60cac2608675047a060c53085fd1b8e09ec539423d8656130433a85df0d4215d40538dc714e6133c0028a4306420d0c38787150e261c6c3fb874b0e62025c0ae81ed0186071417b822504da08f42538a4a847b371c53984cf0e360574088809701860cac13d86a10b0a15fc260867510c617c4094884d0f06068c164422581fe29842fe827a844315d449d41cf897e19d202fc101039e29ec4f480c904462664110805f1565088e0028a8513320c742cf8a9902bf023420d8e6e80bf0d141958005150a130435086750b0a017c38e86fb042e2a8c2fb843680bf0cec064839502be2aa4261805f086d088653d833b000a2a1418e83eb0e3a1bec046821715322a8c26086bd155e17f41958674829b16142fd862a8253130435086750afe161438440fd81fa053203bc0c9014e071c09486f500ee16fc07041cf82020cac0e78989106e267c29f81c703ce27641a2829709aa1bcc758869d15f616ac2d289bd09821a6a0e7c0a7064204041958005039e27ec55f80c9038e079c58b8345052e05fc3a2877c83cf0cec3f241cf83ce28ea089c6bd099e0cfc387871b02ba044c3de81cf0e2a1b6c38787f70d56172429b839d0ab1073e2ce86a9039e13ba089c73f0d46044c16b421d8a8a14120f3c10103ce0cac1a284d51d621a742cc85ab0b4a087403b833b10a21a6c25584c10ec2106c506421d8192214434d84c1097e28342bd8a8e83cf071c05389a703ce1bd438e821d145203241ca80e1170210841c08b46843b071c4d381e70e3a029c190810106560fac10e87e1097e1af433a85fd0fe5087619587150e9607b42ba857b0d42283203bc1c700ee079e05386fb02521214527414d814e0c840a18a4f029a1214130825d0f8a079a07ec31b01f906563be847b0329082625f8612838715d42bd86a1137906ae14f8ac706722ba20cec1c7014e0c840a181ed05421d342408e73149d05fe2ba857b0d422c0a094c32102861bec3a386b1029a097c0f3411f8bb209d207ec70f0e2a066c3a580fc82070b040cb821e81fb0bdc12d81e681f303e407e86a28203029453882ed05c229bc10486b70ce10296015805514e20294431834102020d5c08186b90d8629cc0bf8a6e8207278c5388991146a0db43878a3b0dbe26e40e382968203264451a836d0e1e0d041ad82fd0202278c51a8a3b0dbe0cec0e38b08814b0014521831f13220d04094824314761ae4539857709da1c7437d83cb1cf6085c07b8a6110b218dc004869d0d02150433e84990c022e642b1402b8056015408f8a270206090c3768957014a275a097c227035502960028b15156205dc052812f03d5029635e8b89067e133c0028b15063a1d143a4874d0e361fdc38b8e730dba05740a6811101ee1e7407285c70b7e070c0cb80a4825f1af45c4833f099e001458a8ab102ee16dc2e2857b0b822d840ce86ab0c3204bc03e8b45084e))) (q (q (ReplayFast.packedGroup 6 0x1ee58b8a73156605dc07481cf1bc22dd409c80ff1b4900f6002803d018e022c35e8b151626089400289fb16060ca4130807b157e01fe1a1824304cd01ee19f83eb019210d203ac339047901160648156807b031c19486bd01e602bc01e804513aa2d7c18e808d083602a438a86f901c2030c1f3806f83a20d0c11d835b05c21f6a022c329015e015400281cf055a0bb41ad8333068601d4062831d047e07a40ce870f0e2a1c4c3a786db0e6201ec6d9837d008a1f74076403d818e0ca407980af0d7a090c01e89d516be2b9418e808d067a1c3c38d87ec807b031c121832901e602bc02a81cf05da031401e81ab04f601d418e823f033a1c3c38a87130e9e1b6c398806f00f70b340dc81b3037e0344563406f815e073c0ce81e900dd01d602a899f13621cb44c4406f80aa0c7411f806f0e26177c398866b04d2080c0d7868307de348a01ec329015e090c0e780c505da01541a0803d00ea06e40d981bf00f6073c0628073063a08fc0ce870f0e2a1c4c38d874f0db61cc406889ef067e133c03f815c818b068c11f81e90e1e1c5438d86f901ca106c1368ad107d6283203ac123039e02bc345805503ba001407b8137025603f406e81b300ea07a403dc99f13120cf42c5407580aa073c06e81bf036606e403a807b0d0e079c0a1831d047e1c3c38a87131ce61c6c3a786db0e620344447889315a22b544f78add097210ac19f84cf02ba025c08a86d3018a1a941de816905f2091c47c82be81a3168419e821f024e0bdc06d826f01a2172206ec1a3047e07a43878715198a1be40e180e508362b4201ec2ed0486048c1948341039e02bc34580550d0e00f40e480dd033a26f437f899f138a26244e684e903ce106c259833d08560514267858b0e421c9424681b70db60f342e441e7937a267c29f843509d103760e780af00aa079c68680dd01ae07a46db8d470dfe10246de41e7980a01cc34581fd0402369c0d78dad056e04fa0e4c05500fa0d041768243000a03dc09580fd039207a44cf898909d20cf42c581e70e3a06bc17882f70eb209a20f4c23f01521c3c1368ad110ee28320e4cd0f03921bcc387823f137a14fc08d41c98fee070c56889ef15ba2b2420d833f099e116c69886ab075a16ec69941c38fee1c6c2d0833d07d62874265812f88b61aaa07ec0451ac203f201ec1230d720014097803d0346067611f80ff0339068e4de899f131214fc20d833d16f901be11f806f033b1c3c56a88c5142905fe19e83ea807b335c0988da1007a3434131845b1b7e0b1c16c83af1b72171c6db403d840600f40e48dbb003217142e0808f1b6e0ee46dc412f82461a2c09b812b1746336413c80fd1996098c22d8d010c6218ec47c82bf061a094c087804b0e52084207ec201008a094c08740f380aa04bc5cf40e981d61f4c33540c7800a03f4063825d173e0cac02a80f301d2092416686bd13aa2c94557831d02ee07a45b884bf127619d42ba85df03d61c1c13540f380aa1af44ea8b25155e0c740bb80f30dc62d7c38a857b11ad03ce18e86bd11b60cac1a184c10d4215fc2c286750aea07ac3a2874d0e3639cc0a9818309022dc430385f705c2068c512833f012e057406181110f061e4a068c5df0f1d031e07e8055000a1ae40638a8513562c541a1832b0642029c34581cf02fe2c1c00681830e1e1c5438586f90e961b6c0f681eb038a0bd417b831901a22bcc0798b030892106c0de81af0b921aa40dc82a681e7001457989ab150a0cac0e78b0703061c3c38d868b098219d43f380f3000a27ec0d283bf09d62c32068c0050d722c541958055150a05fc4d580a7039e2c1c0c187150e9607ac37c88a101a206e4072844908422c0c57c83830251034617180050d722c54542832b02fe26ac19080a7039e2c1c0c187150e9607b417a81c503d61b6c37c870f0e360154006868b1142034408882c1017a2c0c224841b037a06bc2e48d230d520aec69d40d1800a03444fd40c781fa031c0e1819c83d30c7407f81610305070e02a868706860cac0e781c313322a345518143063a0924166833901fe085c037870f0e2a1c4c2ef819b0df21b6c398866b0cea071413485750982167c54c82230836030c07281bd0d5e16642e441c386560d0c3458055000a05dc18d8241106e070c4d8800d04920b3413a8b21098204a433a85df04d61d5c3ae871b0e9607a40e283190fce26240d289cd0c7208ca13ac2cd04920cac0e1831b02ee0d0c15e81eb0fa61d24398826b05da177c1f98d1484830c6c02a81770656073c1a18005014e0af42ba81eb0e921d343988e7302a61c9c2558249059a19d42ef826a833b0154097c2ed0055031e07e82750d160154002832b055a073c063899910f22a8c4f4831d01fe085c19f84cf0e1e1c54389871b0df21b6c398815d02220b042cf80bd1532106c072812f037206cc0df819d0aea1f4c00682c2833b0cac345893b0cd6125c2ef80eb04de1974688412f842e1c5439d82ad06560b8c3458bc7025e15d43e983dd1a2a10ec0d7806f0cba348a097c66b1a6a17ec2f885b70f0634da063c32b055a0b8c1a3805502ee0674158883713120cfc26782c51642031c094812f03461a042a0855b048226cc061807d0842055a162c4cf067e015419581c3001a20dc156868b068e001415e81eb0fa61d143a687470e361b743e4815d0222) (ReplayFast.packedGroup 6 0x25fc4a0891711fe242c03382cb059a0b4c4a6897b00ae0ab40314057899e0cfc00f8917103625040348243125205dc02b832b039e25ac10b870f0e2a1c6c3a5815d02220b044b2857b015a07aa02bc01f00ad01a6267833f003e09144998123065216844b986b912fa073c4b582170e1e1c6c3fb812f02b9019e00f897f00ce025c03583430d7225f4195835b05da01a2035c01f129a245c499806b03320bb42b68e08812f019c00f834105c20d6c195806280cf007c4bf890b11fe245c4a08067129a092404b8243125205dc35c897d00d20cac18e81cf12d603fc0b08216812f007c4a0894d12fe0cfc47f831d02861a1c48b89330b4211e40e286b912fa01a4345801f12fe253448b8933128216840cc8245065223fc17681cf12d615b407f8e1b1b5a31243fc823706a20c62033c01f11fe245c40d894112fe019c121892902ee1ae44be832b01d20b8435e897b039e25ac07f8da702560b044b280bd015a3452033c341003e242c47f897f048a24cc19485a105c21ae44be80691266133c19f831d0286245c40c881d024625cc0e7896b01fe085c38787130df6019c38d87f70e62040c0e581cd012e057435582690196045430f861d02f605e436b40a59a8a15046c840998d8625f2035c01f12fe007c034c6bd12f5019e19e86870e1e1bec081819a80c725fc02bc6b912f901561248290808719bc3368d8c807b1f8c0c985290cd500ae09e852a803f00f40318055008600ac194834506b60bb406e813d05c200143468dc709aa201c34e852b003e00c41f3855719e6035c3328d2b1c92015c0fb8158803f089400f864b01461ec418c809903f200443f1866a80c700f41a2806300d2019c01e84d50d66010c0158329068a0d6c17080551b8e201c09e8063082200c41f385571c1a1b0c3744069807a0d143cf8043007a0d14015832906b604f4170806300aa00f41a28dc709aa201c359852b0a92159c18784f50702193a033c523061d018e021803d068a00ac194826680bf191c08f819280870d64021401f803e006c06a4043808600ac01e805f03f607fc0028345014a24ec335848f097e14b46b9869c80bf00f41a2879f007a0d140158055014a090c021800500be018c03385490a35019e01e8345100e0374194868d00ce1acc2cc80df00d212fc03580ed0b4a0f9c07985571c2e39642f2871080d70b340354069865224ec2c0813880cf123c2698ec90ce9018e01e802b048601541a2805f00860ca405280dd000a1a3406984d50d6616642a485a50272125c03480df00c619ac2c381f51d560c62031c4bf044a08fc387864b0186015400285df0d3208440e280990036004408780630efe0b3414b8ac680c70154403800501de019c03140df95e62c4c3738abe80d3267c4d886e713a9019e11f80ff0e1e0a5c56a4063931227ec50181e31429017e01e804300560ca405280050c8201a402f84f30ade24ec104866a80bf00f4015834500aa0ca405286450d1a04e424b8e8100c6017c3354063807a0d1402a802b0652029434686450086090c11280dd00c6019c09c84bf0956001407980f10d32045c02a800501fa01cc09882bf061a084404e80df0de61bd437d8153047e0bc44fd8297157d04e649d869b0aea003474040f3807a1a3407683e70aae37ac70b8c7f035e3a0434d8cf91d7a12fc09b8e4d01de10f456a80c9142901a63ef803c80cf0894194834501a6192c033805f0421019e1868067057d018e02a8005034e0064008806300d202e407980fd022f0f9c16989fb01922afa07ec285037e08e2079c0f307ce155c69980d719f103ce6b48d8d037a0a12077cdad1b7206c46d340ed9ae235a40d88d8c81c714b4282404386b2010a057c4d5080a1aca021c02b065200f41a280050d1a029405780d1008607fc0f88193127619ac00a84970be2095c18c4043807a0d143cf802b065200f41a28055014a034412180af100e1a34316804306f63a04048803c808700f4316802b0652015405280d1044a010a068c5870bf619aa021c329068a1a34068809102e23a04021821081a302c404840af82b600f2015c03d068a00ac195800500aa03a406880af06b604f417680dd0a56371c40340dd868a0cac187851f0a3a19aa068c03d068a00ac19580af018f0b841ad40af815e00f2062cdeb0b7637ba057cdc70489028e2ec825681170cdc077402b80aa001401582ed0116028c58a408b80aa00f41a2808b13ae2ac4513831d1b8e2b9c0c281c701920a5c3a2408b80aa00ac176878105da015408b86d480f7050c0a2898880ef181416a403d807a28a45398005162e276418e80f3065601dc1128b630836023405487150df21cdc07080c301922ba40e8824306860f841ad823b0b5e0b2c17682e1032e3adc5c580190022155c05c8457038101de01e800514e603cc19580e913b228a403b808b01c601ea045c03d13b20014079832b01d201dc1a18b1714e62acc0bb8949039e0af45ba857511c6060a03dc005162e29cc5598177065603a44a489d900f62e2c2ab808b017a1ebc689408b82ee0cac18e84c10d4219d42ba85df03d61d143a4874d0e361c5c3988e73038209ac0a98197048e0bcc12484811662057417081111b2d01ee1a18005162e29cc55981770656276417682a100f501de0028b1714e62acc0bb8a2915d209144d38c3100ed)) (q (ReplayFast.packedGroup 6 0x47462980710b6a327c3b98c68823b06a464c806d1942199c0208c87023a06a464c850d010e04d43dc8e9704662f2c0fe8c68826b07440db813b1755047608e818b03523264333850d010e0c542528311094205b460487a51d2e1ee42da81d1193e06dc6348bab082207f40328ebf026a1ed208ec1a9193214e40b3850d06ba021c34884a50d1e0c5c24d849502da0a540738505194630242a585cd0f4a0ae464f406d835232646438691094a1a3c18b849b092a1a2c0b6852d0de2065414a8505181214cc11d8ca318a631f40da865f0015010664381a91932087c345806d1796047464e83d7040a32840208a5f0af228ca127c1bf036a31a45d5878518a50476348868b0239081664383d70d2a177c64384950d161284226843b16a501b60d48c9900da170464e41918b6a327a020c52d032208140208c7d037e2eaa120c1fd017908fe348868b0a5207fc2ca415f82be327211ec6910d16057a119c035046508b6296822c847709fc483861481cf012c0734239990a06fc5d9422d8d1e1a2c37889070c19087e252849507ee01b41fa416b892a12840b540878722087c0798086844706a46364179894a125402d817907f5087e1d281a90472322c24d816d092a1a4425283170a5e0a54658819518ae0e441a98ecd00f2087c1118cac843f096413f821e8447096425085df095209f410fc2231901021e11c8ba9072206a45d7839f175608042a58bb7019a14bc0d48baf062a0c0c043822d043e083a11cc39903520e441cd80f3175d06a60b6852303510656348868f032908de2de8c74846b199c5f742218ba6074210ec5bb18e906a6348868f043904b602381fd1af500a6100852f0d22129418b849b092a05b414a854b0052330c2da800e805308042a58029196a31742848059074a06a2014c52f06c616d42de8221193a3bd4096873917a23a1401483a504e108ce1eb8d408447196c313422198a6313c0438c5a84131a443458208843f1a4434585b5176608260ff8b6a84031a44347816d0a5e14120fdc51108760f3c1b241dd8f221c6410a41d18a7215620d5c3450d3905e60fe80cc805b06ac33986770aba148c28e81d1005a05e40e681dd12ee18d44c286c112f90776237897c835719cc33b855d0a4614740e8802d02f210840ee8635003e074403e86730a461474290802d039a11bc26b81ab08a6069c07b8b0f13a2054438a86f901ca02740548b5b097a27d20eec1fb003e19cc33b855d0a4614740e8802d02f2108403e81cd040207745d18cf7174a10a4239846f16f600ec5c341dd8cee1574291851d005a19cc0e88179003e07ec0e6847303ba2dea100c1cd08e611bc5bd8b87034e18f458e82cd166d07ee360801e82f307340fd81e302f22a4457e81771bc20b345918637168a1b045a641fb839a257430c8b45136a28243608b4d0c6e18d45918b41066e04640d2871d0e421c7c37d87530eca294c5488243159a03240cc84dc83d30cec06484c902ad07762908673026e114a0bcc32702f20d6a0dcc1b919ca33ec0d68cec837307740dc81b31bbd07766f681af1c3100b633986770a46157428e852103a200b40e8851d0a4619dc33981dd03c6090c0f386c70d721a542db85c5126625fc31b894d0aa2066471484051c61079e363801e83bb15e4363801f1251076e20e842312a500b6329802d03b614ec3638056805b00b46fb8e050d8e0e6c01781dc805b06e40168e4f1cb60e6c36381dc83b7339467d81ad19da076c31e87da83bb10ec23f41d18a4615740ee81d083c70ca422541dd83ba1b1c53081a700ad07760ee86c714a1077635c847308d629cc31a8a6683a319cc28e855d039a2954538846f14d618d40e7c6c114f10736195866a8397093416e82d482d312c40b481c98d9224020b4c4b1095a23ec14f816882a30c740a8418f831a063c00884f11d6d070e16f84b481a30cc4068419f8b521daa06cc0d9033d070610986e4837b195431441ab88de11cc5b641a785d61ea207ac10501e9068e67881af1c15067626384c9098a288a0cbc0c909cd06562a9850483272b642348ae0830b28842348a1882f70a3c1c74179860a0bec144411f82da047a0b4c4af0962240a09cc4b10ec104be1a981fd07f1047e0b8820c823b14a42ca41178aea000207ac43301e904564c784771325044e089847108ea284a089ca1708d2287a081c10308e211d45b74103970a11a45bc40f5849e03d2009c0130022035207ec32d07a903ce0328041011d03c607880fd01e606c40de893e81fb03c40df81b5127d03ce66f81b71bad03c607880f3035a06e449f40f39c2e06bc67c40f19bd637740d98ce281bf037c7048e0d037e339a06fc0df19e606d467740df836e06cc71a40d792b625b423b895481a70cd428540cb842e3be40d240998be608d204bc0ad0af6238c10a406b823a1354035857f0d9d01ae094811305f61a72034c0ad0af6065202bc0571b8e135435985a50b56007c48b893312820d1434e86190d66166447f8069129a0b3412483350332142c3b187670df61d4c10f81c712520ca448582491036022c10b897312d62564031806a80d3007c40d85770f9a25cc4bd8069065201ac031846d12d501ae04c897a80d3007c48b897b0aae2504122892902ee1b0c4be832b01d203746f24067892e08840064063897e181c33a4057803e) (ReplayFast.packedGroup 6 0x64470440bf9c7a06446e74055804600cc1a08345116a096417d80550ca60ba40fc88b30d7622b202ac341068a080445a4023804600cc1a286b90d8e2392011c03300460d0c4228843108e0d0442480551081008e019834306820d1401188a7110622d444d886b00ab05bc0b6819902ee3752011c0330686007401080d5028a0d04199802300aa079410080bf02fe207c35f881a817f0924343871d052202fa02ac02300660d0c00e802101aa0d0400b80b703ca0154438880f021e20ba0f2c017004202dc437880d105a043e06487c680ab1a1c0a280330666092402a871d02fe2084404829f03d6204a02ac03306820ccc02a8291053e0792011c0330686008400b802310da225c443880b040a0a7c444810f105602dc05381fa840b0d0c44a86bf11210156459887f00aa2292100c8af0d7e22b20f5c249028a0c6c34381c70522066c38e870f02fe085c40141e580660d0c1a2888310de210c43688751052085c387871b02fe202205fc87b0d7e21e2019c0bf00661a340f581e511b61adc47241eb806602fc345868d11e223a435f88de83cb1b1435d88ec817f0bb405f41af8d76218a05fc03306060d6a019c01702e200740b98021035e0cac18c8001006615d435080be835f06bc0b8801d02e60d5410341af840a06bc0f5816f02da080406c857503ca08241db83b907f215e42bd88c08413005c00e808e840f0c640f28032840308240f541e5802e008405b41af83d608041aa8205002e008410481e5016e06ba0f2c16f02da079410341af82de05b46908cc9035e344a104c57910d108060b8817304020c620f5c0011d0207ac193816f02da20141aa80d9101a082400b801d02da202404781770772000c26c881a841320141aa816d02de140427b858f0371081e66e8de1036637520f5c00103d63a02102c87f0d8e21e20f5c50109ee163c00b8021016e05bc0b68d2d1bce383c1aa8e37035a07aa100c017003a008405b8032822f05c40b98329023e045c18c40b1802e008405b8225016107ee07f8d0a83f305cc0b688af0fd6227a0f5c857014e209a0edc4930ae5047630587d6817302ac054899c80331f6c08e40118032004405c41d18b620f820e1c13b0d3906f6321863f0a0906a626481968347029c5188a52832b07e4103831883230a7414c8e1282fb373c14d8dc482f7005c3e84179803e206a0b5c4d50ed9059e33a848f092e1a74740808482bf0cc410c80d11d321604282413b8a92120c74c40e38ade038a09ac3450d6904c60168562825b05dc0f54087868a021a08ec343048615a206cc77501b206b452040e78346000a06dc35901e1036670481b11c69022e0bb8d1280d30c84034408786560d6a03cc32700f1020e20b81da80f30ba41ad404586760112038c34512b101b6260870080bb0924167861b0115016e12682db06820afa02cc60506e1013e1a481c2808318543414035898219d2017c4f109f21642014ce41037638ca007c56f02fa1632005c029001e002c0d48c98801700a4007800b040200bc2a58c9e805f003c0148c69001e00a4005805b0b6a3272014c00b00f214bc347868b005e1bc413f80350ca6183402780290081013e005802f006a01e413f83b3008100d600583a7005e002c03c80870d161a341a9860500690106337866d190100d65a18b4b0d762d22017c00b005e14bc0738495094211440278446805f002c017804f0a5e111a017c00b00f20c0c18882d4801f003c00583ab01e500a60b58566801f1714005800f0352088c02d8ca6801f00a420a800b001e00ba014c029044600a4017c00b0402152c11b40298b8a002c297816d00b62ecc64281a9032a329c0df8028801f05e41bf800b0a5e013c24a84a10781002e00785c50015003e0d4800f0016105410f80870d221a3c0b680350262323c653802f07a22f440238041196a152c282852d1972017462d8539036e0164638812d03fa2fe40c680db01061b847428e970f761e943348c1104fa321202ec131008232d4038877318e1010609881a900da329a01ac00f00e606a40058415077606a4007800b082a087c04384a5149a00d411f8ca7036e316c47c855300e21dcc117817a806b06a4007816d18da31c40db8529032a3112007c1a90016105410f800f008200d411e8bb2806b04c401a8bd10016105410f824118e100d6036811d026205b43478691196a152c282852d197210ec032800b010e1a3401a85b318e21044109877317f2316c02e80d88263002c20a821f04790476348868f02da323c648852901c7152c282406d8b7a002a020c00f0016105410f8ca7047e31b2007c00b010e1a44347816d001e01040368c8b1952152c282852d195a07ec3c38703026204dc09e8c23181a3204132862280db170c00540418016170c5d7400f8b72002e020800b0352003c03685b7195101b62028040801f01042e0800b8352002c653820918d9002e202821d0412323c65a853500da2ecc017800f191e021c0718cb90de208b460886530015038e76a85d30469003e104806d176600bc04386910d1e05b411c81b718b6154c3ed83e501c60a4c1598c271972003c22d81bc80db0ebc07940418d221a2c10f815f035232640c8811d18fa06a464c806d1942199c0208c870a1a021c348868d0a96093c2d98c6903fa08c45e58c53044208ca08ec1a91932)))) (q (q (ReplayFast.packedGroup 6 0x371c0708007044a050c0ab8201035e1b242648b5900aa2b7a0abc6c9139d0386003832b00fe050c003820b038606740c682250402055c02a80e08417001c0e8c0d103a108160c8817883a30d140d341af8d92287a0bcc6c90d822e120abc6c116b903863608ae281ab1b2456f40b1816219f204fc0d1010902462c385810045001e1028b7f035e08145bf8143000e371c2118aab15c2024409c89d0812303245104063863a054a012c41901a9001e1028b7f0652001c1a1824304ce05e2003c20516fe050c07089d10962108c4698ae10d822e1c1a28a21099203240d480bf0676055c38e809f000e1bec3648b8314d601f45a08063161e054410b80251df9018e26a80910d3a00b42c4860300c503861028b7f0286108c5ad8a2104162b8410486c1161e2e1c4e880a9028a1c5437c81d101c1082e264842300aa2742104c24305ce1d020e8c0c303a1070e36089d2824f066409381c30b3218641e442079df2294a102c1e7028502ae10280ab0152265a102ca97014e26ea100c4230ee107ee3608a6c829b1bcc37a82970df60bc404640f98d1e08a2012c02501f1016e0a6805a81a7092406941dd8d822ab20d7c6c1170d06363608a2282f71b1c5c341798d922e0a0a1c973031a05ec4bc834502f225dc0a180d1034f13540484143924e25cc0a1818d8d9225d20a1c17b12f2050c47e817b12f205e44bb806900d6258a0b0c21501fe09240bb82cd02c105ee360897282f31b1c4b940918d3a18b4048416d85d6149a0a1cdc71261012e0c680eb009504ee195826680c706241b5402582da0d140d38179004a050c0bd80a109f613fc031813b0415069e3ef816d840e050c0d3817a80c70cac031402582f61b240bd84d909e613c40a1816d09620d741af81790656018c4648025039a15d42c3858510fa077445f402582da05ec25885df004a0834451417982f61b240a1817b0d8e23aa0a1c20502f206bc479868502da05ec258814306c20d7c1768825040222141b681fb0e1d08060b6817b0962050c1b0835f03d62154100889c835f05e40bd820502da0d841af86bb0da2087c38e871905da06bc529888103d6214c0d4889883f708243694179840a05b40bd84b106560a7c10e87150e261c6439d8795043e23340bc88c309821c0433a88a90bbe07ea0bcc16d02f6105c0bc8824843f05b40bd84b102860d841af8687098e123210ec29f040a05ec10e86c111990876102816d02f6085c10388a902820ba438085ff0982230c10a888501a21604234867d04322362104c4c910a9081e360817a840b01c40bd86c7040e0814427821d02da136440b8dc700d6223402a88ba840f05ec363821d02da1364234821f053e081c1048dc700d6222c02a88b8843f232c0b5c2ed068a13540b5809103a61a720eec1dd07b108760bd84c5099201c442742198c7218bc0114213877e0e4a106c1fb0f2e1c6410b41fb82da0d741b080ff0885026e25e809a82db05b40bd41bd884e0ec20b6c1bd10761afc362847508e220fc41e883102da20d20dec1fb107a0a7c4188469106a01c40de420b8416234423a88c6841711c423488c88413205c2348814840f213c234884a840b01c446a420189921ccc0d441fb8d8e20e20dec6c1107d06be41186bb1049019e25f8066834f1b24477419189aa019a0bdc01f103905e61ae835f015212e41ed409b877e1b642168149028e0e2c04d802106ee113a0b8c3271ab105be002897c80ab02a402a819682db12fc05b415f898e132450d4059868a0cac2608058825304a45a386c7169904a636086b91689005e00b812880b3005c02c4067802e019a05bc017016d04ee00b819081c7005c07140a1802e0282091c0170379047e00b813a821f005c0af4063802e018a035c01700d5026600b809880a3005c0284091802e0242085c0170a25041e00b81a6810b005c04240cd802e06ba058c0170569026e00b8106804b005c5344023802e1412010c025002f005c058810a802f026c0118329002e047c2ba800d0042033200bc10f002e2012087c09b02e205b40118329041a15d40008021021d042e04d817102da1e6401140cd8246239435c88de813705e404d80cd0245026e066816f02da0d641ab802102f207ec1bd809b02f6042a0fdc6c710d1048e36386c111e1033600b880506ae1a2c091404b819a012c2294129865604a20fcc4c10c49074e01681d2805300a400140fb8c7a03ea0cac00b032907ae194855483cb160c15741c3866a13720d7c34706d104be0ff812e80ef0bac03b41a7869215920c8c4d3037a1a720bfc6c9132505ce3608a64822f1b0453b40b789a6019e195834500b3070c3594027834e033402c402182e205cc346834506310076345824a802f1a2c00b801d00420cc405b8e81022e05e4121822500ce009c211885f1082209c06ac0a9017d02de1a880b101a9008600b8021016e1a2c19580d506a205e4740806702fe1b046e3886a82ff091406a417d89920a020a2c31d0119048e1a880671d0100ae01580d881ab05c40b6832b0416008a05fc1a900ab032428b403385ca048a011c0330046035417d817302da0ba41448287025617fc02a834502de02fc33980d9021f21ac0d7886881ab0154011803306820d1417d84fd0a0605cc0b6864d01aa0b9c52340d582de0b9c05fc0bf01aa05f46e540d58546) (q (ReplayFast.packedGroup 6 0x60c4df40b38d82241202fc6c100bd02be6e3803c814b1b040bd40758e461ffc03a40a391f60854492409b865a1a342ff814101a216040b3409383ae024a01fc6c9141d00ee01f803a81331b0411b40658d820192033c6c100cd0256360892c81270d1c6ac408f8d82277a01fc6a70d7e00fa041c6c9134101fe36086c715dd01f636486c115d901ce3648b0480df1b244f540678d922ada032c1e71571018603489ec80bf1b244ee404d8d922cd2024c6c91635011e3638b68808b1b1c3648ab4808702e448280ad125900c61a081708033000407040118642068a005c55703810006008800100260004008800b0031004603880010032134c00840198702000400c807100020e0406b4019844211cc10f40138d921b044c1401180ce0802005c29f02ad000600082430652002c063801880170004121832900dd00061c0800100620184008822500160ca42b3801b018e004c48a80df0a560b9c28a838b087d00c61c0803100e600440008225001600f40ce84c9019201145f38415008500c60088001044a002c194801b007a159c063819d0ada03240184043865204f41ad8345016900461c08001044a002c008810f0252067401e841f00fa07a2008c4d10016159c00082250d1a0d142bb8eb1026a026c00d801100c2102409780da8023002c0008225033a00f406484c9003615dc09a856706b2011c03980450086107c00840478d1a026c07880af025d0006000885b00161b24211803f09921b045768b6700aa277201fc6c1145900f6364803e801f1a2c19481ff03e2003c49d866b0632062c0c3825a80771b24516400f8d1607fc0f8800f007900062088000806f1b24008c6c71691003e0e7866a8003000400587b3014a0ca426883450d3a1eb4335804c80030ca400880c70ada003c00880010016010409e838101b10006005800f0ff21f2c6c98011000215b426883290082037c173834f0266119c1c4822e801f0044194834506b604f417388f9080a13441a2869d0c7e1a3400083290702166c041838b013a097c7208257063207dc6ae80e70092003c1cc8e3e80530d0407c401180160ca40238d930ff200dc0fe820300221dcc02680411d3219ac25f861305ce00a201bc0470ff2364c01d800b06520f1401b81ff009a3a6433584bf0c2603d40c3838b004100de00580471b261fe401d8329042200dc02083590051011e268803b00160d1434e85a50246011c12f804d0aee0d143468329016e192424b8d74808f0ca402f818b031200f4023405f865208442c380478016013201dc1d5007607c40f98046809b067436486c713b62bac0128b64808f002c1ac804700530e0421480830051008e3648022808f0d640058423070210a402380730d9227940f48a3c808f025408a866f13ca28f40128a5c80831b2408b403f8d8e2baa01dc56d0aee053a019c6c90d8e1b045c740298ace076a011c6c716ed006e36486c714e9000600087b10aea058a007ca39017e2782005c32900fe0bb4007800a802b26dc23989ca80170054005832905da0d6c18386810d061ddc31c85ff0122056200ac3810652002c176835b06160c2400a8415085200ec011832906b60c1c03886810eee18e4105820f013a04a4239823b0d8202fc50d40158652002c176835b060e005401186810d061ddc31c820b03c6083c0ac80470de202cc07a81250042019409f40158652002c17682a900e2020c2b68023021e037c07980288017002c1ac832906a200cc00780d10d16038c3408683023e08642ff849703aa028c1c08015003604840a380ce8073086404c867c801f017c1c0800e80170e0400583590047017c007c6390261002e1c083590d0218f42b686390d0601c4194800b085a181404c869103aa026c2148083021e076c0ff81fd1d9a1bc41a883c3089e125c007400b86b21a0431e856d0c7201c4020800b00c2087401180b50b461a442d940238eee1a0407980c50c7a15b431c80710ca611641c58405009a119404780bb03ca00fc0118507012603b46d18ddd1bb20e6401c40ed836a36ac6b68e03043637d2049c165037606b46928d771c4237246d88093070d03163bb86810c72082c079863d0ada01c4076813701de0e2c20280bb047206c406242399c2e170470c41b18362395c726821b843610f411d400b8d060ca4005821d843a11cc11c404186b21a0431e856d00e210a40418041021e03cc0edc00303b606ec0d68e2283b739440d88e1480831a0c194810f001703c41b3800b03e214b41a88041039f09dc18c410f8d8e073a071c0d10d021ddc31c82190122043c0ea81da8033104400c40b58136168c6c987f900ca353407180b5011d051e0a38e9c80831ddc020423b95b21aec56d423994ae1aec52a42378d8e2cda11ac6c70d822dea02fc67d0d02147c02f423384321a0202fc68107020e242b1400f801e364c02f85b2845f10c412a86470045028e10c80a30c8d08b61c4822c823b12fc08e422d81220502114c02d0d05036607980d884471b0450840b5816a0fe2110c6c112e1087e360895e843b1b1c531420b8b12160c011400f8b66003c105420d8ab61574011420b83aa0842092c125041504d62be85510269082e090802084031b1c3648980835f1b24486419d8d8e1b24515418d8d821b1c51741578d821b1c4c240c78682031a070c0e102f2) (ReplayFast.packedGroup 6 0x2e468a8357037e0714014820d1a3100ae00e815700660bb401181eb00ca294c38a86f90e1e1c6c053818d005602640d28007070204a420f81ef021d00ae00e8023005600c611a847302520e0423480a4805700740ab803305da07ac0328a530e2a1d2c05380fb014a11bc09480430aea04b40874023803a063426484b102ae01fc0cb871d0df605145298063042e011c032809d046a006423782130251007600e802b03a200ac00e8329023600dc00e82430032008c03881e7006211a40b58a631652036c56c403782b60072015cdc7003a00ac1958245023500ae6e3802303ce00740388007005600c60b58184805701c40b580f308d22b640738aa480470074011832900e2050c08d824303a21b1c00e890f126e246c06d815b12a1008e6e386c7003a01c40a18023053e056c0158469121100ae14f8071028600ac23488fa805700ac49280cb124100ae01581a501961c7437d806b014500ae497806900d6252a011c0710286243c481815b02d62544065896e803b371c01b80310032008c112801d035e0494097803f04920b3436489f1141e0cd40cc81450e1e1c2c069845b0549007601b83450062201c01180dd044a0064262800100a601bc01e84d50fbe16ac34e864f0ba217640e6801d032a07d4015406f8d92051c4a780db123100de018803705c207aa01bc0310046000401b811d022500de01180310032089400080370d92047404984c508d22b5c02a8b50807b1b240bf8a3d00aa297201bc0310032008c364811d08d225b2018cdc7006e049401b803100461b242118083017e064426080ec806f371c0188023032212fc260803700de1b244f88a1701ae283a01bc4b1006e1b2407680630e1e1c6c0d48ad708e6045a01bc0370156108c05f80d4806f1324046846908e22b5a018c1c9004606446e384c10d9224d4495806912cd008e100819d015e00646e3803d035202a438e86fb040209642588145042e11bc2388023006e00c43638b64815f0674022c045015e08040a4c1a901920cec3908753055636ba046c1971df202320a3c92f00ba24d2046c31d011a039c10b8a9481a70b34069413f8d9227f2026c6c1009904f63608994826b1b0458840d9863a02b42bd80d882671b1c3608b1c82631b244d6412f8d922812092c6c91315048e3638a4482431b1c4ff40db859a0cec06d411f8d8228fa08ec331019f12fc067402185ba008205cc3210171015620d805480a70c04029401184b2004208dc34504cd00c61b7815100c603dc04e811b07521494018411b87522e64217860e81f30cac00b81010d4215fc2ad823281e7272423489d081af100c23d80d681db28dc42e40318d123a9a016c701092e123c03681410bfe1a2c33e8683005a0224359802f0b2213fc2b880310ca1039e103839481c72a9c2348aac812703cc07389ce809f11f40274021849a06840108149012502de14184e48147028c4b040a98d8e03e204fc6c90d8e2cca030c34b00a208ac1f64043877e06f201fc6c913c9004600c8079002200fc02184c9082e01844cb8055028501860be8142808701e40088007008626ec54b80b7028215d40708142808701b42608204807f0c9c0a18007130e00644f3806901c21e845054011802201e401f8001013e1b0420b8061008602fa04fc34500e20004364809f015201a4495409f839205f44cd40618d8224b40348904807f004403c803f013e067201fc03f007603143608061131900fe038800100de1b24034898a802300fc0088078808f1b0402340b58d821b245b340118002004405a80ef01da038a077c6c112d103b626481970e3a1bec52986c1153d038e36089c0816b0044000807101c6047405a870f0e3606a43648966816b1b2405a40118002132408d801102ae065c032871d0df6294c047c6c7011d004619380ed01de01b435081c70022017a08dc4d300b2038e038800106761324100804510b6065c06481c70f1100fe01f807101c6088a01fc03f0076134c02c819c81c701b404fc071031902160718b7908e62d2a03cc079013e2af404286c715860a7c2348aba813f021403c80710d822b12042c0790d922b0203cc11b00f2027c360808515de0a7c0628adb08d22b8a04fc69300fd021604282eb00fe050438085ff00da00bc24784931b32027c3608938813f108c04f80c3082610a40408682813f12c4360876114f9021636089a280f31b1c08d807905d602141a28071032604340b681a680f3046c1a2824500f102162ff870101360504068848f060a160404f80850cf6150434f411b807a03043648ad708d211cc56f811787022b2a08ac6c90d8e2c62024c6c10091041636089ae81f31b244ed40f588d20062079c46908e2271a077c4c10e02004a076c4c1044a1c0403340118aea004203bc32d00ed039e23884751385038e23b8475167d03860e3801080ef0bac302807703961a0c33e825103c1037e301822881b709240cc81a502322e5206cc12d08f6054a063c0c701b206d40df8cec81b338b40d98d02818f395467d81b71c31014e24b849d018e014a06bc3211161033e33a8e990a4a041a063c11f0d3902c62ff82e501610086082810900410316222822c813f12442c080910d32027c2ee40bb88f604b203ac075034902e60568a49042902a606480a9029a046a05bc6c916b102d64b38b511536))) (q (q (ReplayFast.packedGroup 6 0xd0c05b81c5044e076400480ad005a011c5cb806d007a04dc00a80dd01e1011e09b81b8808b0c443458691190a2e5c144404380321ae46e38014808325640278143034a00c201dc243004a15d401d857900320cac350402180421f0a01fc6bd00290026190815503d900161ac80030486001407587d907a61f4c00f803f018e08c40c781cd00321b0c35c801b0012005201fc025007615e400c832b03f10046350802d012e008a002c0051b8e005401f86b9002100fe0028dc7002a090c01281750046025c016806d007b1af400d403b805a15ec0124039800a004401bc6c30035000600080568067000403d403180022532017c001126500b60008964805700044b540298002242a013c0011281009600089288047000447f401f8002245a00dc00112f50066000897c802b00044bf4011800205ba002c0010009003e000800508da25ea003c001003e24ca001c01f0003000400a8003000e030400780190d8211a450d400f80020054007806d0006006c21181410e02124c24785ff05d2001c017868301121de4360898d13da04e406180808007000400a800f028201b40018209005e17fc17480230025000e0008015001e001c00d800300f2004403680c108d21b044e5802516a9006e0008015001e0ba400d8209005a005400782e900360004104806d028200bc2ff80238d060e043bc401b80020054003801101821b04234897080270ba4016400f800e005400080c1001e05e41c086c10109003e00380150002030422c86c10205001e0008015064e0d1402982e7010e001c1a282e7013601c40164007800e192400787df021614c405040079b8e005400082e7048a021a000c015000e004c019800100ee006c00c4007802a004c0198027046a11cc09480230702001a011c015002600cc013801b88d208d2009c01300460672009c015003a00a40008007002a000c10082e7041201e40d480c900361c8438f87530eca004c04f824d064e1f7c0838599051604ac02d4029808a008e00a801d85d20d1426a81a701be06aa00ac01d002a000c3608a00803b008c038801d053e005400189f708d227e2011c015000604fa00ec0150006048200ac015003211a4011801d00520a7c00186c11615008e00a801d03a200a200ac029003a0a7c00180150d822c2c2348473026a0e0457f40159b8e008c001807903521c7437d80150006041452986c115150056011800300f206a438e86fb003a00a414f8071002a2a0c52989a8802b108c03c802b00d60052015c469150100a600180491b8e008c00e84c9000601e4014822500e6015409840298046000c03c81a90e3a1bec0148a53026100a600186c9150d008e00e80030d82251c01580030d82251c36489430046074448f402380061b044a386c9128623dc034806b127900760018133022a008c194801d0486046a00ec00302660454091801d00e2001c03c81a901921c8438f87530eca004c0ad80030051008e00181330056000c099802302920072015cdc700f100a63638af48047000c3638a88803b000c3638944802b03240be81391349004e08c81268007007400a802900be0bb40f580030d822672001c0290046007402f832b04b2005417681eb01d20a7c015813d002605dc0188423000610a400e84690702070a018c023003a00a402f8017053e00ac2348389038500a6011801500520bb414f81eb006200f400e86c108e62a4c1c080e2806300a417681eb006e00c423986c109620074234803901b2295c1c081fa80732cec1c08b5c806300a417681eb00460a7c01b84b1007e0364018403780460a7c176801d002e00dc01e84690072077201bc02306561a842ba8017053e004c00e80a714a61c543a5812d006211a41c481fa806300740b940298962008c1958013003a010401480b5028a1c3c38d80d900ce00640f582e1009a069401d4029803a1a84112857500ce029c05d8a52802b004c011801d0052017c14f802b002a1b044d1898d138205f423480191339005601486c10046007402f829f00560bb400a846901f2070a015c01d0d82272a014c01300460074014829f006200dc01586c1008603d44f64043842e1c3c38d81a901ea29f2015c01d02be00ac01f81450e1e1c6c0cb86c1143500fe00e86c116a900de00e80370d8227cc0348a10806f294c387871b03521b04258801d15a6036408f4031804600a414f82ed0656007411280170d4204042bf8037007a11a40ee8219006100f600e86c1154d00de011832b0d4215d4014829f05da004c070802b08d211cc00e86c1159e03e4571402b803a1b0456d40298026008c195801d00fa00a405a81450e1e1c6c0d4803a8053007435082250aea03840334013803a004c17680b302d200a40f58037005603bc36080d9123900e631c80318a8a1a02014c01d0046004c059829f005200c407a8037803a0252018c01d0046004c14f8029005603bc36080d7127100ae011801d00260a7c014801708d20e240a14029803a0882011c01d011e0c740ab803305da0634264802303d60194529870f0e3600ac0238593017a00a404c81a5066e001c0ae84d10222067c1c48031046a058408740318072074c7634029803a00c400e803305da008c0ab81eb00ca00ac2c9819f008e106452987150df2029c12c80fb014a11bc094810f009605dc0458bbf01ca) (ReplayFast.packedGroup 4 0xbc139800a801f00342bb8015000a00f2006c005003600fc0a18005001a009c00880c1001e00aa008c0050022006a006c143000a006c00680118d860062006c005003611b4015802900ba00c419580ce801301a4009400580220054006802d0052008c0028009003201a401280d10b4200040a080c50b02050c05880750061002600886b9002900160088015005e00141a1813b0011004e6e3802e801b0034008c01d00010036000801500da002635c8018800f00fc00d40058006001c006832b0d1600241218025003e0d6400280230642004c010802702ee0b4c04b8011003600b414f8017020215fc01a802b09f603342ef80ff042e091c2064013803e00c416682d1004e006c2ff814100261a0c1c0814a801b010c00340098002007c01d800d06b20014004828d006617fc304860b00560c9c01e8015001e0184356814280670d64002832700120a1c123828d0bbe1f0c018803b0486009400c8685064600a40118033066e12ec0c086970fde1c6c0cd81a503be050c6f685251d061ae43568014801303dc004801900460d0c014856100721ae438780150e360102004c009021a04241938359048619ac0158023004a19d401a8e8b005a02f40568d39087634ba004c023021a00ac25b8327048600141ac803b008a03dc00f800d004a)) (q (ReplayFast.packedGroup 1 0x1c2698059005a0004004802480030014006800f0002001c1a284d30d3a18fc321885b0b320064029868b0062006c3248091061e014407e801f039a) (ReplayFast.packedGroup 0 0x6000400280368003003400280230032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26369 : (runProg 6 (evenMask 217) (s26369,get4 s26369 0) p26369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h96 h99 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s26369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3911 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1135,(R Z5246 u79 79),Z1135,Z1135⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6182,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2986,Z7544,Z2986,Z2986⟩⟩,⟨⟨(R Z163 u12 12),Z4363,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1349,Z5436,Z1349,Z1349⟩,⟨(R u45 Z2297 45),Z6512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R Z481 u12 12),(R (R Z4765 u72 72) u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1487 93),Z5618,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2517 113),Z6837,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3413⟩,⟨⟨Z906,(R Z4901 u72 72),Z906,Z906⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5856 u112 112),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2769,(R Z7108 u24 24),Z2769,Z2769⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4042 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1171 u24 24),(R Z5301 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u56 Z2049 56),Z6270,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3018,Z7591,Z3018,Z3018⟩⟩,⟨⟨Z255,(R Z4450 u112 112),Z255,Z255⟩,⟨Z1375,Z5488,Z1375,Z1375⟩,⟨(R u109 Z2323 109),Z6620,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z542 76),(R Z4801 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1508 29),Z5669,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),(R Z6959 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3464⟩,⟨⟨Z979,(R Z5112 u78 78),Z979,Z979⟩,⟨(R u44 Z1836 44),(R Z5982 u24 24),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2796 56),Z7177,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4190 u79 79) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,(R Z5345 u84 84),Z1200,Z1200⟩,⟨Z2156,Z6394,Z2156,Z2156⟩,⟨Z3038,(R Z7661 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4614,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1408,Z5518,Z1408,Z1408⟩,⟨(R u109 Z2363 109),Z6684,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z618,(R (R Z4833 u72 72) u112 112),Z618,Z618⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5777,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2602 113),Z7039,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3512⟩,⟨⟨(R Z1011 u24 24),(R Z5164 u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 Z1905 109),Z6052,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7285,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4293 u84 84) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R (R Z5398 u84 84) u112 112),Z1321,Z1321⟩,⟨(R u99 Z2232 99),(R Z6449 u24 24),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u44 Z3062 44),Z7810,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4703 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u96 (R u76 Z1445 76) 96),Z5575,(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u49 Z2493 49),Z6798,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3352⟩,⟨⟨Z750,(R Z4869 u72 72),Z750,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5809 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2676 u84 84) u120 120),Z7064,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3572⟩,⟨⟨Z1102,(R (R Z5198 u79 79) u84 84),Z1102,Z1102⟩,⟨Z1950,Z6118,Z1950,Z1950⟩,⟨Z2952,(R Z7501 u24 24),Z2952,Z2952⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3990 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1140,(R Z5275 u79 79),Z1140,Z1140⟩,⟨(R u103 Z2013 103),Z6204,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2990,(R Z7567 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R Z167 u12 12),Z4394,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u45 Z2304 45),Z6546,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u76 Z499 76),(R (R Z4777 u72 72) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1491 93),Z5635,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z6895,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3422⟩,⟨⟨Z927,(R (R (R Z5068 u78 78) u79 79) u112 112),Z927,Z927⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5866 u112 112),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2779,(R Z7116 u24 24),Z2779,Z2779⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4130 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1177,(R (R Z5306 u79 79) u112 112),Z1177,Z1177⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6282,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3023,Z7609,Z3023,Z3023⟩⟩,⟨⟨Z262,Z4467,Z262,Z262⟩,⟨Z1383,(R Z5494 u112 112),Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z6660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z564 u79 79),(R (R Z4808 u72 72) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5691,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2555 113),(R Z6974 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3489⟩,⟨⟨(R Z986 u84 84),(R Z5121 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u99 Z1847 99),Z5992,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u103 Z2829 103),Z7207,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4206 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z5354 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,⟨Z3045,(R Z7675 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z308,Z4663,Z308,Z308⟩,⟨Z1412,(R Z5546 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2386 45),(R Z6719 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4839 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5786,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),Z7045,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3530⟩,⟨⟨(R u29 Z1051 29),(R Z5176 u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1928,Z6062,Z1928,Z1928⟩,⟨(R u56 (R Z2863 u24 24) 56),Z7326,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4306 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1328,(R Z5405 u84 84),Z1328,Z1328⟩,⟨(R u44 Z2243 44),(R Z6464 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3067⟩,⟨⟨(R u1 Z408 1),Z4722,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1452 96),(R Z5580 u112 112),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u49 Z2497 49),Z6807,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4875 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,⟨(R (R Z2680 u84 84) u120 120),Z7084,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3581⟩,⟨⟨(R Z1117 u24 24),(R (R Z5217 u79 79) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1963,Z6126,Z1963,Z1963⟩,⟨Z2965,Z7514,Z2965,Z2965⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R Z5284 u79 79),Z1146,Z1146⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6216,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2995,(R Z7574 u24 24),Z2995,Z2995⟩⟩,⟨⟨Z194,(R Z4402 u112 112),Z194,Z194⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z512,(R (R Z4785 u72 72) u84 84),Z512,Z512⟩,⟨(R u93 Z1495 93),Z5642,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2527 49),Z6946,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3452⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5083 u78 78) u84 84) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,Z5935,Z1818,Z1818⟩,⟨(R Z2783 u120 120),Z7126,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4163 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,(R Z5317 u84 84),Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R Z6355 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3029,Z7627,Z3029,Z3029⟩⟩,⟨⟨Z270,Z4503,Z270,Z270⟩,⟨Z1394,(R Z5501 u112 112),Z1394,Z1394⟩,⟨(R u45 Z2333 45),Z6668,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4820 u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),(R Z5701 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2574,Z6984,Z2574,Z2574⟩,Z3498⟩,⟨⟨Z993,(R (R Z5133 u78 78) u112 112),Z993,Z993⟩,⟨(R u99 Z1854 99),Z6010,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u103 Z2833 103),Z7221,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3767⟩⟩,⟨⟨⟨Z87,(R (R Z4234 u79 79) u112 112),Z87,Z87⟩,⟨(R u93 Z1287 93),(R (R Z5377 u84 84) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),Z6418,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,Z7706,Z3051,Z3051⟩⟩,⟨⟨(R u103 Z342 103),Z4683,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1422,(R Z5554 u112 112),Z1422,Z1422⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6736 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3323⟩,⟨⟨(R Z694 u16 16),(R Z4847 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5799,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2616 113),Z7051,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3538⟩,⟨⟨(R u93 Z1070 93),(R Z5181 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z6084,Z1937,Z1937⟩,⟨(R u113 Z2921 113),Z7350,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3833⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4322,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1335,(R (R Z5410 u84 84) u112 112),Z1335,Z1335⟩,⟨(R u44 Z2248 44),(R Z6476 u24 24),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u65 Z446 65),Z4730,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z5591,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R Z6821 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3386⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4888 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R Z5844 u112 112),Z1750,Z1750⟩,⟨(R u113 Z2714 113),Z7096,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3587⟩,⟨⟨Z1122,(R Z5232 u79 79),Z1122,Z1122⟩,⟨Z1969,Z6140,Z1969,Z1969⟩,⟨Z2973,Z7520,Z2973,Z2973⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4029 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1165,(R Z5296 u79 79),Z1165,Z1165⟩,⟨Z2045,Z6242,Z2045,Z2045⟩,⟨Z2999,Z7583,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z232 65),Z4415,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R Z5476 u112 112),Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z6608,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3201⟩,⟨⟨Z531,(R (R Z4796 u72 72) u84 84),Z531,Z531⟩,⟨(R u93 Z1499 93),Z5650,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z6953,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3458⟩,⟨⟨Z941,(R (R Z5097 u78 78) u112 112),Z941,Z941⟩,⟨(R u44 Z1832 44),Z5966,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2787,Z7150,Z2787,Z2787⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4171 u78 78) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,(R Z5330 u84 84),Z1191,Z1191⟩,⟨(R u44 Z2138 44),Z6370,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3033,(R Z7639 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4595,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1401,Z5508,Z1401,Z1401⟩,⟨(R u45 Z2338 45),Z6680,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4825 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1566 29),Z5754,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),Z6989,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3505⟩,⟨⟨Z1003,(R Z5158 u78 78),Z1003,Z1003⟩,⟨Z1863,Z6018,Z1863,Z1863⟩,⟨(R u56 Z2843 56),Z7242,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4258 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5383 u84 84),Z1307,Z1307⟩,⟨Z2189,Z6430,Z2189,Z2189⟩,⟨(R u64 Z3057 64),Z7720,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z357,Z4691,Z357,Z357⟩,⟨(R (R Z1439 u12 12) u32 32),Z5570,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6768,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3328⟩,⟨⟨Z742,(R (R Z4863 u72 72) u112 112),Z742,Z742⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5804,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2652,Z7057,Z2652,Z2652⟩,Z3564⟩,⟨⟨(R u93 Z1083 93),(R (R Z5186 u78 78) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,Z6104,Z1945,Z1945⟩,⟨(R u113 Z2934 113),Z7491,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3849⟩⟩,⟨⟨⟨Z151,(R Z4350 u112 112),Z151,Z151⟩,⟨Z1343,(R Z5417 u84 84),Z1343,Z1343⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6486 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3093⟩,⟨⟨Z465,(R (R Z4758 u72 72) u78 78),Z465,Z465⟩,⟨(R u29 Z1483 29),(R Z5612 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3395⟩,⟨⟨Z897,(R Z4893 u72 72),Z897,Z897⟩,⟨(R Z1759 u97 97),Z5851,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u56 Z2749 56),Z7102,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3594⟩,⟨⟨Z1128,(R Z5241 u79 79),Z1128,Z1128⟩,⟨Z1973,Z6152,Z1973,Z1973⟩,⟨Z2979,Z7540,Z2979,Z2979⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3978 u72 72) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,(R (R Z5253 u79 79) u112 112),Z1137,Z1137⟩,⟨(R u103 (R u99 Z2008 99) 103),(R Z6186 u24 24),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2987,Z7553,Z2987,Z2987⟩⟩,⟨⟨Z164,Z4366,Z164,Z164⟩,⟨Z1352,Z5437,Z1352,Z1352⟩,⟨(R u45 Z2299 45),Z6514,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z483 u12 12),(R (R Z4766 u72 72) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R Z5620 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3417⟩,⟨⟨Z907,(R Z4902 u72 72),Z907,Z907⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5860,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2770,(R Z7110 u24 24),Z2770,Z2770⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4043 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1172 u24 24),(R Z5302 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2050 56),Z6272,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3020,Z7606,Z3020,Z3020⟩⟩,⟨⟨Z257,Z4459,Z257,Z257⟩,⟨Z1380,(R Z5489 u112 112),Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z6624,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 Z546 76),(R Z4803 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),Z5670,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),Z6960,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩,⟨⟨Z980,(R Z5114 u78 78),Z980,Z980⟩,⟨Z1837,Z5986,Z1837,Z1837⟩,⟨(R Z2813 u39 39),Z7202,(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4194 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1229 96),(R (R Z5347 u84 84) u112 112),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2161,(R Z6402 u24 24),Z2161,Z2161⟩,⟨Z3042,(R Z7663 u24 24),Z3042,Z3042⟩⟩,⟨⟨Z300,Z4619,Z300,Z300⟩,⟨Z1409,Z5519,Z1409,Z1409⟩,⟨Z2382,Z6696,Z2382,Z2382⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4835 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5780 u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2603 113),Z7040,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3524⟩,⟨⟨(R Z1012 u24 24),(R Z5172 u78 78),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6054 u24 24),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2852 56),Z7312,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4294 u84 84) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,(R Z5401 u84 84),Z1322,Z1322⟩,⟨(R u99 Z2233 99),(R Z6450 u24 24),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u64 Z3063 64),Z7835,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4705 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u96 Z1446 96),Z5576,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u49 Z2494 49),Z6800,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3353⟩,⟨⟨Z830,(R Z4870 u72 72),Z830,Z830⟩,⟨Z1712,(R Z5810 u112 112),Z1712,Z1712⟩,⟨(R (R Z2677 u84 84) u120 120),Z7065,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3574⟩,⟨⟨Z1113,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1113,Z1113⟩,⟨Z1957,Z6120,Z1957,Z1957⟩,⟨Z2959,(R Z7504 u24 24),Z2959,Z2959⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3994 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1142,(R Z5279 u79 79),Z1142,Z1142⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6210,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2991,(R Z7570 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z176 76),Z4395,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1356,Z5442,Z1356,Z1356⟩,⟨(R u45 Z2306 45),Z6548,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4779 u72 72) u79 79) u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),Z5637,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),(R Z6905 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩,⟨⟨Z928,(R (R Z5070 u78 78) u79 79),Z928,Z928⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5867 u112 112),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2780,Z7120,Z2780,Z2780⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4134 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1178,(R Z5310 u79 79),Z1178,Z1178⟩,⟨(R u45 Z2084 45),Z6286,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3024,Z7610,Z3024,Z3024⟩⟩,⟨⟨Z263,Z4475,Z263,Z263⟩,⟨Z1386,Z5497,Z1386,Z1386⟩,⟨Z2329,Z6662,Z2329,Z2329⟩,Z3237⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4810 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5693 u112 112),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2556 113),(R Z6976 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3493⟩,⟨⟨Z988,(R (R Z5122 u78 78) u112 112),Z988,Z988⟩,⟨(R u99 Z1848 99),Z6000,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u103 Z2830 103),Z7209,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4227 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1260 29),(R (R Z5358 u84 84) u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2182,Z6408,Z2182,Z2182⟩,⟨Z3046,(R Z7680 u24 24),Z3046,Z3046⟩⟩,⟨⟨Z317,Z4667,Z317,Z317⟩,⟨Z1413,Z5548,Z1413,Z1413⟩,⟨(R u45 Z2394 45),Z6720,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3317⟩,⟨⟨Z688,(R Z4840 u72 72),Z688,Z688⟩,⟨(R u93 Z1594 93),Z5787,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7048,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3531⟩,⟨⟨(R u29 Z1056 29),(R Z5177 u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,Z6072,Z1931,Z1931⟩,⟨Z2893,(R Z7332 u24 24),Z2893,Z2893⟩,Z3829⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4310 u84 84),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1329,(R Z5406 u84 84),Z1329,Z1329⟩,⟨(R u44 Z2244 44),(R Z6470 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u1 Z415 1),Z4723,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1455 76),Z5584,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2499 49),Z6812,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4884 u72 72) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R Z5838 u112 112),Z1736,Z1736⟩,⟨Z2681,Z7087,Z2681,Z2681⟩,Z3582⟩,⟨⟨(R Z1118 u24 24),(R Z5219 u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨Z2967,Z7516,Z2967,Z2967⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4022 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z5292 u79 79),Z1148,Z1148⟩,⟨(R u103 Z2027 103),Z6222,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2996,(R Z7576 u24 24),Z2996,Z2996⟩⟩,⟨⟨(R u1 Z195 1),(R Z4403 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6558,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨Z524,(R (R Z4789 u72 72) u84 84),Z524,Z524⟩,⟨(R u93 Z1496 93),(R Z5644 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2528 49),(R Z6947 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3454⟩,⟨⟨(R Z933 u84 84),(R (R Z5085 u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1829 44),Z5954,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2784 u120 120),Z7129,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4165 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R Z5318 u84 84),Z1182,Z1182⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3030,(R Z7635 u24 24),Z3030,Z3030⟩⟩,⟨⟨Z283,Z4506,Z283,Z283⟩,⟨Z1395,(R Z5502 u112 112),Z1395,Z1395⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4821 u72 72) u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1553,Z5705,Z1553,Z1553⟩,⟨Z2575,Z6986,Z2575,Z2575⟩,Z3500⟩,⟨⟨Z997,(R (R Z5152 u78 78) u112 112),Z997,Z997⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R Z2835 u120 120),(R Z7227 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨Z88,(R Z4247 u79 79),Z88,Z88⟩,⟨(R u93 Z1292 93),(R Z5379 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),Z6420,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3052,Z7709,Z3052,Z3052⟩⟩,⟨⟨(R u103 Z345 103),Z4685,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1428,Z5558,Z1428,Z1428⟩,⟨(R u109 Z2420 109),Z6737,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3325⟩,⟨⟨(R Z695 u16 16),(R Z4859 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1643 96),Z5800,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7054,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3540⟩,⟨⟨(R u93 Z1076 93),(R Z5182 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1939,Z6090,Z1939,Z1939⟩,⟨(R u113 Z2927 113),Z7390,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3843⟩⟩,⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨Z1337,(R (R Z5411 u84 84) u112 112),Z1337,Z1337⟩,⟨(R u44 Z2253 44),(R Z6478 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3080⟩,⟨⟨(R u65 Z452 65),Z4731,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1473 29),(R Z5593 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),(R Z6823 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4889 u72 72) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z5845 u112 112),Z1753,Z1753⟩,⟨Z2731,Z7097,Z2731,Z2731⟩,Z3589⟩,⟨⟨Z1124,(R Z5234 u79 79),Z1124,Z1124⟩,⟨Z1970,Z6146,Z1970,Z1970⟩,⟨Z2975,Z7523,Z2975,Z2975⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4030 u72 72) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z5297 u79 79),Z1167,Z1167⟩,⟨(R u56 Z2046 56),(R Z6246 u24 24),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3009,Z7584,Z3009,Z3009⟩⟩,⟨⟨Z244,Z4418,Z244,Z244⟩,⟨Z1369,Z5478,Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z6610,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3202⟩,⟨⟨(R Z534 u12 12),(R (R Z4797 u72 72) u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1505 29),Z5651,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),Z6954,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3460⟩,⟨⟨Z957,(R Z5099 u78 78),Z957,Z957⟩,⟨(R u44 Z1833 44),Z5974,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2791 56),Z7161,(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4179 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1195,(R (R Z5335 u84 84) u112 112),Z1195,Z1195⟩,⟨(R u44 Z2150 44),Z6372,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3034,(R Z7640 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R Z296 u72 72),Z4599,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1404,Z5514,Z1404,Z1404⟩,⟨(R u45 Z2339 45),Z6681,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u76 Z605 76),(R Z4828 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1567 29),Z5760,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),Z6990,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3506⟩,⟨⟨Z1004,(R Z5159 u78 78),Z1004,Z1004⟩,⟨(R Z1870 u108 108),Z6022,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7243,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4266 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1309,(R (R Z5385 u84 84) u112 112),Z1309,Z1309⟩,⟨(R u44 Z2199 44),Z6432,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u64 Z3059 64),Z7724,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z360,(R Z4698 u112 112),Z360,Z360⟩,⟨(R u96 Z1440 96),Z5571,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u49 Z2490 49),Z6793,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3335⟩,⟨⟨(R Z745 u16 16),(R Z4865 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5805,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2662,Z7058,Z2662,Z2662⟩,Z3566⟩,⟨⟨Z1091,(R Z5190 u78 78),Z1091,Z1091⟩,⟨Z1946,Z6106,Z1946,Z1946⟩,⟨(R u113 Z2939 113),Z7493,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3850⟩⟩,⟨⟨⟨Z153,Z4358,Z153,Z153⟩,⟨Z1344,(R Z5426 u112 112),Z1344,Z1344⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6494,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R Z3100 u128 128)⟩,⟨⟨Z466,(R (R Z4761 u72 72) u78 78),Z466,Z466⟩,⟨(R u93 Z1484 93),Z5614,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),Z6834,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3397⟩,⟨⟨Z898,(R (R Z4895 u72 72) u112 112),Z898,Z898⟩,⟨(R Z1761 u97 97),Z5852,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u56 Z2750 56),Z7103,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3595⟩,⟨⟨Z1132,(R (R Z5242 u79 79) u112 112),Z1132,Z1132⟩,⟨Z1974,Z6158,Z1974,Z1974⟩,⟨Z2983,Z7541,Z2983,Z2983⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3986 u72 72) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1138,(R Z5255 u79 79),Z1138,Z1138⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6190,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2988,Z7558,Z2988,Z2988⟩⟩,⟨⟨(R Z165 u12 12),Z4367,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1353,(R Z5438 u112 112),Z1353,Z1353⟩,⟨(R u45 Z2300 45),Z6516,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z488 76),(R (R Z4767 u72 72) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1489 93),Z5622,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6876,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3418⟩,⟨⟨Z908,(R Z4903 u72 72),Z908,Z908⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5861,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2777,(R Z7112 u24 24),Z2777,Z2777⟩,Z3633⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4047 u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1173 u24 24),(R (R Z5304 u79 79) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2052 u39 39),Z6274,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3021,Z7607,Z3021,Z3021⟩⟩,⟨⟨Z258,Z4462,Z258,Z258⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z6654,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3209⟩,⟨⟨(R u76 Z547 76),(R Z4806 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1510 29),(R Z5675 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),Z6965,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3467⟩,⟨⟨(R Z984 u84 84),(R Z5118 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1838 44),Z5988,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2827 103),(R Z7203 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4198 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5350 u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2171,(R Z6404 u24 24),Z2171,Z2171⟩,⟨Z3043,(R Z7665 u24 24),Z3043,Z3043⟩⟩,⟨⟨Z302,Z4649,Z302,Z302⟩,⟨Z1410,Z5520,Z1410,Z1410⟩,⟨(R u45 Z2383 45),Z6715,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4836 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5781 u112 112),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7041 u24 24),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3527⟩,⟨⟨Z1042,(R (R Z5173 u78 78) u112 112),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6057,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7320 u24 24),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4295 u84 84) u112 112),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1323,(R Z5402 u84 84),Z1323,Z1323⟩,⟨(R u99 Z2235 99),(R Z6454 u24 24),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z7844,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4706 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u76 Z1449 76),(R Z5578 u112 112),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2495 49),Z6801,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4871 u72 72) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5814,Z1733,Z1733⟩,⟨(R Z2678 u84 84),Z7066,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3575⟩,⟨⟨Z1114,(R (R Z5205 u79 79) u84 84),Z1114,Z1114⟩,⟨Z1961,(R Z6122 u24 24),Z1961,Z1961⟩,⟨Z2962,(R Z7506 u24 24),Z2962,Z2962⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3998 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1143,(R (R Z5280 u79 79) u112 112),Z1143,Z1143⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6212,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2993,(R Z7572 u24 24),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z182 76),Z4399,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1357,(R Z5449 u112 112),Z1357,Z1357⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z501 76),(R (R Z4781 u72 72) u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),(R Z5638 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z6906,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3430⟩,⟨⟨(R Z930 u84 84),(R (R Z5072 u78 78) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5868 u112 112),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R Z2781 u120 120),Z7122,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4138 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1179,(R Z5311 u79 79),Z1179,Z1179⟩,⟨(R u109 Z2110 109),Z6350,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3026,Z7618,Z3026,Z3026⟩⟩,⟨⟨Z267,(R Z4494 u112 112),Z267,Z267⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨(R u45 Z2330 45),Z6664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u76 Z593 76),(R Z4812 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),(R Z5699 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),(R Z6977 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3495⟩,⟨⟨Z991,(R Z5124 u78 78),Z991,Z991⟩,⟨(R u99 Z1850 99),Z6006,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2831,Z7216,Z2831,Z2831⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4229 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),(R Z5373 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z6410,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3047,Z7691,Z3047,Z3047⟩⟩,⟨⟨(R Z322 u39 39),Z4671,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1415,Z5549,Z1415,Z1415⟩,⟨(R u45 Z2395 45),Z6729,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨(R Z692 u16 16),(R (R Z4844 u72 72) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 Z1637 96),Z5788,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u113 Z2614 113),Z7049,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3533⟩,⟨⟨(R u29 Z1057 29),(R (R Z5178 u78 78) u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1934,Z6078,Z1934,Z1934⟩,⟨(R u49 Z2895 49),(R Z7335 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,(R Z5407 u84 84),Z1330,Z1330⟩,⟨(R u44 Z2245 44),(R Z6472 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨(R u65 Z434 65),Z4726,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u76 Z1458 76) 96),Z5585,(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u49 Z2502 49),Z6813,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z5841,Z1737,Z1737⟩,⟨(R u49 Z2682 49),Z7089,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩,⟨⟨(R Z1119 u24 24),(R Z5221 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1967,Z6132,Z1967,Z1967⟩,⟨Z2970,Z7517,Z2970,Z2970⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4023 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R (R Z5293 u79 79) u112 112),Z1160,Z1160⟩,⟨Z2030,Z6226,Z2030,Z2030⟩,⟨Z2997,Z7580,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z221 65),Z4410,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,Z5474,Z1362,Z1362⟩,⟨(R u109 Z2316 109),Z6562,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3169 64)⟩,⟨⟨Z525,(R (R Z4790 u72 72) u84 84),Z525,Z525⟩,⟨(R u93 Z1497 93),(R Z5645 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2529 49),Z6948,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3455⟩,⟨⟨Z934,(R (R Z5087 u78 78) u84 84),Z934,Z934⟩,⟨Z1830,Z5958,Z1830,Z1830⟩,⟨Z2785,Z7146,Z2785,Z2785⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4167 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,(R (R Z5322 u84 84) u112 112),Z1184,Z1184⟩,⟨(R Z2133 u97 97),Z6360,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3031,(R Z7637 u24 24),Z3031,Z3031⟩⟩,⟨⟨Z292,Z4510,Z292,Z292⟩,⟨Z1396,Z5506,Z1396,Z1396⟩,⟨(R u45 Z2335 45),Z6676,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨(R u76 Z599 76),(R Z4823 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1564 29),Z5706,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),Z6987,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3501⟩,⟨⟨Z998,(R Z5155 u78 78),Z998,Z998⟩,⟨Z1857,Z6014,Z1857,Z1857⟩,⟨(R u56 Z2841 56),(R Z7230 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4251 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),(R Z5380 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z6426,Z2187,Z2187⟩,⟨(R u44 Z3055 44),Z7718,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4687,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1437 u12 12),(R Z5567 u112 112),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6742,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3326⟩,⟨⟨Z696,(R Z4861 u72 72),Z696,Z696⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5801,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2628,Z7055,Z2628,Z2628⟩,Z3542⟩,⟨⟨(R u93 Z1077 93),(R (R Z5184 u78 78) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z6094,Z1940,Z1940⟩,⟨(R u113 Z2928 113),(R Z7489 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3847⟩⟩,⟨⟨⟨Z147,Z4342,Z147,Z147⟩,⟨Z1341,(R Z5415 u84 84),Z1341,Z1341⟩,⟨(R u44 Z2254 44),(R Z6480 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3082⟩,⟨⟨Z455,(R (R (R Z4751 u72 72) u78 78) u79 79),Z455,Z455⟩,⟨(R u29 Z1474 29),Z5596,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),(R Z6825 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3393⟩,⟨⟨Z883,(R Z4891 u72 72),Z883,Z883⟩,⟨Z1755,(R Z5846 u112 112),Z1755,Z1755⟩,⟨Z2734,Z7099,Z2734,Z2734⟩,Z3591⟩,⟨⟨Z1125,(R Z5235 u79 79),Z1125,Z1125⟩,⟨Z1971,Z6148,Z1971,Z1971⟩,⟨Z2976,Z7525,Z2976,Z2976⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4031 u72 72) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R (R Z5298 u79 79) u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u56 Z2047 56),Z6250,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3011,Z7585,Z3011,Z3011⟩⟩,⟨⟨Z247,Z4419,Z247,Z247⟩,⟨Z1370,Z5479,Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z6612,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z536 u12 12),(R (R Z4798 u72 72) u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),Z5652,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),Z6955,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨Z959,(R Z5101 u78 78),Z959,Z959⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R u56 Z2792 56),Z7165,(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4183 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,(R Z5337 u84 84),Z1196,Z1196⟩,⟨(R u44 Z2151 44),Z6378,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3035,(R Z7641 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4602 u112 112),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1406,Z5515,Z1406,Z1406⟩,⟨(R u109 Z2360 109),Z6682,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4829 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1568 29),Z5771,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z7029,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3508⟩,⟨⟨Z1005,(R (R Z5160 u78 78) u112 112),Z1005,Z1005⟩,⟨(R u45 Z1879 45),Z6034,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2846 56),Z7244,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4274 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1310,(R Z5387 u84 84),Z1310,Z1310⟩,⟨(R u99 Z2229 99),Z6436,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u44 Z3060 44),Z7725,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z366,(R Z4701 u112 112),Z366,Z366⟩,⟨(R u76 Z1442 76),(R Z5572 u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2491 49),(R Z6794 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3337⟩,⟨⟨(R Z747 u16 16),(R Z4866 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5806,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,Z7060,Z2668,Z2668⟩,Z3568⟩,⟨⟨Z1095,(R Z5191 u78 78),Z1095,Z1095⟩,⟨Z1947,Z6108,Z1947,Z1947⟩,⟨Z2942,Z7495,Z2942,Z2942⟩,Z3852⟩⟩,⟨⟨⟨Z160,Z4359,Z160,Z160⟩,⟨Z1347,Z5430,Z1347,Z1347⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6504,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z476,(R (R Z4762 u72 72) u78 78),Z476,Z476⟩,⟨(R u93 Z1485 93),Z5615,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),Z6835,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3399⟩,⟨⟨Z901,(R (R Z4896 u72 72) u112 112),Z901,Z901⟩,⟨(R Z1762 u97 97),(R Z5854 u112 112),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2759,Z7105,Z2759,Z2759⟩,Z3596⟩,⟨⟨Z1133,(R Z5244 u79 79),Z1133,Z1133⟩,⟨Z1975,Z6170,Z1975,Z1975⟩,⟨Z2984,Z7542,Z2984,Z2984⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3987 u72 72) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1139,(R (R Z5272 u79 79) u112 112),Z1139,Z1139⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6194,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2989,Z7559,Z2989,Z2989⟩⟩,⟨⟨(R Z166 u12 12),Z4370,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1354,Z5440,Z1354,Z1354⟩,⟨(R u45 Z2303 45),Z6540,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u76 Z489 76),(R (R Z4774 u72 72) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1490 93),(R Z5633 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,(R Z6889 u24 24),Z2522,Z2522⟩,Z3420⟩,⟨⟨Z926,(R (R Z5067 u78 78) u79 79),Z926,Z926⟩,⟨(R u99 Z1800 99),Z5862,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2778,(R Z7114 u24 24),Z2778,Z2778⟩,Z3637⟩⟩,⟨⟨⟨Z35,(R (R Z4126 u78 78) u84 84),Z35,Z35⟩,⟨Z1175,(R (R Z5305 u79 79) u112 112),Z1175,Z1175⟩,⟨(R u103 Z2057 103),Z6276,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3022,Z7608,Z3022,Z3022⟩⟩,⟨⟨Z261,Z4466,Z261,Z261⟩,⟨Z1382,Z5493,Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨(R u76 Z548 76),(R Z4807 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5688 u112 112),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2554 113),(R Z6971 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3488⟩,⟨⟨(R Z985 u84 84),(R Z5120 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u99 Z1845 99),Z5990,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2828,Z7204,Z2828,Z2828⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4202 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R Z5353 u84 84),Z1254,Z1254⟩,⟨Z2179,Z6405,Z2179,Z2179⟩,⟨Z3044,(R Z7674 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z305,Z4651,Z305,Z305⟩,⟨Z1411,(R Z5527 u112 112),Z1411,Z1411⟩,⟨(R u45 Z2385 45),Z6718,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4837 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5782 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z7042,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528⟩,⟨⟨(R u29 Z1044 29),(R Z5175 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7324,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4302 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R (R Z5403 u84 84) u112 112),Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R Z6462 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3066 44),Z7846,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z406,(R Z4707 u112 112),Z406,Z406⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z5579 u112 112),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u49 Z2496 49),(R Z6806 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4873 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z5815,Z1734,Z1734⟩,⟨(R (R Z2679 u84 84) u120 120),Z7082,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3577⟩,⟨⟨(R Z1116 u24 24),(R Z5216 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1962,(R Z6124 u24 24),Z1962,Z1962⟩,⟨Z2963,(R Z7507 u24 24),Z2963,Z2963⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,(R Z5282 u79 79),Z1145,Z1145⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6214,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2994,(R Z7573 u24 24),Z2994,Z2994⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4401 u112 112),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1358,(R Z5468 u112 112),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z4782 u72 72) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1494 93),Z5641,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),Z6921,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3451⟩,⟨⟨(R Z931 u84 84),(R (R Z5078 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5872,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2782 u120 120),Z7125,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4142 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1180,(R Z5312 u79 79),Z1180,Z1180⟩,⟨(R u109 Z2115 109),(R Z6354 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3028,Z7625,Z3028,Z3028⟩⟩,⟨⟨Z268,Z4502,Z268,Z268⟩,⟨Z1391,(R Z5500 u112 112),Z1391,Z1391⟩,⟨(R u45 Z2332 45),Z6666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u76 Z594 76),(R Z4814 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1533 93),(R Z5700 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),Z6982,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3496⟩,⟨⟨Z992,(R Z5126 u78 78),Z992,Z992⟩,⟨(R u99 Z1851 99),Z6008,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u103 Z2832 103),Z7219,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4231 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R Z5375 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z6412,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3049,Z7692,Z3049,Z3049⟩⟩,⟨⟨(R Z323 u39 39),(R Z4674 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1417,Z5550,Z1417,Z1417⟩,⟨(R u45 Z2398 45),Z6734,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3320⟩,⟨⟨(R Z693 u16 16),(R Z4846 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5797 u112 112),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7050,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3536⟩,⟨⟨Z1065,(R Z5180 u78 78),Z1065,Z1065⟩,⟨Z1936,Z6082,Z1936,Z1936⟩,⟨Z2916,(R Z7341 u24 24),Z2916,Z2916⟩,Z3832⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4318,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1332,(R (R Z5409 u84 84) u112 112),Z1332,Z1332⟩,⟨(R u44 Z2247 44),(R Z6474 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨(R u65 Z440 65),Z4727,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z5586,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),(R Z6818 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5842,Z1749,Z1749⟩,⟨(R u113 Z2708 113),(R Z7095 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3586⟩,⟨⟨(R Z1121 u24 24),(R (R Z5230 u79 79) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1968,Z6138,Z1968,Z1968⟩,⟨Z2972,Z7518,Z2972,Z2972⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4027 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,(R Z5295 u79 79),Z1164,Z1164⟩,⟨(R u56 Z2044 56),Z6238,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2998,Z7582,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z226 65),Z4414,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1363,Z5475,Z1363,Z1363⟩,⟨(R u109 Z2317 109),Z6606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3183⟩,⟨⟨Z529,(R (R (R Z4794 u72 72) u84 84) u112 112),Z529,Z529⟩,⟨(R u93 Z1498 93),(R Z5646 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2530 49),Z6951,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3456⟩,⟨⟨Z936,(R Z5096 u78 78),Z936,Z936⟩,⟨Z1831,Z5962,Z1831,Z1831⟩,⟨(R Z2786 u120 120),Z7148,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4170 u78 78) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,(R Z5326 u84 84),Z1186,Z1186⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨Z3032,(R Z7638 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4554,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1400,Z5507,Z1400,Z1400⟩,⟨(R u45 Z2336 45),Z6678,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4824 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1565 29),Z5707,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2577 49),Z6988,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3503⟩,⟨⟨Z999,(R Z5156 u78 78),Z999,Z999⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7240,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4254 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,(R Z5381 u84 84),Z1304,Z1304⟩,⟨(R Z2188 u108 108),Z6428,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3056,Z7719,Z3056,Z3056⟩⟩,⟨⟨Z354,Z4689,Z354,Z354⟩,⟨(R (R Z1438 u12 12) u32 32),Z5569,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6753,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3327⟩,⟨⟨Z741,(R Z4862 u72 72),Z741,Z741⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5802 u112 112),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u56 Z2646 56),(R Z7056 u24 24),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3563⟩,⟨⟨(R u93 Z1082 93),(R (R Z5185 u78 78) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨(R u113 Z2933 113),Z7490,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3848⟩⟩,⟨⟨⟨Z148,Z4345,Z148,Z148⟩,⟨Z1342,(R Z5416 u84 84),Z1342,Z1342⟩,⟨(R u44 Z2259 44),(R Z6482 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3087⟩,⟨⟨Z459,(R (R Z4755 u72 72) u78 78),Z459,Z459⟩,⟨(R u29 Z1477 29),Z5610,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2510 113),Z6831,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3394⟩,⟨⟨Z894,(R Z4892 u72 72),Z894,Z894⟩,⟨Z1756,Z5850,Z1756,Z1756⟩,⟨Z2742,Z7101,Z2742,Z2742⟩,Z3593⟩,⟨⟨Z1127,(R Z5240 u79 79),Z1127,Z1127⟩,⟨Z1972,Z6150,Z1972,Z1972⟩,⟨Z2978,Z7526,Z2978,Z2978⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4038 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1170 u24 24),(R Z5300 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2048,Z6254,Z2048,Z2048⟩,⟨Z3016,Z7589,Z3016,Z3016⟩⟩,⟨⟨Z249,Z4422,Z249,Z249⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨(R u109 Z2322 109),Z6616,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z541 76),(R Z4800 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1507 29),(R Z5667 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z6957,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩,⟨⟨Z960,(R (R Z5110 u78 78) u112 112),Z960,Z960⟩,⟨(R u44 Z1835 44),Z5980,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2794 56),Z7168,(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4187 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1198,(R Z5339 u84 84),Z1198,Z1198⟩,⟨(R u44 Z2152 44),Z6382,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3037,(R Z7644 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R Z298 u78 78),Z4611,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1407,(R Z5516 u112 112),Z1407,Z1407⟩,⟨(R u109 Z2361 109),Z6683,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4831 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1569 29),Z5773,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),Z7037,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3510⟩,⟨⟨Z1009,(R Z5162 u78 78),Z1009,Z1009⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6046,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7246,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4278 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,(R Z5388 u84 84),Z1315,Z1315⟩,⟨(R u99 Z2230 99),Z6438,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3061,Z7761,Z3061,Z3061⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4702 u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1443,Z5574,Z1443,Z1443⟩,⟨(R u49 Z2492 49),Z6795,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3351⟩,⟨⟨(R Z748 u16 16),(R Z4867 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5808 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2675 u120 120),Z7062,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3569⟩,⟨⟨Z1101,(R Z5192 u78 78),Z1101,Z1101⟩,⟨Z1948,Z6114,Z1948,Z1948⟩,⟨Z2946,Z7496,Z2946,Z2946⟩,Z3853⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4362,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1348,Z5434,Z1348,Z1348⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6510,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z478,(R (R (R Z4763 u72 72) u78 78) u112 112),Z478,Z478⟩,⟨(R u93 Z1486 93),Z5616,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),Z6836,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3412⟩,⟨⟨Z904,(R (R Z4897 u72 72) u112 112),Z904,Z904⟩,⟨(R Z1763 u97 97),(R Z5855 u112 112),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2768,(R Z7107 u24 24),Z2768,Z2768⟩,Z3613⟩,⟨⟨Z1134,(R Z5245 u79 79),Z1134,Z1134⟩,⟨Z1976,Z6178,Z1976,Z1976⟩,⟨Z2985,Z7543,Z2985,Z2985⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26369 ok26369)
