import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s34056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 6125057705276382412822) (lf 57349)) (node (lf 10920724715757726105608) (lf 819750794189783086) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412634141899923931268) (lf 7822320301741961707564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 127553751547992) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 3440961) (lf 7305793448880598712356) (lf 1122313)) (node (lf 1433769) (lf 1135023662652096579) (lf 1433769) (lf 1433769)) (node (lf 100344237589254090412032012) (lf 698134917183275016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353596925313064) (lf 91268592222216) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 12147925139) (lf 3285391) (lf 9002902921859335503928) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 112161863598126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 85221681332238) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958121) (lf 9076545758776975998988) (lf 1958121) (lf 1958121))) (node (node (lf 1581215) (lf 13690830915) (lf 135253889826896) (lf 1581215)) (node (lf 1024061) (lf 7379472335485979164702) (lf 1024061) (lf 1024061)) (node (lf 1826971) (lf 882796796832153638) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 1107963581578280974) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1335435) (lf 3375389) (lf 828744800714293270) (lf 1335435)) (node (lf 15637881001) (lf 136351522775092) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 7822239241346715402292) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1130538761970434152) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3375437) (lf 1107975676206186532) (lf 2885787659)) (node (lf 31339638579237) (lf 138555109433468) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 936833943771676680) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960491) (lf 936823495189987336) (lf 7449960491) (lf 7449960491))) (node (node (lf 10256777044238822162438) (lf 3375485) (lf 130854232637496) (lf 10256777044238822162438)) (node (lf 101717107974313) (lf 139650057355316) (lf 101717107974313) (lf 101717107974313)) (node (lf 1098999269653250196) (lf 1130511268542185492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 936825694213242892) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044227608610) (lf 16912449603) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 9298023791147809767454) (lf 4228243487) (lf 4228243487)) (node (lf 761933) (lf 891813891691561016) (lf 761933) (lf 761933)) (node (lf 136905708339384) (lf 6125057704176870785044) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 108861718052886) (lf 10000343173)) (node (lf 59926403964941) (lf 963875879145463872) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 7527172407557188288576) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 8559919828922833928200) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3178841) (lf 8560172046994641551398) (lf 112711552835723)) (node (lf 134702591025317) (lf 117658348077086) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407054862) (lf 698139315498287116) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980484331) (lf 130851011411976) (lf 16980484331) (lf 16980484331))) (node (node (lf 118209782210711) (lf 105564055560256) (lf 1098986069003272260) (lf 118209782210711)) (node (lf 516157) (lf 139650862661696) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 1130494776001740822) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641074869) (lf 675618015336906766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 30239321546759) (lf 900806791725080606) (lf 30239321546759) (lf 30239321546759)) (node (lf 175926223028284) (lf 7896026211044618059816) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 107762542116932) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054703836) (lf 7674674278363839266836) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 7231871364596804927524) (lf 2617368583)) (node (lf 61026049810447) (lf 136352864952392) (lf 61026049810447) (lf 61026049810447)) (node (lf 936859236700815496) (lf 7896125307828606435400) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988618) (lf 3514795) (lf 8707908129171172032550) (lf 95668115988618)) (node (lf 65424767508519) (lf 95669054717996) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151123) (lf 1130537656284774412) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 6241296397) (lf 12080930868) (lf 9003056051943247773766) (lf 6241296397)) (node (lf 1466523) (lf 16644735060) (lf 1466523) (lf 1466523)) (node (lf 1549291054346977352) (lf 1130538756467507222) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13798732086116386390070) (lf 101164599672846) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6715398561535624495238) (lf 918841537642201128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 55531042086981) (lf 1117010366607048744) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348688) (lf 1130533262130511942) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 738672808166719510) (lf 548875)) (node (lf 92919941079177) (lf 136351120121902) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839069255) (lf 9371900847131911159852) (lf 5839069255) (lf 5839069255)) (node (lf 1925351) (lf 134150821412952) (lf 1925351) (lf 1925351))) (node (node (lf 9740205152082650513412) (lf 3547567) (lf 8781532974780047196196) (lf 9740205152082650513412)) (node (lf 1581225) (lf 1008923977362178134) (lf 1581225) (lf 1581225)) (node (lf 100344827939109294114897932) (lf 698139315229851656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 7305793433487435923464) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14295408773) (lf 3195253) (lf 8560226100085774745656) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 16644423726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 1098963530759962638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941713) (lf 8707691942095406694412) (lf 1941713) (lf 1941713))) (node (node (lf 1335331) (lf 14228676692) (lf 15838576728) (lf 1335331)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 91269867700262) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968232630) (lf 8781713106670514438158) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1089541) (lf 3490077) (lf 101165136543766) (lf 1089541)) (node (lf 3154485291) (lf 864791194952532022) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1117002670830846004) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 15838961772) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3359055) (lf 9076843009546522525732) (lf 9597722763)) (node (lf 64325255864357) (lf 139654621323390) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747531) (lf 1044920334828765192) (lf 7449747531) (lf 7449747531)) (node (lf 16040943819) (lf 114358336749576) (lf 16040943819) (lf 16040943819))) (node (node (lf 14429642899) (lf 3473789) (lf 8560181070686570725444) (lf 14429642899)) (node (lf 136902151184567) (lf 116560447045686) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426915254343) (lf 137998642118676) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 1071933684510818316) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99517145063557) (lf 17047249022) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 1117004868377739294) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 138001058037816) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 738671708655091732) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 114359276273686) (lf 11074117765)) (node (lf 11068532865973856059404) (lf 1144019869408149568) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 1117002671636152384) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3293529) (lf 107763280150566) (lf 918828891447050372)) (node (lf 134702322458773) (lf 139648580960286) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 1130504670935449612) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639725) (lf 6051171644292049518604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12416376981) (lf 10603749406) (lf 9003074065242245660740) (lf 12416376981)) (node (lf 417835) (lf 123158724870216) (lf 417835) (lf 417835)) (node (lf 1108007568553951430) (lf 1130511268676403222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618513108) (lf 6789140487533087719438) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811120685952419553314) (lf 963857187447529502) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581245) (lf 7379562412976084877352) (lf 1581245) (lf 1581245)) (node (lf 15101321431) (lf 1130533261996294212) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 8781478922788425629716) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 954875284275494988) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630859) (lf 9298113886230101524552) (lf 630859) (lf 630859)) (node (lf 16040911047) (lf 738665111585325064) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 3228003) (lf 9076870032243798425638) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 109962706092076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295916691) (lf 9396248588) (lf 14295916691) (lf 14295916691)) (node (lf 8523735143) (lf 8559964867118130970636) (lf 8523735143) (lf 8523735143))) (node (node (lf 1279072875734794252) (lf 12214362166) (lf 9076897071433748742214) (lf 1279072875734794252)) (node (lf 2056347) (lf 16644751446) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 828752499644497956) (lf 778323) (lf 778323)) (node (lf 136905775538359) (lf 8781532962685419290638) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8486322024707295297670) (lf 1135014319756378152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 6715425585324827770924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 1130538759688732742) (lf 15101305041) (lf 15101305041)) (node (lf 3227907) (lf 8707800032884510294036) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 6789149499130388987926) (lf 1204357)) (node (lf 101716168335497) (lf 819754099167117364) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 9372080991117006307372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 1007704) (lf 1990891) (lf 1990891))) (node (node (lf 11342520455) (lf 3260741) (lf 8707755005684329529380) (lf 11342520455)) (node (lf 92487031301390908245950482) (lf 1135024762163740739) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 738675560167014408) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 8707745983091911983112) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 3162487) (lf 1044936275599753272) (lf 1237015)) (node (lf 31339772813353) (lf 105565196386356) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 698140415546802196) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 8560172032700990390284) (lf 7852679219) (lf 7852679219))) (node (node (lf 417827) (lf 15033720928) (lf 16509747288) (lf 417827)) (node (lf 1564735) (lf 9371729702649489375262) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130533259983028262) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 6789077440436839301140) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8707745990788493377558) (lf 4630585349)) (node (lf 11611234443) (lf 963870381587324982) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 1117009267900710964) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 16846274670) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3293523) (lf 7305739406784581795878) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 94568603549726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747471) (lf 1130534357481406472) (lf 7449747471) (lf 7449747471)) (node (lf 68726792478797) (lf 9127526408) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282159239) (lf 3383707) (lf 936856480538820676) (lf 12282159239)) (node (lf 12953526453) (lf 139650191573046) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003799) (lf 1130534358286712852) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641320629) (lf 127552744914956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8412526040113757855906) (lf 783715955963707422) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 7379481348182792060968) (lf 12819226783) (lf 12819226783)) (node (lf 1135030266232471756) (lf 1071957876786708536) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2056435) (lf 7231871355800711905300) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 10067050518) (lf 13221798021)) (node (lf 11611185293) (lf 918844280247222339) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035271) (lf 1117009268706017344) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080497675) (lf 3440987) (lf 108862791794726) (lf 2080497675)) (node (lf 9002839869819446395028) (lf 105564391079976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 1130512367516958732) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906676909) (lf 639588118806249484) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220745) (lf 11543085091) (lf 8560226107782356140102) (lf 1220745)) (node (lf 1548459) (lf 116561923440716) (lf 1548459) (lf 1548459)) (node (lf 1108007568553853078) (lf 137998776336406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298262528114529304756) (lf 8560027918612425900046) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059377319) (lf 136350045593630) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 1117002670025539624) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 1107993270875504708) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 7674728321559367811092) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 7231952429390097743908) (lf 13355786375)) (node (lf 11745419407) (lf 1135019264605519939) (lf 11745419407) (lf 11745419407)) (node (lf 1053954476615417994) (lf 9371909869724328706120) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 90169080578056) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3178857) (lf 8560172056890246201400) (lf 14161207443)) (node (lf 135802102669491) (lf 123156845821996) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1130485979371716622) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 7305649320498383061004) (lf 16040943791) (lf 16040943791))) (node (node (lf 1288081172555022350) (lf 12885450816) (lf 1071971067906162768) (lf 1288081172555022350)) (node (lf 4362575917) (lf 138553498501216) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 90170356072484) (lf 1827037) (lf 1827037)) (node (lf 136905775440087) (lf 9076689875064563744782) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 57727112241189) (lf 900827139401121836) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 9297969755648862617644) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 1044949473161969744) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 1062930883168370708) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 8560036930209727168534) (lf 1204359)) (node (lf 11342749833) (lf 954862087988478004) (lf 11342749833) (lf 11342749833)) (node (lf 963880284776317062) (lf 7379562416274619760686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990819) (lf 1130534363923857512) (lf 1990819) (lf 1990819))) (node (node (lf 13490266249) (lf 3211591) (lf 108862657576996) (lf 13490266249)) (node (lf 12282388627) (lf 1144031966183538774) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1130504670667014152) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835670185) (lf 8560181037701221892104) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447049751) (lf 3342711) (lf 8707908139066776682552) (lf 47832447049751)) (node (lf 1405154423445291048) (lf 117659824472116) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 990909030104334484) (lf 1130494775867523092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662547) (lf 7674737324360576057356) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 2031779) (lf 134155988795496) (lf 1466531)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 1130538757541249062) (lf 6241820749) (lf 6241820749)) (node (lf 136905708437736) (lf 675621313871790100) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 891795195497594902) (lf 2483200005)) (node (lf 15771984011) (lf 1144014369366499382) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874309) (lf 1117002670965063734) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 7231754255613330292744) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489035) (lf 3539285) (lf 8707691956389057855526) (lf 5167489035)) (node (lf 134702322573477) (lf 105563719991326) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449665551) (lf 1130538755527983112) (lf 7449665551) (lf 7449665551)) (node (lf 68726792233005) (lf 127552476479496) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 3506559) (lf 114362363281476) (lf 118208171532435)) (node (lf 16711622837) (lf 117660629778496) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 1130538756333289492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028053) (lf 8707529813608332689422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368103) (lf 819741998096760862) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1116991674909098024) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 12349300792) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675216444) (lf 8560036929110215540756) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 9076843001849941131286) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 954873085252239432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 1135043458425126976) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 675614716802023432) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3375457) (lf 114360350015526) (lf 96217938911367)) (node (lf 31339772796967) (lf 123156577386536) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734856) (lf 1044920335097200652) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 6124985642184786214924) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101165137297544) (lf 11678277678) (lf 1044943972181147718) (lf 101165137297544)) (node (lf 1564843) (lf 138552156323916) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260727) (lf 7231871352502177021966) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100617059360903) (lf 1144001175226966046) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1117004869048827944) (lf 1663171) (lf 1663171)) (node (lf 53332555800657) (lf 1130517868967493702) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443678910) (lf 8781532965983954173972) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 8707691955289546227748) (lf 11208417415)) (node (lf 131403384938639) (lf 963886874261880899) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1135043459230433356) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760168) (lf 747672310840082440) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 3556941829) (lf 3342697) (lf 9076680890955053170744) (lf 3556941829)) (node (lf 135802102669463) (lf 98967723868206) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133264076869) (lf 828747553117241358) (lf 51133264076869) (lf 51133264076869)) (node (lf 1144045712696983726) (lf 7305658327697637818380) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546511) (lf 13422362691) (lf 8707908152260916215888) (lf 10671546511)) (node (lf 499765) (lf 139654889193596) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 11007123492) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 9076734911060837531662) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31338833158153) (lf 1135001675037114412) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 1116998272247398444) (lf 125908377247941) (lf 125908377247941)) (node (lf 843811) (lf 1130537660848177232) (lf 843811) (lf 843811)) (node (lf 3449251) (lf 9003056024455457079316) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 6789140491931134230550) (lf 155653)) (node (lf 10920940896786378440740) (lf 864786796906020910) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8412670170696942895236) (lf 9298059827641410191404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 138004279394392) (lf 1990885) (lf 1990885))) (node (node (lf 40134925950981) (lf 3473729) (lf 882795692824231972) (lf 40134925950981)) (node (lf 1581231) (lf 1135023667417153620) (lf 1581231) (lf 1581231)) (node (lf 100344827885064449117683724) (lf 1130480481410842632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016103) (lf 8560117987306438590472) (lf 16712016103) (lf 16712016103))) (node (node (lf 14295408787) (lf 3482023) (lf 9076689898154307928120) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958097) (lf 7231952416195958210572) (lf 1958097) (lf 1958097))) (node (node (lf 1843359) (lf 13691805772) (lf 1062977062656868440) (lf 1843359)) (node (lf 12953559221) (lf 1116987276191432734) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 1130511269750145062) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 9530179598) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597579) (lf 3391773) (lf 8560117995003019984918) (lf 1597579)) (node (lf 15637749897) (lf 1135006070465912884) (lf 15637749897) (lf 15637749897)) (node (lf 44535120453701) (lf 7379562419573154644020) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 16846225512) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3391821) (lf 11006574628) (lf 5033271307)) (node (lf 31339638579221) (lf 138555109113923) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707854107422429315212) (lf 1130517864806744072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 8560226073697495678984) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777044239291965446) (lf 3391869) (lf 134152767569976) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 105565330604086) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 8560226075896518934540) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274378863047984037892) (lf 16913031292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341871) (lf 9371810767442782191646) (lf 8523341871) (lf 8523341871)) (node (lf 1024093) (lf 1130512370469748792) (lf 1024093) (lf 1024093)) (node (lf 136905574121656) (lf 6789140490831622602772) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 936831191771381782) (lf 11074084997)) (node (lf 59926403915789) (lf 136352328081472) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7822320312737077985344) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 9076428662987640897544) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3211609) (lf 8707745999584586399782) (lf 112711552835717)) (node (lf 103915996881045) (lf 123155906297886) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322920488879407022094) (lf 1130484879725854732) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906726093) (lf 134149546344456) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026205551422750854) (lf 117658683621443) (lf 13154058308) (lf 7896026205551422750854)) (node (lf 1007677) (lf 112163608428616) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 828747553654112278) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461525) (lf 8559964868217642598414) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 56627600613383) (lf 918821190502998046) (lf 56627600613383) (lf 56627600613383)) (node (lf 175926223028280) (lf 1116992774420742184) (lf 175926223028280) (lf 175926223028280)) (node (lf 1040479) (lf 138001863344196) (lf 1040479) (lf 1040479)) (node (lf 1139548161054703804) (lf 828743701202665492) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 7305658340891777351716) (lf 4764852231)) (node (lf 61026049777679) (lf 1135017065582231619) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 1117004871196311624) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988614) (lf 3539297) (lf 9003056034351061729318) (lf 95668115988614)) (node (lf 65424767508503) (lf 98967589650476) (lf 65424767508503) (lf 65424767508503)) (node (lf 102158438002440724053245970) (lf 1107970729880502284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8523735147) (lf 6124994649384040972300) (lf 8523735147) (lf 8523735147))) (node (node (lf 156134677839884) (lf 12080144436) (lf 9076843028238220197958) (lf 156134677839884)) (node (lf 2056371) (lf 138552693194836) (lf 2056371) (lf 2056371)) (node (lf 1549291054346960968) (lf 16845553686) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13798700558169410289718) (lf 7305793436785970806798) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8486322024707362447522) (lf 954855485616971816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412128261) (lf 1117015864165269544) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 1130534361642156102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 8560027923010472411158) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1135002771931029550) (lf 12416524455) (lf 12416524455)) (node (lf 6912925767) (lf 9371909854331165917228) (lf 6912925767) (lf 6912925767)) (node (lf 1990887) (lf 138005084799064) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152082650513412) (lf 3178821) (lf 107763145932836) (lf 9740205152082650513412)) (node (lf 105564794618024) (lf 136353804476502) (lf 105564794618024) (lf 105564794618024)) (node (lf 114912724082885) (lf 1130484879457419272) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016101) (lf 7674728314962298044424) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295670933) (lf 3228021) (lf 8707800052675719594040) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726246480931749908) (lf 1130537656418992142) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1908945) (lf 101164465455116) (lf 1908945) (lf 1908945))) (node (node (lf 303139) (lf 14362001443) (lf 15972810840) (lf 303139)) (node (lf 16980091061) (lf 7527055295275178770462) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 137999850078246) (lf 1663131) (lf 1663131)) (node (lf 9150697582724241866934) (lf 134149948997646) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 872488965) (lf 3522845) (lf 7305793441184017317910) (lf 872488965)) (node (lf 3154468875) (lf 900819991971561526) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852103) (lf 9371846808334429126708) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 16846258284) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3408207) (lf 127554355527716) (lf 11476770955)) (node (lf 64325255864341) (lf 1144052852273938499) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436432399) (lf 1130531058946473992) (lf 5436432399) (lf 5436432399)) (node (lf 16040943787) (lf 1044909887320686600) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546503) (lf 3506557) (lf 9002902928456405270596) (lf 10671546503)) (node (lf 12416639145) (lf 123157516910646) (lf 12416639145) (lf 12416639145)) (node (lf 48934106488855) (lf 1044920335634071572) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 9395961868) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99517413499013) (lf 756694358199435294) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 9298077834343338311710) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1044936279022436408) (lf 14832804045) (lf 14832804045)) (node (lf 1007731) (lf 8560027921910960783380) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 1044917583902081046) (lf 13221601413)) (node (lf 11611234469) (lf 1144019866924638272) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614661) (lf 1117004870659440704) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 7305577260705321746440) (lf 7449944167) (lf 7449944167))) (node (node (lf 112161729912970) (lf 3342681) (lf 891803991590617126) (lf 112161729912970)) (node (lf 6936804533563976614036) (lf 95668786282536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 882790748511567884) (lf 6510223437) (lf 6510223437)) (node (lf 130307900154029) (lf 6124958620587021942796) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237129) (lf 13087522846) (lf 129755526299716) (lf 1237129)) (node (lf 11585104751533025017898) (lf 16644636744) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 999917328870719638) (lf 1130512368188047382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513076) (lf 7231862345302922264590) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811084653856798556166) (lf 963859941058854942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581241) (lf 7527172394363048755240) (lf 1581241) (lf 1581241)) (node (lf 17114603743) (lf 1130534361507938372) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227967) (lf 9002839851673342902292) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 9002758795676143108132) (lf 9597689991)) (node (lf 11745452199) (lf 963882476215304259) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 9371900862525073948744) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570207763) (lf 3260771) (lf 7305793459875714990136) (lf 5570207763)) (node (lf 93696104730989123407855654) (lf 112161729380396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 16845471756) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 8781325796003048243212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 13087719478) (lf 134153707094086) (lf 1302559)) (node (lf 9224227824150015983770) (lf 138552827412566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 882795697320525860) (lf 778315) (lf 778315)) (node (lf 140204444672231) (lf 7674737325460087685134) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1384489) (lf 783720904101576748) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 7084360466799689891884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095056) (lf 13288824902) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260675) (lf 9002947938064399990804) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 7231871356900223533078) (lf 1335429)) (node (lf 128105521160359) (lf 864790095440904244) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023060679) (lf 6715425586424339398702) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 2056280) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3293509) (lf 8781541981979301953572) (lf 13490004103)) (node (lf 12282405043) (lf 1135024766928781398) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 747682759421771784) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016073) (lf 107761266884616) (lf 16712016073) (lf 16712016073))) (node (node (lf 30238650327059) (lf 3252619) (lf 1098979471933505592) (lf 30238650327059)) (node (lf 35737953558569) (lf 109963242962996) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 1130485979774369812) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896947) (lf 8707745985290935238668) (lf 7986896947) (lf 7986896947))) (node (node (lf 1351843) (lf 15033172035) (lf 8781713156148537688168) (lf 1351843)) (node (lf 4362592311) (lf 7379508364282998194206) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554745) (lf 7231799298206673846292) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 8781532967083465801750) (lf 1409392645)) (node (lf 15772000427) (lf 136351656992822) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 7822284278442500816950) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 16846323828) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 7674674288259443916838) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 95668115193886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449698375) (lf 1098963530357309448) (lf 7449698375) (lf 7449698375)) (node (lf 68726792478765) (lf 8707908112678497615880) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429642887) (lf 3408255) (lf 8560226106682844512324) (lf 14429642887)) (node (lf 136902151184565) (lf 109964048269376) (lf 136902151184565) (lf 136902151184565)) (node (lf 65426780905495) (lf 1098963531162615828) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412490009117514285188) (lf 783713201077731358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 6715425583125804515368) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 2056427) (lf 7305658332095684329492) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 8707908120375079010326) (lf 7231862348606289805445)) (node (lf 15906218149) (lf 918844288233209928) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614601) (lf 9298113881832055013440) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 6124994647185017716744) (lf 7986864231) (lf 7986864231))) (node (node (lf 2080497671) (lf 3490139) (lf 936839987864404006) (lf 2080497671)) (node (lf 9002857884217955877012) (lf 109962437656616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 1130517865075179532) (lf 14027432137) (lf 14027432137)) (node (lf 16980484301) (lf 8559928838321111941132) (lf 16980484301) (lf 16980484301))) (node (node (lf 1515669) (lf 11544059948) (lf 9002947965552190685254) (lf 1515669)) (node (lf 1548443) (lf 117661435084876) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 1044920335768289302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 8781388847497343172622) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100616656707719) (lf 1134993975838007326) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 9298059825442386935848) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 1130538759554515012) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544365527102) (lf 882786896731209748) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 7305739405685070168100) (lf 10134610055)) (node (lf 16040452263) (lf 1144026463994478659) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 1135043458961997896) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 8707746009480191049784) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 16644407340) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972369429) (lf 738675560569667598) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718439) (lf 8781388846397831544844) (lf 17114718439) (lf 17114718439))) (node (node (lf 1288081174635470870) (lf 13087801408) (lf 1098992666073038928) (lf 1288081174635470870)) (node (lf 532541) (lf 139653010145376) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 1044925283906158628) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 108861181181966) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 31338833174537) (lf 963864884028997667) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 1116992774689177644) (lf 112713432342661) (lf 112713432342661)) (node (lf 827459) (lf 1130531063778312272) (lf 827459) (lf 827459)) (node (lf 3326211) (lf 1098959680724205588) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 8781397859094644441110) (lf 1335431)) (node (lf 15637749925) (lf 954862082686738484) (lf 15637749925) (lf 15637749925)) (node (lf 1035937878814244998) (lf 9371810776238875213870) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1597603) (lf 1099005862830047336) (lf 1597603) (lf 1597603))) (node (node (lf 900812293645844612) (lf 3260743) (lf 114360215797796) (lf 900812293645844612)) (node (lf 16308953267) (lf 136354475827296) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 882790748243132424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150634525732254580904) (lf 9002902895471056437256) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10256632915856606773254) (lf 3449251) (lf 9003056044246666379320) (lf 10256632915856606773254)) (node (lf 1405158271937331240) (lf 123157382692916) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1098999269653364884) (lf 828747553519894548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 891789697939456012) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351717) (lf 2031683) (lf 135255768875116) (lf 1351717)) (node (lf 4228309039) (lf 7527136360068471586846) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 16845684774) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933496) (lf 8559964871516177481748) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 8560181045397803286550) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 954868685058244672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1117004869988352054) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 7305541231908302716936) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167489029) (lf 3359063) (lf 9002839861568947552294) (lf 5167489029)) (node (lf 134702322573461) (lf 109961766567966) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 10402988040) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13429720636300764741676) (lf 9003074032256896827400) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118209782145171) (lf 3539327) (lf 1044942872669519940) (lf 118209782145171)) (node (lf 16711688377) (lf 123158187999296) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038389123694614) (lf 16845537300) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028021) (lf 6051207674188580175886) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30239724216359) (lf 864780749256523806) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 7084369471799921393704) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 16845832248) (lf 6510338079) (lf 6510338079)) (node (lf 14020088513050138345532) (lf 8707610881700160389140) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 9076897045045469675542) (lf 2617319431)) (node (lf 1433647) (lf 963880277192015907) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1144050657679884352) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 8559964864919107715080) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 3408225) (lf 1044926379995103270) (lf 783713206178758790)) (node (lf 65424767508531) (lf 16644374568) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 1130531059214909452) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 7231790286609372577804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302683) (lf 11677491246) (lf 1098987168514900038) (lf 1302683)) (node (lf 1564827) (lf 139651667968076) (lf 1564827) (lf 1564827)) (node (lf 53332287332425) (lf 1098963531296833558) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975162455) (lf 747675609374965774) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 127005875364007) (lf 819747495654899752) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 9298077839840896450600) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 138001997561926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 107762072190996) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 9002839860469435924516) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 963886881576763476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 1117010369559838804) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 8560036922513145774088) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5704425477) (lf 3195245) (lf 107764488110136) (lf 5704425477)) (node (lf 135801968418983) (lf 100067235512366) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133264076821) (lf 1130504671069667342) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040960233) (lf 7674593209172499939340) (lf 16040960233) (lf 16040960233))) (node (node (lf 14966579351) (lf 13423370312) (lf 127557308317776) (lf 14966579351)) (node (lf 8389107765) (lf 7379454321087469649950) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 16845668388) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 114358739402766) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57728185999397) (lf 1144008874291871788) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 9298023798844391161900) (lf 117111747289221) (lf 117111747289221)) (node (lf 942147) (lf 1130538760359821392) (lf 942147) (lf 942147)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 7231862349700968775702) (lf 155655)) (node (lf 11342766245) (lf 954858784151855150) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 1117009267363840044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 138004547862616) (lf 1876163) (lf 1876163))) (node (node (lf 1188972292462395396) (lf 3506497) (lf 8560172045895129923620) (lf 1188972292462395396)) (node (lf 1417385) (lf 1144030862041055299) (lf 1417385) (lf 1417385)) (node (lf 100344827939109294114947084) (lf 698136016694919176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 8707691939896383438856) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 3424627) (lf 108863999754296) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 1130531059349127182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906709713) (lf 7305739392490930634764) (lf 15906709713) (lf 15906709713))) (node (node (lf 1843393) (lf 14228414548) (lf 1108013059601662040) (lf 1843393)) (node (lf 12953559213) (lf 9297933719155262193694) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 8707908115977032499214) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1335443) (lf 3440925) (lf 9002839852772854530070) (lf 1335443)) (node (lf 128105521160329) (lf 1135014320561684532) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 9298023803242437673012) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 1130534364192292972) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3440973) (lf 8707908128071660404772) (lf 2885804043)) (node (lf 64324987412501) (lf 138555109695612) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898083468) (lf 85221278679048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 8707800026287440527368) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3416479) (lf 7674737355146901635140) (lf 10671546515)) (node (lf 136901614297269) (lf 109963377180726) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426915254355) (lf 1130517865612050452) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329415221) (lf 1044912086343942156) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414891845003001860) (lf 17046986878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 7527172388865490616350) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 936849887965347896) (lf 15101305045) (lf 15101305045)) (node (lf 2056315) (lf 7231862348601457147924) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 8560226081394077073430) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 1135012667535679552) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852041) (lf 7896107289032050409536) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 5534662808028219293704) (lf 15369543845) (lf 15369543845))) (node (node (lf 94567463469188) (lf 3227993) (lf 8781532975879558823974) (lf 94567463469188)) (node (lf 134702859460773) (lf 16644292638) (lf 134702859460773) (lf 134702859460773)) (node (lf 12322920488879004368910) (lf 1130494775330652172) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906726061) (lf 5460875833932270125068) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237141) (lf 16644333635) (lf 8707908145663846449220) (lf 1237141)) (node (lf 516139) (lf 116561655005256) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 1130504671606538262) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461493) (lf 9076473702282449567758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30239724199943) (lf 954852741804097566) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223011896) (lf 9297978760649094119464) (lf 175926223011896) (lf 175926223011896)) (node (lf 778271) (lf 1044942876092203076) (lf 778271) (lf 778271)) (node (lf 1139548161054572732) (lf 8560117993903508357140) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 747687704002871332) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 1135017070347386952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249747592) (lf 7896161336625625464904) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257831) (lf 6789140484234552836104) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3162467) (lf 9076843010646034153510) (lf 783713206178758790)) (node (lf 65424633258007) (lf 100067101294636) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430150867) (lf 1130538755796418572) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 7231799293808627335180) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 156136825651220) (lf 13087703092) (lf 127556637229126) (lf 156136825651220)) (node (lf 1400987) (lf 139652204838996) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 140204444672243) (lf 882783598196326414) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8486285992611741450374) (lf 954870334661230632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943860034904130) (lf 1135043456814514216) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401323098192) (lf 1130537660177088582) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195139) (lf 936830092259754004) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 9002749780780306956310) (lf 1106053)) (node (lf 11342766217) (lf 1144009973803499566) (lf 11342766217) (lf 11342766217)) (node (lf 5839052807) (lf 1135043457082949676) (lf 5839052807) (lf 5839052807)) (node (lf 1892547) (lf 138005219033176) (lf 1892547) (lf 1892547))) (node (node (lf 1188989886728839174) (lf 3195205) (lf 891802892078989348) (lf 1188989886728839174)) (node (lf 1466419) (lf 136353803845699) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 698140414741495816) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241481) (lf 882780299661443080) (lf 15638241481) (lf 15638241481))) (node (node (lf 117110136283269) (lf 3277173) (lf 9002947957855609290808) (lf 117110136283269)) (node (lf 1515577) (lf 139649654702126) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 10403037198) (lf 134704470319301) (lf 134704470319301)) (node (lf 130857723298000) (lf 7305793435686459179020) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 319523) (lf 14362632278) (lf 1108019656671527000) (lf 319523)) (node (lf 16980091053) (lf 7822203200455068467230) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 1044926383417786406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957162926262) (lf 6051207677487115059220) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 7674728322658879438870) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 954863187500105782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 7822338320538517733428) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1130537662861443182) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3457359) (lf 134151425392676) (lf 13624254603)) (node (lf 64324987297813) (lf 1144052856904466556) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449747527) (lf 1130533257969762312) (lf 7449747527) (lf 7449747527)) (node (lf 9224444023324234301610) (lf 1062924286098604040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282224791) (lf 3539325) (lf 9076689904751377694788) (lf 12282224791)) (node (lf 136901614297257) (lf 16644489270) (lf 136901614297257) (lf 136901614297257)) (node (lf 65426915254295) (lf 1130531059751780372) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 8707908114877520871436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 125906229502117) (lf 756691603313459230) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 7896161313535881281566) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1130531062167699512) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 8707601874500905631764) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 1062931982679998486) (lf 11074183301)) (node (lf 11611234445) (lf 1144021520621748288) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147973) (lf 9298077853035035983936) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 666607517547266056) (lf 7986815079) (lf 7986815079))) (node (node (lf 112161729912964) (lf 3359067) (lf 8560181054193896308774) (lf 112161729912964)) (node (lf 9002857885867424759972) (lf 98967321215016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223433) (lf 1130511268005314572) (lf 6510223433) (lf 6510223433)) (node (lf 16980484325) (lf 7231763265011608305676) (lf 16980484325) (lf 16980484325))) (node (node (lf 1515671) (lf 11275624488) (lf 134153572876356) (lf 1515671)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951382) (lf 1130517865746268182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618382004) (lf 7305649321597894688782) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88859811120682653817520134) (lf 963857187447791646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 7822320299542938452008) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 1098986071620747332) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544902529118) (lf 101165002326036) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134560903) (lf 3211577) (lf 9076545771971115532324) (lf 10134560903)) (node (lf 11745452175) (lf 963882483530252364) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 1117010368754532424) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 8707601867903835865096) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422740499) (lf 3309923) (lf 7674728341350577111096) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 698139315632504846) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 6789140486433576091660) (lf 8523735087) (lf 8523735087))) (node (node (lf 34636696838159) (lf 12885426211) (lf 1044949469739286608) (lf 34636696838159)) (node (lf 1548349) (lf 139652339056726) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 891802896575283236) (lf 680011) (lf 680011)) (node (lf 140204444672215) (lf 891790797451083790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31338833174565) (lf 819749701120606252) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 16845946950) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 114359142055956) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 7305658333195195957270) (lf 1597573)) (node (lf 128104447402121) (lf 900818892459933748) (lf 128104447402121) (lf 128104447402121)) (node (lf 118210990497927) (lf 7379508373079091216430) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 1130533264412213352) (lf 1925283) (lf 1925283))) (node (node (lf 11342520453) (lf 3342661) (lf 9002902910864219226148) (lf 11342520453)) (node (lf 12148170899) (lf 1144031961552699427) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1130494775062216712) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016041) (lf 7674737322161552801800) (lf 16712016041) (lf 16712016041))) (node (node (lf 47830836371475) (lf 3277175) (lf 1107986671322464312) (lf 47830836371475)) (node (lf 35737953542185) (lf 112162266251316) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470204565) (lf 738675560972320788) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 8781532961585907662860) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368227) (lf 15033983072) (lf 9003074085033454960744) (lf 1368227)) (node (lf 4362592303) (lf 9371756724247253647390) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 1098969578946330662) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 7305586274501646270484) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 107762206408726) (lf 2483134469)) (node (lf 11745452171) (lf 1135007169977540662) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1116998272918487094) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 16846340214) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3391829) (lf 828753596807315494) (lf 1155085)) (node (lf 134702591025331) (lf 98966650126366) (lf 134702591025331) (lf 134702591025331)) (node (lf 5033746447) (lf 1130537656016338952) (lf 5033746447) (lf 5033746447)) (node (lf 68726792429645) (lf 9003056017858387312648) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14429905047) (lf 3441023) (lf 8707800059272789360708) (lf 14429905047)) (node (lf 12416622761) (lf 112163071557696) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 1130537656821645332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 6051198666989325418510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8412526037914533249156) (lf 810734798842003486) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 7379508369780556333096) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 7674593213570546450452) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3375405) (lf 8781695096670051434518) (lf 1105927)) (node (lf 12684992653) (lf 954873077803057187) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 9371900858127027437632) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 7305586267904576503816) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154370575) (lf 3539291) (lf 8560226090190170095654) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 112161460944936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 85221547114508) (lf 15101206733) (lf 15101206733)) (node (lf 16980484269) (lf 5534689831825006821388) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416360585) (lf 11543273516) (lf 9076734941847163109446) (lf 12416360585)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (node (lf 53332287348821) (lf 1130531059885998102) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 9076536752677232869390) (lf 2023543) (lf 2023543))) (node (node (lf 127005875314855) (lf 1135014319085289502) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 8560172037099036901396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 828752497295687716) (lf 11208351879)) (node (lf 16040452239) (lf 1144026468625399884) (lf 16040452239) (lf 16040452239)) (node (lf 42336231399437) (lf 1144050658216755272) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139051561) (lf 7305658325498614562824) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1220629) (lf 3260777) (lf 8781532985775163473976) (lf 1220629)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 738668412469018638) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911023) (lf 90169349013516) (lf 16040911023) (lf 16040911023))) (node (node (lf 1288081174635470862) (lf 13422362659) (lf 1107999865461997648) (lf 1288081174635470862)) (node (lf 8389140541) (lf 16913465468) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1071946881670430756) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 936826793724870670) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57728185999399) (lf 963864884029186092) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 1130533262801600592) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 9932832788) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3293463) (lf 7231952421693516349462) (lf 1597575)) (node (lf 101716168319113) (lf 954870335466537012) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 1130537662458789992) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3293511) (lf 1044925280483475492) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1135030259721961539) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 1130511267736879112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 9076689871766028861448) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256777031044682629126) (lf 3187075) (lf 127555697705016) (lf 10256777031044682629126)) (node (lf 1405158271937314856) (lf 16644472884) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1098995421161226388) (lf 1130504671472320532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 8560181039900245147660) (lf 16577880243) (lf 16577880243))) (node (node (lf 29140078370853) (lf 2031811) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 7822284265248361283614) (lf 4228309023) (lf 4228309023)) (node (lf 761941) (lf 882806692436803640) (lf 761941) (lf 761941)) (node (lf 136905708437688) (lf 8707538824106122330132) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 8707754997987748134934) (lf 4630814725)) (node (lf 1417261) (lf 954868679756505152) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 1117009268034928694) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 7674476113383164837896) (lf 15906676933) (lf 15906676933))) (node (node (lf 5167751181) (lf 3408215) (lf 101166210285606) (lf 5167751181)) (node (lf 134702859493557) (lf 112160789856286) (lf 134702859493557) (lf 134702859493557)) (node (lf 12322848423588385046542) (lf 16845438984) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13429788191944845393964) (lf 129751499767816) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 100615985488007) (lf 94568939282476) (lf 1062957271447437380) (lf 100615985488007)) (node (lf 16711622825) (lf 16644571200) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 738675561106538518) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205973) (lf 6124994650483552600078) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 25841275035655) (lf 864777994370547742) (lf 25841275035655) (lf 25841275035655)) (node (lf 1441187619047702584) (lf 7379517376979811090472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778327) (lf 1130512371275055172) (lf 778327) (lf 778327)) (node (lf 114852565098911132447113276) (lf 7231952420594004721684) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 134150485868566) (lf 4764803079)) (node (lf 25841409253391) (lf 963880282359513160) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 9372081002112122585152) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 8707538817509052563464) (lf 6912794663) (lf 6912794663))) (node (node (lf 86871016292486) (lf 3473761) (lf 1062940778773020710) (lf 86871016292486)) (node (lf 34638441930775) (lf 138549740404776) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 1130533258238197772) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 8559955859918876213260) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269907) (lf 13087653934) (lf 1107994367903858758) (lf 1269907)) (node (lf 2056383) (lf 117661971955796) (lf 2056383) (lf 2056383)) (node (lf 12691792317210438565960) (lf 1130537656955863062) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975162423) (lf 7231952417295469838350) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 127005338427527) (lf 900812295390167080) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 7896161319033439420456) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 1044943975603830854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 891794095985967124) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 9076626836764408348708) (lf 13356032135)) (node (lf 12953444525) (lf 1008922877850550356) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 9298122900026426048596) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 8707610875103090622472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5704687637) (lf 3244397) (lf 891813887195267128) (lf 5704687637)) (node (lf 135802505322663) (lf 105564793733166) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 882790748645785614) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958125) (lf 747674509863337996) (lf 1958125) (lf 1958125))) (node (node (lf 12819095695) (lf 13690830883) (lf 130855843250256) (lf 12819095695)) (node (lf 499757) (lf 1116985077168144414) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 828753601303609382) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 1044913185855569934) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112224777) (lf 1144008871808360492) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 9371810775139363586092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 13959913552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 9003074038853966594068) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548871) (lf 3293449) (lf 7305649325995941199894) (lf 548871)) (node (lf 101716168335525) (lf 963865988708352046) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 138004682096728) (lf 1876131) (lf 1876131))) (node (node (lf 1188989884648439812) (lf 3522881) (lf 8707745998485074772004) (lf 1188989884648439812)) (node (lf 1581229) (lf 1144030866671910996) (lf 1581229) (lf 1581229)) (node (lf 100344827939107644646129676) (lf 1130481580922486792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 101164197019656) (lf 15638257833) (lf 15638257833))) (node (node (lf 12147925125) (lf 3178869) (lf 936849883469054008) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 1130533258372415502) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1941737) (lf 7674674273965792755724) (lf 1941737) (lf 1941737))) (node (node (lf 15033958558) (lf 14227767363) (lf 15570108504) (lf 15033958558)) (node (lf 16980123837) (lf 6641611579735509680158) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1130517866820010022) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968363702) (lf 9076842997451894620174) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 9076626829067826954262) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 1144013269854871604) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 7896107282434980642868) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1130537662727225452) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3457357) (lf 9003056033251550101540) (lf 5033287691)) (node (lf 31339638464533) (lf 139654621061246) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436432455) (lf 137997836812296) (lf 5436432455) (lf 5436432455)) (node (lf 15906726059) (lf 9076734907762302648328) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3441021) (lf 891820484265033796) (lf 12282159251)) (node (lf 12953526455) (lf 112162400469046) (lf 12953526455) (lf 12953526455)) (node (lf 48934106587159) (lf 85222083985428) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329300533) (lf 1062926485121859596) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99517413531813) (lf 17046683715) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 1117002669354450974) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 101165472350264) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 7305649324896429572116) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 9076734915458884042774) (lf 10000375941)) (node (lf 11068532865973856059428) (lf 1135014321366990912) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 9076437670186895654920) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112159649513604) (lf 3277145) (lf 9002893904764476096550) (lf 112159649513604)) (node (lf 134702859460757) (lf 138549069316126) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 828739305504964620) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 5534662810227242549260) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659209) (lf 10940039198) (lf 127556503011396) (lf 10134659209)) (node (lf 1007679) (lf 117661166649416) (lf 1007679) (lf 1007679)) (node (lf 135804116066455) (lf 882790749182656534) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 6125057700878335901710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 56628540203047) (lf 954849988058832926) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581247) (lf 9371765736944066543656) (lf 1581247) (lf 1581247)) (node (lf 8523603999) (lf 1130531062973005892) (lf 8523603999) (lf 8523603999)) (node (lf 1139548160517701820) (lf 8707691946493453205524) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 954875276826345539) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249731208) (lf 1117009269242888264) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577847527) (lf 7305649318299359805448) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3195235) (lf 127554489745446) (lf 1543675923)) (node (lf 65424633159703) (lf 105564659515436) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 10403020812) (lf 16309199059) (lf 16309199059)) (node (lf 7449960495) (lf 675616915825278988) (lf 7449960495) (lf 7449960495))) (node (node (lf 156136825651212) (lf 12215148598) (lf 129755660517446) (lf 156136825651212)) (node (lf 2056363) (lf 123159664394326) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 828752501791981604) (lf 761931) (lf 761931)) (node (lf 136905775538391) (lf 8560172033800502018062) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322021408760414342) (lf 963877533915988008) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 1144050656069271592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321425) (lf 1107994368239648838) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 8560226080294565445652) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3522835) (lf 9076536757075279380502) (lf 1138821)) (node (lf 15637749927) (lf 1144009971319988270) (lf 15637749927) (lf 15637749927)) (node (lf 6912794631) (lf 1144050656337707052) (lf 6912794631) (lf 6912794631)) (node (lf 1892515) (lf 1269848) (lf 1892515) (lf 1892515))) (node (node (lf 1188989886728839172) (lf 3227973) (lf 8560181053094384680996) (lf 1188989886728839172)) (node (lf 3691421747) (lf 136353804738646) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 1130485978969063432) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241449) (lf 8560172030501967134728) (lf 15638241449) (lf 15638241449))) (node (node (lf 954862087049461892) (lf 3309941) (lf 114361557975096) (lf 954862087049461892)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 16845488142) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 882782498684698636) (lf 7986913395) (lf 7986913395))) (node (node (lf 352291) (lf 14362001475) (lf 16375513176) (lf 352291)) (node (lf 1135012671898681516) (lf 9297942726354516951070) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1810525) (lf 1130531060959739942) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 6124994653782087483412) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 8560172038198548529174) (lf 2483101701)) (node (lf 11745468587) (lf 954863182198366262) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 1117004869854134324) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 1130538762373087342) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3539279) (lf 7231952430489609371686) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 92369580261406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436399631) (lf 1071941932593037320) (lf 5436399631) (lf 5436399631)) (node (lf 1941613) (lf 1107960283043397640) (lf 1941613) (lf 1941613))) (node (node (lf 14429708439) (lf 3359103) (lf 108864805060676) (lf 14429708439)) (node (lf 16711622839) (lf 138550679928886) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 1130533258775068692) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320661) (lf 9076842996352382992396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6641602578041397330052) (lf 774708756708950046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 1144050655398182942) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1130533261190987832) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 6789149498030877360148) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 1098960780235833366) (lf 13221666949)) (node (lf 12684992677) (lf 918844280247222307) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 9371864829330008408128) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 8559955857719852957704) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3391835) (lf 9002902911963730853926) (lf 1171471)) (node (lf 9002857885867424759956) (lf 100066832859176) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 891797947766325260) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676941) (lf 7305550241306580729868) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416376969) (lf 13087604776) (lf 936857580050448454) (lf 12416376969)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 85222218203158) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150688575524852891828) (lf 738668410120208398) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88859811120685952352403462) (lf 136350381883422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 7896107275837910876200) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 1130537660042870852) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 7305793440084505690132) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 91270471270436) (lf 11208302727)) (node (lf 12819226791) (lf 136353133649996) (lf 12819226791) (lf 12819226791)) (node (lf 15772246155) (lf 9298122893429356281928) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 9002749773083725561864) (lf 16577781927) (lf 16577781927))) (node (node (lf 10109185075051545919507) (lf 3342691) (lf 882806687940509752) (lf 10109185075051545919507)) (node (lf 93696104730988573316399126) (lf 117659287601196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8929188018558074372242) (lf 1130484879860072462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114718443) (lf 7231862344203410636812) (lf 17114718443) (lf 17114718443))) (node (node (lf 1288063580368977934) (lf 12886237248) (lf 1062963868517204048) (lf 1288063580368977934)) (node (lf 4362575925) (lf 16644833376) (lf 4362575925) (lf 4362575925)) (node (lf 12765696389844770111562) (lf 1130512369127571492) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204444672183) (lf 8560181040999756775438) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 22542605918217) (lf 864785697394393132) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 7822230229749414133804) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 138002668650576) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 1044916484390453268) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 7674593214670058078230) (lf 1138823)) (node (lf 12416524453) (lf 900827139937992756) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575462789314) (lf 9371765740242601426990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990851) (lf 1071984265065775208) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3162439) (lf 9076689887159191650340) (lf 13490004101)) (node (lf 16308936883) (lf 1144031961552699459) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 828747552714588168) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638012073) (lf 891787498916200456) (lf 15638012073) (lf 15638012073))) (node (node (lf 47830836371463) (lf 3309943) (lf 12348751928) (lf 47830836371463)) (node (lf 1405158271937331252) (lf 116560312827956) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1098999269653364932) (lf 747682760227078164) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 2031651) (lf 9076870068527682142312) (lf 1400995)) (node (lf 4362592287) (lf 9371765731446508404766) (lf 4362592287) (lf 4362592287)) (node (lf 794717) (lf 1130537658029604902) (lf 794717) (lf 794717)) (node (lf 136905641238713) (lf 7674521155976508391444) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 15772016811) (lf 1135014320695902262) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 7896107283534492270646) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 5534653800828964536328) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005387) (lf 3424597) (lf 8560118003799113007142) (lf 3020005387)) (node (lf 99517816152213) (lf 100066161770526) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449698319) (lf 1107970729612066824) (lf 7449698319) (lf 7449698319)) (node (lf 68726792429613) (lf 9076842994153359736840) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615985488019) (lf 3473791) (lf 9002947964452679057476) (lf 100615985488019)) (node (lf 136901614280873) (lf 116561118134336) (lf 136901614280873) (lf 136901614280873)) (node (lf 103366625961301253300994070) (lf 1107970730417373204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028069) (lf 666610816082149390) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8412526040113556504708) (lf 819744752982736926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 7822230227550390878248) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 794719) (lf 1130538758749208632) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 747678907909849108) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 9003056025554968707094) (lf 1006706695)) (node (lf 130303739076749) (lf 954873077803057219) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 1117010368217661504) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 7674521149379438624776) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3318163) (lf 9076734924254977064998) (lf 96217938911371)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 137998105247756) (lf 15101206729) (lf 15101206729)) (node (lf 15906480301) (lf 6051198665889813790732) (lf 15906480301) (lf 15906480301))) (node (node (lf 1515657) (lf 13087637548) (lf 114362497499206) (lf 1515657)) (node (lf 1564851) (lf 16644669516) (lf 1564851) (lf 1564851)) (node (lf 48934106603593) (lf 1130533258909286422) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975260759) (lf 6789149494732342476814) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127004935774343) (lf 1144003926154002462) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 7822338313941447966760) (lf 1630403) (lf 1630403)) (node (lf 53332690018385) (lf 16845930564) (lf 53332690018385) (lf 53332690018385)) (node (lf 1148555360443678942) (lf 8707745989688981749780) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 8560118002699601379364) (lf 13355835527)) (node (lf 131403384971407) (lf 963886874261880867) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710733) (lf 1117009269511323724) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621353597059760200) (lf 7674593206973476683784) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3556941843) (lf 3309929) (lf 9002893914660080746552) (lf 3556941843)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 1130494775464869902) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114718383) (lf 7231871351402665394188) (lf 17114718383) (lf 17114718383))) (node (node (lf 10551960982613777367054) (lf 13423108168) (lf 13959364688) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 17047683198) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 8560226076996030562318) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727112241161) (lf 136350985904172) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 1130534362313244752) (lf 843843) (lf 843843)) (node (lf 3416479) (lf 8707908119275567382548) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204363) (lf 3326231) (lf 7305739397988488773654) (lf 1204363)) (node (lf 128104447385737) (lf 963869282075697204) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 7527091336166825705524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 1108013062084804712) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3342663) (lf 1062939679261392932) (lf 1006739467)) (node (lf 1482805) (lf 1135030264486920288) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 1130512367248523272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 108860778528776) (lf 7315742763) (lf 7315742763))) (node (node (lf 10256777044239291965458) (lf 3219847) (lf 129754720993336) (lf 10256777044239291965458)) (node (lf 106115288719541) (lf 138550545711156) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 882790749048438804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 108861046964236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 55528894308389) (lf 16912769148) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341879) (lf 1116998271307874334) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 1130511270958104632) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521933496) (lf 9002686729286012026900) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9002902903167637831702) (lf 9463472261)) (node (lf 24741897609229) (lf 963875884313002048) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 1117010367546572854) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 630578720528236552) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 882796792335859750) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 116558836432926) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920481182422974478) (lf 1130481581190922252) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 13429788191944442740780) (lf 9076870015751124008968) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 118208171532423) (lf 95668450910254) (lf 1071964470836396100) (lf 118208171532423)) (node (lf 9150449853405433594024) (lf 138551351017536) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 118211661586583) (lf 747682760361295894) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205941) (lf 7305586271203111387150) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 56628003282983) (lf 900809546275553310) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702584) (lf 7822239234749645635624) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 1130517868833275972) (lf 8523604055) (lf 8523604055)) (node (lf 139104664527037) (lf 7305739396888977145876) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3277107) (lf 6789149506826970382372) (lf 1543626759)) (node (lf 61026049810471) (lf 963880284506996808) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 7822338331533634011208) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927463) (lf 8781325793804024987656) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 3490145) (lf 11140792358) (lf 95667109314694)) (node (lf 31339772698647) (lf 139649252048936) (lf 31339772698647) (lf 31339772698647)) (node (lf 7718232147) (lf 1098963530625744908) (lf 7718232147) (lf 7718232147)) (node (lf 9298226494919463764140) (lf 8707529812508821061644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269899) (lf 12080021539) (lf 13288276038) (lf 1269899)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (node (lf 1549287205854937160) (lf 1107970730551590934) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975031351) (lf 828740402667782158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875298439) (lf 900827139132686376) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412161093) (lf 1117009267095404584) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348696) (lf 1130531063107223622) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 8560181044298291658772) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 101166076067876) (lf 7305658333200028598407)) (node (lf 1433773) (lf 136353670520916) (lf 1433773) (lf 1433773)) (node (lf 59928551661581) (lf 1144052860461236348) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059530792) (lf 9002758780282980319240) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10182981059645083369476) (lf 3260781) (lf 8560181064089500958776) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 109962840309806) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 1130511268139532302) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040927441) (lf 8781397853597086302220) (lf 16040927441) (lf 16040927441))) (node (node (lf 8191210140077751713934) (lf 13691543628) (lf 134154378182736) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 6420241643651337650206) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 1130504672680280102) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 1062927584633487374) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57728185999369) (lf 819750800632234030) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 16846028880) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 134150351650836) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0e05480dea603000c0905293831a016c047c65b252502360468001011d4bfe17b81e6a5fb0f3401883eaa5f7471c41752f9846e0daa942d28511194bde0188550a5eb063432d82e703994bce0c6865d0399492e332924aa5e30f3c32c852908214bbe0278158a5db227446b88f70ced4b4e969884aa5930b7c155927325914bae32882df25924a0c97248f9901221ec47c867a84ab0954126836aa5d3235c42452e78afa126a972c6210cf94b8e333878f0c221be2970d27b11e115461e6862d09fa0faa2a7c54f0af61542906c07d24194b7e272854ca5bb1c5c320861ca5b713fc1f552d9a5a204828dbc3d5236d4b5e02c81210006022a96ac2e725914b4e43d88f90cf14b4695e889aa59f4adc02e92cd91ee022c403c8d7100d0c26336807108390c1e183835706114b2e31a87970d3549de0c59276a593063496152c7831a0b840fa81cd250619fa962c18d03e6072c944808aa587194403281cc882f0f5c20b52c1831a039c16f81cd02424afe42392bd9202206a16ac07708350b4616a834f05a147ce8d28172984b01f48f94bf1825e17442a64beb97e230941bf8bea97e30dd41b7837117e14aee2bb8571075e1f6a95cc76f0a211d4e0c98049035d1d363a986030e99215e4818856a56f193c33e52b58c8a06da959c50f0b194ac605480c4a55f1c5c3a542f38e2e19043a542f185e60bc41b552ad87560c02955c619004d4aa643d88f8819302a4064478da3a20dac38e829c8f131e24305878ca54f06540f4c66f03d14a9606f823101520962951c3d50b4a169c20252a1927621e61a5888910f124d6176893510d3246c434529f8f0e1e1417f854aa53b0be42a5529b89ce1c7a94cc8991213247c48452978152037294ac1970462009a949c2e103994a4600d861ca51f0f3c0348410a51b20f4486c90112194a2e0ca866b0c394a268d98800a50f0d4c2c6483b90764a1648f8802a50746cc4784897912e24744005281924e22de48d88b6a4ff18743d8871b0b1949f61a5887d126221c2491c39507791fde49187f711b6177a1f4c3cd07d149ee48e8896977b0b845de41a38316068a3dbc7a70f6d1c663d88718a4f30f34312843907d11c6638c858ca4ef0a9c3138039034949d6312843d0cf949ce18c88439086247443552718e8e1f12937c12f0ba205fa066c5d3076a1f72065c0cb001e0332936d25f0bbd49ae2d583ef093949a63d785cf0f021f6a933c3a101aa05d291dc395247549963a187330c39498e1bf86b90f7549862f0925f87821f1e46f88e11109159e3d783a90b961f6c33383870b521f1c35192548913172c92d44838906159c244525d8f5a16b439c87c8a4b71ebc1d487dc8a7314e43fc8830a4b3177c2808164a4af16bc3e352558f5a1f143e387170c76187210ec1930086190c160821d03691f9e02783fe8fcb002c3f387e4883f01ec20f52538f5e1d943ed857b0e3d49462f087d3249f24bc46c5221800e0004910441f87ae151c336841ea49b18dc1fe524b832a0bd410981e6a49348744025247832a082c17a81e6a48b0cbc3d04511875e1f62286c50d0a221632921c5d5030d49060ca8665041e079291fc5ab094148f63a0879ea4770dd41e048c7a44a21b23f6c7ed118e157a3efc7af0fbd21be480886ea4730f540c98051004d48de1418186a46b13942c6523389e2157a918c44d108148be31e8495080947a6916867c921f001400091e89027247c40947f18fe2243a916d22511e548ae3228051080148a646b8892a3d303fc8f4855ea44f230c912c91f1075488e291855e88a31144420c66324251fd63fa88408167057c059426f84de09ac1b552218abe47ac1f5521f91ea487648088c6a4370aac618441987ae1062909c3d7083548361eb9212905b48344165219897a485e3fd8832a42b1ebc0f4866b0cde1f7a909c6710835484633781e6a41f06540f4520d92622362905c1030212009a904c5ab0a31481e1eb841ea40b0f5c338841ea407065433881e8901b244c40652018da647ba454c931115147fe44888159202205247ec91311f947f638b8748a3f7169c24e51e9a3d2204a8fcc5a9071647de3d687c6a3eb247c44651f38ce2079a8f8c8d9117724c445d48ada38e236a3fdc7fb115922fe8d788da8ff31fe445f51ef8b5e128a8f6c55f23d722348f4c91f1185479e432891b1049479646d88238fee208c0b247d98f5e1f628f1c67d23c3223448f88f2a3bf219448d8926a3bb17fc3c351db8ffa24aa8ecc6670f0d475e08683fb0a4147564978920a3a70c2c1af827aa3a3065c0cc836aa39f11b42c651cd8f5a0e3436e87c8a3731e9c8dc51cb80d6026c00780dca39321fc8e3c9251045218e4928862a38b0f641ed858c8187030c0d58258a38703d4390851aa3830a4c117c22f07120daa8dfc5a302c946f68d7887ea377035455d51b98b461ee28dbc641080546d641c91b3923a210a070c0e1002e038a472c93b110f0ef43ffc7ff110d1f8e3f188e50bf9216e481885a90b324c442c51b189ca146a8d7c925124546b60ba91ab90fa46a6498882ca34f05d48d2c939106b238441a492f926224ba8d1c3c1105324bc498887c8ffb1ff441451a195e602f45ab43c58b6e17821e1c3c506820f0a8cfc59706e605922f2c5bb072e05ca2f1c46b093515962f285650bc5467635683650b19) (ReplayFast.packedGroup 6 0x19fa9c7c1f505be14ac95f45f3831a0b7c99081f5039a21142f987e4a71b23c433b538ba0ea42740fa9064a71314548db537580e21062992d09b26ea4c949be93879e9a10ac7a7537d80e22472992d37d00e2024400d804526ea18dc20184010b560f549c3865f264a1bec25085830d52187439781510a354e1e849909aa70b133456c5383899a26429c0c78b0f0a0eb49bfc5d302fd424e25784b121254df69ba804526854dd684d937500e224c29bdc46d016535be6b68d6f0b19474e1d591d2a6eb426c20c8930a6c311ec1f4534fa3c24cca99fc443086e421298ad3330c4a00ec47991f507d5424698a9090a667189433d52eb9e9e110c7a852dda5d24bca967c47b24f14b1e3d187170f414b1631e8400a53f0eac181528385ae1e3a938c4af095a3d4a498c931211a10b484e52638af6146a92cc273242b19ac0f251d7a3ae42342119082a3af10dc2159080a33b20540054931888610ac84749258ce2107248ec6630839246e2cb925881e3471407849158cde4a7a071c07301c5244e32892c6920b016c9624903886a4b3a480c651250523be02d933e91db07d497548eb832a4852474c7b3233923861ea937491bf10c49a748d787aa4b7246ac0692665234e3d392628acf1eb493844898ace1222468c5ab23ad1ef63d387bc8343062c0d041a5831606921f2c3cd07c90f9e1e683e687db0f341f641cf831a073a208c3cf0821072e0c681ca839306340e447cf8f521f3a3eac7a90fa91f463d487d08f9b1ea43e647b98f4e1ee23ddc7a70f751f4e3d487d2911310f49b040ef911203ba41bc889106d20ae444882a90e72384439487b91c2237a148c87b05211fae43d87ea8fe721ec3f9480990f6202242fc8d710bd1fbe46b87ee9193235c464489d91ae227240ec8d71039229e48188a6909b240c426471592361c52432c91b10c92186492886090a3249442848a3924a228a43ac93110e9219e4988866909f240442748cf92022452407c913101d1f8648e87e08e2b241438a45fd91de17f2466c8ed0bf922ce47585fc916323a42fe456f91aa15ba43bc8d10add21d6466856e90e7234c2b74861919e15ba271c8b309c5217e45884e2869721dc1a5485390ea0d2a428c87306950a464308290909f217c148422d90a208b2407c84f04591fae429822c81df203c077400b8fd6002a3f4c7e900151f863f0800a8fdf1fbc00547f38fe6002a9bcc669082d4bce03492f286130f5c18449198866246216ac3d705a94ad60c992b4a5371ec494d526f82b649ba92bc7ad24ad499e2e29266a4ef07ec93b47e787aa1f9a917c3d5245d49361ea924ca48f01e492340f382ba03ca38fc7b10e3d08ee0cb823a8faf1ebc3eb47db8f5e1f6a3eec7af0fb907960ca81e483c706540f1447187b211c20dbc193036d06d60c981b48363064c0d841b3832606ca0f0c19503c10ffe1ea83fe880b0f5420246ad8f661ab23e2c7ad0f891f0e3d687c28f831eb43e0441d87ae107214ec199053913be1ed84ee835f064c0d7417f82b605fa3e4c7ad0f9146e61c091b888030f5420043fd87aa0ff217fc07905fd4d163369344a49701e4925524180ea4902934c3af24d103363d780cca40701f4901522b87aa48aa8e6c5af23994dde83190810ca24dba031c06300d23d1a9bac49308014dce272854881c70654071812d03c14dc6106809aa6df10f49ac4211842230920e6c651031a48440e6536d85760daa9b5c67126d301bc0ca820d04e207929b3c7750f3d4b0e2279212a57f01940c6931b257e4b0a96dc43d25b54d963369212a6c701c4909536180764b6a9afc66924254c5631e9314a3830eac8e0535d80de084497f484b90f6212a990c1f526414d6e23684a0a6b300ec93a91e125b54b260fa92c8a50707d40479211a50619f217fc19505fe484240fc81f02414d5e0ca82f70cde078a97fc19525fd22d649288b4a5b70f3431292daa6ab00c4045534b82d6061a105c20b18494ace8e483ba8e330f3c9a540f18e32163407884ee8a27144c95943eb879a0faa9a9c18d03994c860c6865126414d461c5836a83d301e40ca82ff03d14d3e31192b6984b0654612534d805a022a9a5c52b0821309617a8c24a5ff19bc97f534980fa48129a3d1e1256d4aa69548808a623150c988534587ae01ec2a3841ca583019496052518b56146a48fc5b924a123ee48f88faa687088c04d53418c5a140c395533f83e60b84939808ea67b007c0724871926221c41a5481b90362404402533b81ce13fc01d80fea67314042af533787120b4a99ac7170f094cce16f92f288370f5c331845508354cc60ca8c2491cf1d8c473884a8a431dd4183451d8a3a15cc290531f80d24c7a997c7f10e55207e40f887b11954cb63ba854e88070f54201532b8b0615f42a453298c6a1a6a993c6030f094c9622d9306a64700ec27f80e707d604844458817923a205a990c2df03994c561ea804b26294c7e97892e9011f0634047488d911a13fc48f88c30ac54c7634e86baa637039c090531982f20372920c27124814ba6974889ca62f016c045531589321002989c0590115125e24b848f0b194c4629e858ca61f096c06f530d808e031a985c7650c39246602e92f091cf21ec48c4893923e239c2fe41e7832a079a3f8c7f11125244648e8910a613198c22693078c6e1a6a982d285010d)) (q (ReplayFast.packedGroup 6 0x4f9e0288402a7cb00ac32588f901114f8e8f083e8a7c3003c238483d907a06929efc27126054f761318f52a7b70944958531980e64c629ecc63708ae23829c4c04f2711238602588e0a78318dc9e053d7857e06d2918c07d24614f3e15493cea7ab201c04253d380f621029e8c63107d14f0e32b802b27854f3e31781a4a79b0a9c5da53618c624d829e5c10b059d4f2623586aca78f0a4c18248c7918e0c6241ec83d01fd4f1632b805b2787098c044928903954f062268400a77f19c40f251e3a3c60fa29dec03b054e06929ddc06505be4d4a9dcc643036948b601e8427034a48b495b53b78ae215329dac5ff24254ece08591b0a76304a407953a9843e010c03793a8a75f18e40d953ad89fe0faa18ec2a724ee231c18e53ab8a5610ac20853a98cca18e48e0c1e703ca06d48e081b2a54319140da47cfa5421f3a9d3c04508b2026a9d2c64503654e8e3128a54a74309440d9441b80e2106a9a7c7190a561fb63f6889aa68f00ec1e680e7233a4cea987c0711081485603884550135483e91288f30cf120f640a883ca127011422d809aa01f0b7c9674f558c4e19f27a9c65103ee072a252c05b03ee4d3224fc49f0aea12927a8c65d00d246cc98781ca9e9f2da45b7855516c13d36312934723ad3d2613c866b241d3cee13c921499eb33d4295900e9e6b4d3c8eb411b875a0c12051c0e70235018e031806f2126028c9028f4c8147424c03180a3084202647a78f511ea619540a58f3b00ce14ac38c889b257a01bc0a881571e6a3d2498d82d705c6079c3378f549ea33d3c04c83cf00de108433581e705ae05440a58f351e76019c295931b257a226c38c85ed0c9e4c8c7a8845b1e951c660338718a73f1c3c2a88763119e22429cec52b2005214e42b8852a737177c43088daa73319bc0f25395846e18729c9d1e10cfd424e031806f2136083492c920521254e462968762a71f23cc33b53778a2a10127a3c315163902ae055823a94b7296c8034a55911224768f08676814f11e493c406381461084053845508b624747a38f4f1e9a3d2c031865d02963cec29584111136487452a532189fe157a52ac1510abe13fc79a491d923a12bc84d491d8146029c22a9098814f029c48e8f4e814f029c0518421123a3d1c7a88f4d14aa018c0a58f3b0a56104444f884b26424dda9c5d21d11352476053909b123a12bc831491d82ae24729c3c5a90f812476053909b123a12bc84753258c4219da48ec0a714aa028c210909b029612bc839900703ea0b7c99240a7a0de028c22780a71ea23d3c7a5891d26ef055c7a450838cd2481a48ec65103ea49d49b788f11e6a46cc0a38f3b0ac7019499040a782ae42ac84d80a308422474227938b2106052c030818d03ea05448018d69079a3e8c073803b111213fc44588910fc2205490e80a7013e4cec2b1855f06f2165c0b385d70a4e421643a8820911b22344445083a10a07d4838491d82ae0184051844f0842247484e907521060b7c0a59008923b028c227842102960184855867f11e246cc0a88651123a4c84802936f1f194cfe2d28518a1074b3c841532580c24d4c340d1b30d01247683b865112394bae8f583e4a5a3169c24d52cf8c4a0732082c10501e549c6311867ca3af00dc96750a18c5a0faa848c34d06154206022907d8c6e100252ac6510cba423a1f3c6610f2a1a6a051d37507ce028c01f814b14aa41f479d8f4f1e9a14ac033815102ae3cd45278f491e8e0b7c32e931b25a2104283ed39514ab295403780a3007e4dc2807c533214133d68048529201d29560ab937507ce028c0a5815114aa3cec79a8f491ea23d1c7a7938f1e99295684d8a55095e41ca52accf5095e423c8468fa720c607d452a4c6191364af498d4a5591da42449bb491da0e23e8c83b936f20e90f9e84d83e7270e01c448e92ea87cf4dd41f34a4f842a01bc04d43e787ce426a2f9c6610f224cd21f3d39312610b7614c80f28147028c0a5909b05ba0f9c7648f4b1e763d3c23d93991e9a14ac63081511e6a13fc84b8c6487cf426c05182dd029617cc9be815119ea41f402f909b095e42047788fa7079a00dc04f847b01ce13fc1f3888b0fc2293c52a90978b56400628c8583093917ce84d80a305ba052c2f9900119e941f6257908ca003017c0a884af2102423c7788fa7079a00dc9678625013e039c44591f50fc223cc2fc86769f430834037925899eb12bc8034a5b8a5614b484b45f3a136028c16e814b00e20c24492815102ae0c1c52d805f19ea420c84e90a120ca17cc83a4cf580be33d4854906705ce4e4267accf520e23e8c83e905f079a1894173900099eb33d48308fa120da0f3431282e3200314b49914cf585be2c9252dd00b2006401480790010c4a018448045f38c4a240216ed1d700e2247499f908308724272051c14b0be63b24992909b1e9e028c7a8937d1e9a1c0493840a39e7633d49cc8f4d079e019c295864f14b6104444c889b257a48742b085d70bb205440ab8f351e92039c019931b023a1f9416e855f014605d427988370add4e6679d8071061224947aa8f4705ce14b461b8c6d272f0cbc18345f38be64e569be909b27271c0484953918a5a30da2f9c15702a24dd499280450296426c2579007211e3bc48398fa700be027c07380330be6418c037897912ea026c3f081eb0d0323c433fc6810bda) (ReplayFast.packedGroup 6 0x324e6be8ca9192607d464b4ca1994233e46578da503fe37c267ccdb103fe385a657c4b11a0607fc67c4ca1994232142588cae992335946488ca88fe31fc49a04da19a0607f46794d8d9aa607f469e4d7d9b4235f26b3cdab03fa359a6a1c1ff1a8535966b28d8d03de35ca6b2c1f703fa35926becdab03ee35f2648cc9303e232426d0c1ff03e636326cec1fb03fe32426a1cca903f235ca68dc15f02b609c406d42578c7e095c0d94a1d829605443838157143a010c68d8d431b5635cc0f68d8c9a87350c0fd81f51ac9350e6b381f11af9346e021804503d652b4a708d431a36369c0068fa11b62192c0228d9d00524b6c21e888b24f6205c38c8da1277e4cc4902827105ae148c67c94e980be4c6aa70c00d008602040fd8d3d1a2a326c3128d71087a502c291852b240a35b2a56c35306c20b2c6958dab1ae60a9c6e28d2b0af2161c28c8e0109fe2c5a50ec15703d605741a9857906c2161c0af94ad1a5636aca8b82cb1ae607b41538d8d032a01bca7080271b8a146470084ff1439539e22f809aa95b055c0f5815d02be545ca5681fb03e235f40ca806f29c253a401354ad8b1605742c085790b0e057c69e8d151ace07d46b2819500de538401385191ad60f5ca568d7109fe539c6b75517808650ce1299432a7d3190c9f4483d8c5e0ab441e551595c602f458a5513807e026aa88c15d02be065403e8026aa1f09d4070550d80ee1192072c27101c9542e0f78088aa1315349035507a7d206d4a82c2bf0a35540e2e38174aa0318840fb867a81cb057c0ad807501c953fe38485810af2056c2f58186a9fb168c1c087baa9f711042248dc0a9f301f49df53e5888e189c0fe93e4a88f168ca2354f78b02161c03e86710416481ca7ad2ff0a9935d66ba81fd1c2d53ce0ad8186a33b467407f54f18eda1522a77c52b112d53b632e92c0a37746ec57f54eb8c0e009aa64c63d008a1164a6454e987ae16042bc858702a2052c0ab85191a36152c6a18d9d1b42369c27f94e78a5629eaa72c32f29c704d43ba8304a9c305740af83d5008a009aa6fcb43017a2ba2a6ec72d0e3d536e09a81589a4f428497b8d26a9370134a4d54d9802a1872a6bc0bd15c153564018084a9a7184436f54d180ba1042a67c3d507ae118aa66c63d2991532e326867ca55705740af8617255553262488400a98f0174a62c1f90115530e0f9808aa983182436f54bf8a52225aa5ed3d5107d52ee23f844107d1326e64d8051008a324264dcc9b008635aaa45c5bb291552e602c931aa96f0e5c1df45678b5a0e2c2b347ed8a521fb497854b5858206c2a59c0bd02cd52c6085833502b152be2ad8b4a8d9f1b0c367861ca95b0f6c1eb854a890b132c2c980bd02ce506c24254ab8c7a18ec28b54a98b2a511aa53c5d10eea05042a6488190d22202a52c7b329471aa42c6413f89a60fcc2334139827204fc01354a189a61b4c2d784e507de523c28b85e324c9527e2dc87a90b2e2182a4ec4e50a31526e1649482a9330f541ec849a890b164c24254978d9a1b0430e47358e6a1d1430e54958c1617fc3a7549388ce11843319206a92322b42f0548f8d0a104c22f548d8b0615f42a6548b82ea522641685dea90f10ec21c8eb8a90b44e47498447228d51861b89460a0d339b485281f720d1520e32181b6a9031db42e787daa8ff1b4c24d547d83a20c1aa3dc6f728f551ae3c0946aa8f70ecc3ee5479877a51de41487d0a8eb16a48fb54738cde078a079c4ed01e551c6020809aa8df0e1c8fb546d8ae61532a35c135060951a61d285c70fa550ce31f81b290ab03d4a19424790e22154123485d8e760b32134c85d04d1519e31f81b0a8cb1dbc3ed485d906a2172a31c1b10c8618fc3e4546184520922469c59f11a5517e39491dea8bb1bdc95c448588d21212a2dc73b0f8951660ec92aca8af1fbc46654558da21b1430e54538e4246e2a28c3990fa1248e18a8922a89f0dec39487b8a87b0e34a1e544d85260b3aa25c57d0941512631e8402a88f0ef48de87baa88b146ca21c58309415106085851aa3bf0dec8ef87b8a87f21a4418543d8b5250b2a1dc641080150e649787d2a86f13a407948b9905622e2a1ac4e50a9550ce39082cea86306ec175542f81ea0b42a16c6d523ed130690b84c084cf216c13351a7874a469c3e8542b8cda105a0bbc0d50b8a1ea437684c1115622bc3fd8861106e24dc0bb85310fa950a68fb86af0909509e37687d2a3bf477c159542589ca145aa11c873127150863af87d0a83f0ddc2cc80bd283b03f40b4541b914e209aa0cc66d26c5505e32181b0a82b11c42c649298d72234c05e8929114e1212a09c517258b013c9625411809a06baa07c1110eaa0c12a06c07b0831394ea06940f00d2019c729540fa81a39d40328e54a81b016402d805d2029225e02d84330cba022c44b8410a81713fc01d91ed07d5502631c9407808606ca9bec45526f950169e782a9118d500e32e81caa6a31d3c3a4829326a1500612d82d70a464ffa7a4c0751e914ffe0bc933d80e64cf40a153fd80ee4d7a850c50321413cee03a8f3aa7f7194493a53f9805a10fc9d653f790fa0f029f3c64527cd4fd6322805123814fce0268643059206d29f8c04b07fd15162a29206a7df191402884048d571aac11d53ed805e022a9f5c6110c021d3a103c20718494fa610b82c10369))) (q (q (ReplayFast.packedGroup 6 0x4a1c49653f985fe09ea9fad35727ba10129f6c295004d4f7e39f879aa34f16ac1f791a70a2d09a693383a104d1354e1bf859f0d721eec49587fd1aa502a605880a909394c3e3bf930ea7bb4d5c0068045240e1192967d2cf09414e568e8939506d54f4602493aea78701dc23153bf80ea079a9dec5810c3a008c06f53ad852e0daa9d5c3d507ae117a9d2c11902dd4e8630185ff0f15387e70f82d2a6ff0dac8e882330c394dde0a58464a6e34a94a86806b25491c6e38d861ca6c301ac659535788ce117c0389206a68f01bc0f0534187de126a99cc0af04754cbe2e983b50fbd4c3e3bc861ca617139c28b530584664f2296dd1b901ea1c8428e52cf816a338a95ac5c102e94a461cb8174a50f1ffc1e0524f875a0daa924c2330d5948ce41b8d00a45b0c341e1522380924e82908c119240b17040b951a78b06126a8cec3ef2143042c28e50818ed2385a7a9c293025a0c127a6c3ef0a393d0630e8e1b1e6b076c1814e1f86be096270dc7690ee6187208dc2930235385e37886f50c39247e3d4891e9ab716bc6ad4c938892324a642c65d190932061048c809c131944a804e0186ea52a2242c37d090937c602d94c29bbb10cca634dd18c6248b26e6c42d1e99371621c8f349b6301849e1488d887a2232644c43d191136ae32593249b4f188ca654bad8c5e2eb26d2c3af28d536862e391a69b3b07d49fd44a5889212926cac0672755363602d93dc9b1300d49b0485f80764eb23d5c3d310bd138e1e984e28e2b1eac38a429183220a42427c191109d08b60c7822c8fd7063c3f5480f831e203a6c0c37d1aa5350e2e38d429a7b0e7c69e4ced871633b2671c38119c535f603a93de94ef190c53b4d77807a4f426bac069280535ce2cd944e9ae310fc97b4d6f807642822a2c6690a8932463208c909adb01449d24d6b870e51d26b3c21f2811359622d9080924b01f44924d5f80a24ad26adc7ad0922122c94391f69aa71684a594d4f8b420efc8e494b29a8f24b43ff923a9a870e943e848558702168c8e391af02ca21548dc4d3f83a24ab269ec5bf284134de3b487730d9d34ce2e583af0fb534ae2d384d50bd5349e1b883ba9a3f171c8d4892f02e60b8c3e84d1b8b72177a68bc5b50b2e177a66bc6f70199335666b8cd50b1914e629c81729a2b027c019919c9a23177c684d24f0fa1340e2e983b50fb5340623485990add33f62b8857b19f31d04a204cf3825a0eb41804ced8e761f0a671c5a302cd337e2948f4099971db43ce46dd8dba495a660c3b30dee1f6265dc76b261532de1da85d3019a1f6c379930a99670ed49bf4caf85b20992654c06f26e1329602182192865125624684950b1932860188625120505c62e2921902e1326e01786271205325e02d8f529927189448e92f69923013c9bb4c8d88b64c3a644c1f5259d321638c92e9277523e631388f927d93206037866f27e9309640388f70cfd2eb615681a4952b00349094a77842e52d250ed211039527ce16f81cc93931ce43e24811829615322c0c01d25210bd622b94cc84af18c49de42478c4a0fa2105c44b2999066e2258491245505b6024825681cb38a438380e482270144a1940e59c5228740f5815d02b6324c105819b0c7e50cc129804d296a0034014805103620a7c0728113193632a46528c891966189421e93ad09fe224440a921d121a4cec9a08c8d0e1e32dc17c92230285044e0b68113048e05346a9424783ee053469f416d9c0207dc6c44113822634ac70d8dc50c5a091a089c1f729f6345c6ca816d1b010396714820b0c7e07ac12981b1053e324ca5a943300a2013428e8029001a01240cd8a1d0b020d6c2c382f501ca4bfc92c87df0a9a20444e481131a0634046768d0919fa53ec0b6c16d25ed27266a98d471a22353c6af8d5b0c4a4fe427f870f265d1fc6486872a8227015c0898e011b823824a7d93051a4d044e089852d1c3e374469b8625048f4fe40b6d1ff2675044e0ad8113031e06444f989c9152a0df40b687a9048d044e0898d3714ee338a089c0570a3a056c3f88d2b1a66347c66094fb0c9a4bdc27e939f079a027c44a8bad02261fca3f8ca7719b2337c66594fb25ee1c3c3f84a7780ae027c9a38dc51b9a53ec99c9249010d20462c085870a9a00a464d8ca5191232046468c85196e0f3499d84ff01ce027c02f852d102229dc3f0420b8416287465d420b83d6324c50e8c9105ea36341058c2500fa377403a8da109721bf46ba4c2583d6324c50e8c9105ea36341058d73005e380402c85810b0e4bfc70f854d184a20040438421086624946ee4c25a4f624649028ddc85eb05742c0858702b601e417f82f5184a15240a1420b83fa28746488c9303d6082c00692591aea325ca7b8d6c992f12e468d8cf2841701640fe8d71143a3244649820b192e345401683d50892162c2c085790b0e54446b7864f0e32227c4048086992f18f41ea8d71089206542c5815d0b0215e42c3815f009e54440138d6f00f2193c69e852b0e32226c90e9233289210142488464841707f46b88c911ad6082c0a98d14841707f40f5858b0b0215e42c3888909fe222c448927b243a082c6bb92ff26ae01f403a82731ade368425c8d748417112448c8d6d0abe082c2968d3c992728746498c971a86359a64bcc971b3a32a2649ca1d03d650cc3848c9303d6003492c80e51941) (ReplayFast.packedGroup 6 0x36ab1dc0b108e158d61da87af02b64744b1a91f6ac73007c00c80deac6f1db496f56358d92566ab19c2f30a3558c63c092de85630a3c15848e587322392b17d6230fa5048e1b983c0823f048c002811eac5b1ce48e655ffa37e46e407a95feac570dccab25629a38e5792b13d1b92c4b1d54af851dbabca476c6b9543fa38e50fab11c381126624ecb10cd27110d587e1bc83c0ac3b1dd43d049c98b5a2722159c0fd0565586e06f817eac3300fc0635617924220841bc91bf054a46e2b0ac6d30f81584e2e892deac1f46a4497950328d2033cb07561181320562aebc24110e12416219865d120948061ea83d92bae4802b04c5af2c11583e370827aac1b1c5c3c3560b8d5e51bab04c6d92c0f1cdc3e05559875e5562b02c6630c39580e39c87a2ac031ce43e055a1807e0562429c00d01bd0a8e1d695a0848b0a9c151885304890d261bb8348abff1c848d8543f90fe071a693c381287d215e1ca8d268d5713a4273829c84ef09dc35543499042209c438885706920a8412255fd84361e8a49ac39f0ebe24d469e55fb81ee03e43f947b790f224b43db55f98c7206d2afbc29b0e5e4a6aa61c4d3298557d638387a0abe757042c1926aabe31c843ce55ef80860562af6d1bf20fe57ae15691b8abd31cf43d155e78e020332af2c3790b3a03f40b2545f8b4603f4a2f5211873a4842950c5ff0e95219602892a0855f209443282aea87f471c8d791bf055646e2176c1190b820bb4a1f8172a3cf0dd48ded1bd07750ace8f382b2abc71cf430e4e7b8b460e0473d8ce2abc301249dc55df8e0a1e82aeec0210026031aaedc3db07aa145aa86d50d10f95766167804d0599575e0118015018957562e383a502e5574e1c587470b5a1f2268fc3a51a3d56fe0a895beaba300fc6545503874a540a086c3fb021a4822ae7c5ab0946160c28f55bfab7e010c1654d77884235daae6c1f51d013d862578f60ab97104c23255c987260eeaa17c721285d571e31c863505a1571630886090f15570e27295c187de4822472c8e50fa556fe16595af036556f60359296ab770e7c2e1875f0fa956e6149873f0e623d0297cc7b325f104f627285ab07de145a09bc13d026e009a172c39f0b8e350c1728172a75b1ec49d64047808e012416855b78716516a91ac5ab24691aae05786aaa4af16bc92b86c72b3556d638b91dd0e9156ce41495b186e20f02ab3c3ad2acd503e2e383a5235224bca075465875e5192ad7c2cb0c860b3a148c2910bf9493e149924eab5b20d41a555ab859a18fca1055a992721f52a86c92f1a850926a868248a8af0504ac741c787320f020e2c1c7038a515aa13c3a3284d569e2e8817eab4b1dbc18255a38d261e8a8ded1bd23715486a90870cab4317440a0817eab3f19b43c354b3a9662082ac6c7fd12714ce6a868244995f20bc419885110b632ba73dc82b2b1939ce99c836a9cc739cc73181fb1cf5567637987d8aaaf1bbcaab54598b0a15dc28c53e388fe4f8a29cc4dd0b8214e2098c13128b1566e3d68d03019a174c3338f488e8b0e243a286db0f8554fe3aa81112a7d56661659597ab2e20ac4969452ab2f03d4acac381237d564e34187a0ab2313ac3b3873128811fa640787e8a3e70e942e391f328d1563e1498300a6c301b49b05577816a55daa9ac3810b4654d2ac6c92d0f79562e3a482cc8f9f0b643e75563aac63a02ac4cdbb1c4607ec6bd558783fe32f2ac2c6610f0d560e035809b001e036aac0c5011a2955fe2e083a51a7a04648f9557d997a07cc6cd42b7856e0daa3e7c39b05c209743e7557b82960c12abcd0bd1d0207e483755778ffa338aabac2930ede0c0aab9c699044d55c60379398aadf01bc0f3556d884219f2ab5c76f1a0555a627e90fa845f0ec411755678eea05041825565878221f44979426a8e7167c23e87baa71b1d643ae87e327190786a39920303c201e42a755639ce207c475c55618b565112aafd28d0e5523ae2e983b511d5557643f923aaab70dd43dc55598f021f7a35fc38b2a891af6411887e8bdf1afc2f786bcaaaf1b0c9e455558e82554e08582d0aaa3199c3c7554f90fa24bc2e187d0aa9b0c140968186aa971a4c23255498daa33b265bc0cd0dde32da7a4d1c524a923ae4758f49265d551ea59887c9a9f0dcc6a755458da6495aa13c5c3284d550e906854eaa8304cc20a854eaa7f47cc6a1540f9a86503c0b9553d8ae6160c251553b8d2a1e7aa8fc10b052a547aa9cc14b1966061aa95c3992a5554de23f90ecaa6b1eec8ed8ce2aa6715c4a2555318f6608cc1b5552f871206b439f82ccaa5b08640ac552b924224b468f8886aa531a4c3cf552780d6026aa92d4cd237d548e39f868b0f45548634a828aaa3f0494a1b551da68a0562a8dc3bb2a0346ac0b9485990ce21640dd83132a0154661468870aa23168c1c0951102c90bbe132834905dd51ae06c946aaa2f436482482df221d54468ed91b8a8c35184a86c857104d5406a18834904c953ee04c8464a9ef01e40f254e18e920b3aa66d1c90781531e2d59340a7ef46a49fb54c387de127aa5acd6d0a3923ae0f488eb00ea32caa59d1a924cd3d267a488eb00f205faa56c29310a952a61f89356a8eb0d7c1a88365272951ae06b8026a89f1a643d15441852e1c7aa10c2cd059e01340d9540987260f02a01c2970e62494a9fdc7bb250f)) (q (ReplayFast.packedGroup 6 0x1a2c33084a12856210423587670b015c7604092ef080616ac8d88416ae3713c42808403009e3f32ab4d11f0f2a55a4882844d268955a63ca870b2ad2443aa85c02f2a155c661288d6cae1314ac2af511f8f2a43ec88b87912246447c7438d71112a202401897092e3240a402c8086a7a309449e857198f2a1c2c887911f2e32107c2305719a68a4414ab4c701095a448288fd7090f221e5488b956921f6448c88f92eb8e16443a88fd7190c5a1c1c88f847925d54a3e32e928eae33148c9be91050a565c5e0a59028ae131e5487d91170cc21084b845715a20a109487d5713a27210948ab528da51a0692b88c0f507320dd4a92570fa99a467ab86c5551a2d51de1cc85bf28ee071a864d03505be4322ab4d56922455c2e8e39594ad5f16e4b579450ae13109421f8e8726c64412b83c34d069e4d144928300ae0b169428b5703a1a210948645701a1363a840fc910697db11fc1218becadff160c2ba8516adfb1724a1a56fb8b4a145cb7cc57b0bd551c6b1e9470aa275aeca8952eba5d6157ab7bc39f1a1316e468456f58b56145ab79d09b22fe0aa488756f1a22e428c0fc8eb0addf22b42ee56ed8b4e4b9c2f5508ba132109484556eb870e1f0ab74c5a523615b9e19d95a2adcb565497d8172adc716e41ba83990bc2236446d88e3125e46bc3ff94510f720efc3aa8721061a1e7ab70c29306464f2ab6fc6d32c015b761c39544adb7198c20b5479873251e2b6cc68908bd5b5e36393c8adab035426056d386f20592b68c3a31a2155d61929574ad9f0cf4a274c9b83fa326a6eec02f1bb913a61b984e8a4af0e3492b53a5873a4e925d6c0391759151603d8544ad9b00bc84d4177874a05da991c3cd264504161fb8105004d5afe1b996be9a8f351c46954398b7250e42ef4c1787320e541c98c16ad975a74b3b8e8d08723aaab64c37f0f715b1e1be8166a9d704d499654b582161d04a5a955498fb533ca75846689d30df42744c6998fa31bc2aa8c6898fb15642ad8c7cad8b5b0452f855514b15b0e336878eaaab0ce4aaa56c18ab2156c53d56bfa566059a9d8c10127615af63208404ad075a0c55956bb802e0034062482d905a1782b5cc6710c395ade17f8548ad6b07f40f790d4847308e43564e1f9c3e0ffab4fd69d2d3d5ace1b99260ad3f3a34b4f8eaaad63160c2ba851aad5f599449c4d099a121782a1cd43911b15ab62dc9450ad570d5c1a682ccad53016c48956a78b720e649304bfb8732247a5edc5950b262f6a274c38117f504162748104ad4b4eb43c3524f82b6493aae9c6d52ba55a8e0258402ad430dcc0b3569dad3a44ec2149158ad3f109c74b569d886a110489341c786ea071ab4dc04701914ec627693b09037206c08e5699826a563ab37d66f15a55966b2c8ab0ad2f48ac1fe87e70c820b42b4ac6350c720b32b43d68716955a4e31b840298a716542c88c52a35746acad8569187324a1ab47c8bf0f71387e0288e1e9a2316e468854d38c06534ab46c6cd0da61012b45c193032a089ab44cab11b022af2b43c4cf16ad0a569088a3e820b0a5408253b1852a4ec2a60c5ff29815a161cb83c0ad072bec9088b04accf0afcb33568186ae4a6ab3fc5950b262d629bfc38926fd59f627587770a9954dea9b910a97f3312c6c08bf8acf71ae473d54eba9d61012b3cd1c71b0159de8a7916d086a3a82b3ac63d07f959ce1ab834d05a5522623f8bfea35b01c4021809a905b20b40b9505f8b7652240b94e83872e46b2735c0bd1579399602195269cc739ac7418e6503e207f47314e839cd607fc0fa8e629ccb39940fb905e9cd739ac74181ed03f2398a741d0b703de3a0a735d07720ce07cc735567182f20562b37c4cf15a939a6b378e6903e207f473c4e699cd207dc832566fa13a3aac0f790daacdb19043a44e1f8712012c0278e1eacd704bc2a556698b2a164c5d549f986e20dd44fc5667a4560b0428e4c4d8b2a164c62653eda3a24fb41b5566590f61782b31d4af16c1598630585ff0e91562e0c981992b15597e390928786ea4a1caad558b8c32181cac5565d8b760e5cb2dc5e1105a05d2b2cc8d3158d2e161ca923b2b622e12a18c39b28615386ad794e0acaf0dc41ba8af4acab16d429a478b8c2e18343c55653a5f64842b1ec019001a043a0b7c3a102dd578e39795e2a39336048e495b08e3b0ed438e56018b5a5802b05c4db0aa5219e2bc960b01c90ba62d692650f890abe07e82af2bc905be8d4886710e205bc12e82e88f1b325c94484a481b758f406d861c84ef09dc3c64853801e214ab28c00f001a037238dd1c50e36163206dc5810046036a7d7cfaf1f8a07c47d154d9a7d2190ca6c52578db61cdc3e1471d82b61ebc8e89256853b1c7414e42ed851e0e74176541d86f21674a0e49358b5a145a1a4c7412795091608c893482d30d241228168ac9f055c231564d83e23a8aa08c72105651edea0b94670ea6357ca0895ce85430ddc11f82a905421edab25d41728ce1f0ab24c28f0565591e1c389c891d3529447456438ece590ab22c7670ee25152b21c7710d9d49fe336927eaa7f08a41bb88509a7f0dec3de41d1875607441d285c71a7e54fc18146dd871a1b72175c28f0726572444082eaac8346acae4563f83a20cac67955eb9a4e20ba8dfd5eb237d0ace1bc82b2a6a319049a842b385665792b1ec0210036) (q (ReplayFast.packedGroup 6 0xb8c18c933d053e357c6c14e53853e23ba2f8c21b043232ac64a85f1191d23562188ca68be307ac96a91b311e2211c46782e10ca2086433c85f10ec614b46534803843608640f588d5100632ac64a8c8f197219442b1866d23664f644788c9d24ea329a401c3d70f6616241b4857f0aee064c7298d8f1a82366402c866d24fe4f643218d831b2e4cf46c592d71005394e729866d1c4235842b18849100e02342248e0ca67b11049aa4e5380b60f5c3d987b103264f6430e861f0c86394c99e865100b627cc33e8d491aba354496b88f2a67b394c6e38e1d0062022c4018e0325af47d46b84e539ca6371c807c43f1c05394e22484411b85235610d836306ba0c0410c81eb267a4f64af08e5325ae23546558c95201e327246ad2d711aa5c5a96bc7b10f5e35546b08d4b1a924e643c7852308224b8492048d585be4b5c46a85631bbd4b5e3d887af108e212495e880725ae022c29180310f1e374ab8bcd8f1b0a32846c1533d8432086c0f58649267a363c64a8d411b0a10d4b8d971710015c6e21a808cae2f49ec38c8d8aa67b0864729933d05be358a99ed33d1bd95c4e3108678ae1311246ed533d83d619249a991b311e22124403884710de17fc10d8219050a5c2499e8cab08625bca99ec21903d610d418c933d053e357ab84c21903d619fc655831901160a7c01481b6ade7380c21a8ca6ad9b375c2148cbcabc357846538ddb0852370aaf0d5e1193a10cc6de55e1884a10fc64f55a99b5210c46d15579aaf2109c2188dc2aaf3376c21e8dbcaad3052c6aa551d8cda151c3c7550b9b4601a46bf545b9b0e01a46ec54458cce1be29ecc7b30f62064c1ea86450c394ea631484fd08f20f929ccc64f0ca2361299ecddf1b8e10a465552eb8c4a188c6e752b7a7ce13449f752af80de010c104809aa4e71904b7452418c4a109c95b523189fa18b4395517d8a5219643b151238ca219f2890c791255d447e15f8752943b194450e416f872e0dbc14783bb02de21f2882c5c70746499c3769099906a56a2840c3970b764982814c38b0b52516a7ffc87f110a3cee8e391af10f63c7e48d91b8991b0b04af040358d2a00d2435c86b191a3a7a41dc83b279d0d861b0835b0601150e2a1942a9d8359c499e4e61a4e64bca01ac0351cc2013c02287950e161084a8e8e819d023b048af842f22ed3b06219844522ad3a067588ea908563a7a738d57903e607b47384e61806a003433084210e16484c436c86d22ae44bc21b915e9bfb0a9c1548ffe93b70aa4421c501176d00d601a88430e16276a646d12f087e457a4edc9db1d263ac421b8ea893b7276c222843f2271276e8a1843b22ed210e3c8868b091e00d44ed8421080610042d588431d62463c8af9231268a437c82881f305be1c1c64684c72e3e5c64851802f2809210e210803513b6210c2228c8d8d16100c20085ab091e1e543c8870b0e0e455c8bf971f268a48c4b8c951721b25b3484d81f32809210e3458403080216ac24787911d863a7c91893451d02398403282df0e161c1c380971f1d825c6432b8e71055207b418c884326a5276e4ed842b08661c2c75449db9d6210bc814486b90d63ac4214914290d710942198e92806b00d4435870b10db21b48a1842322ed21b6203842b2e2521ae01a886b225e457c21b870b2e2521ae330842126c500d6210886b10da1a2c2008403091e1e4490a8a4f2126549c8688f7322d63c7c02a806d20820b7c4ed8d67191a00d40f6940493b7123c16f818d1e3e16ac34587910dae276c0f68c8d2bf21c2c79d49dba2d6276c0da8c8d006a50124edc4f1053e0e2408596e11fc6276c0738d1490db21ac4369719191921b6210886b10da1a2c2008499091e1e446fe823d242a293c84990d122d6459c0368629055241040d08f7b85be231a6fec42110d621b43458403091e1e4490a916b296a0aa4566486d90da123a646cc8d213121b690a8a4f21a207b4b8c909890d71084345848f0f2a1e446fe93d9210210ac8bf8f7b10d65c6484d486ba7b221b4527909300da4124a8b852b10d542069ec91770e0212b48c550298e1645da6fec4210d16100420187910e1616ac3838151288921b60f68a4f21b121ae0338dfd1bfe0c64436886b244a46cc40b88d50242436400193a9279e426a7bdc29f036a5bca7b0cf7b097245f279dc4a10b0633e2247c795222e447c2478f3b1d0e3234882842b25d53cee22292ea891f1e542478e872e2e1e5488f848f1d0e3234882868b222e1e44891845b2e360f543308f61205201bc79d5029a69e197432a90bd22420654ab7908127313d8610a8f3ba17a19749a7448f8f2a55a4814805924823c2c01580870f2a445cab49029091e4414295911f0f22448c3458801100a49ec90e928f0e32157c85e86552e36448422b8699221e3cec7b052418f2a123c882911f27b2443c7b08795223e4f6488791172ad240a424791050a561e44891868b24825c6cb8488c1119649ec404928f1b2a023485e865503d63cec89052418f2a447c88b95692052123c882852b00b21a64a8592412179542e947889f1012542cb8c907e891f1e5497586610f221e54345911f2ad2113404092ef2782131cb8e84031b7236ecb91848f2e42144ab91d11f0d1611343c88795010255a497784030cc24f04b8e850f0b5636e46dd971f092a5c862a18416ae3f) (ReplayFast.packedGroup 6 0x4f9c11e890524fe0a7c334847309e24d546bf8d991b264fa498e8d9711fe1c3c3f8419b9b864f643348e0727b2192433c922b08e602346b6823d11e623ec98e808d03362f0e0898df48337066c70248b18e1237223b1cd8707ae101c21087b30b120da42bf85770326187c33a8621120a49fc9aa8dc3011a0d741b1886527ce1d8c1608741060636a4706887785c22f0a3d2cd87122610840468cab193a35b491587a50c421b5c65647a5922632ac43b87a50bf6361c64e93d9032619144828c9508424f9c2788649011a219414f89131956403c47f88fb121a23cc33c81f50e5632641608cb48f4b064c6c38c9d0c8a241464a818d27b219a4658857f07ae15dc3d9858906d249fc65c8649011a219414f842100a2244c65587a51946066c8078cad11fe23f434e886f11621c3c65a93e9193207d41708318a01f4f643348cb1245611cc0468d6d047a066c98e8cac9b0f361c2208421087a329c7a8c08d23593b06afd85fc9b0f0234489900f195610848d64913832618e407749118062029a482c7b30f620f5cb5c42178b2a5b8a046c205042e023244bc7b10f5e567a449c4271add21de65187a58886329a3b1c6210c46389c6fc819b1bc91c5603b80de8dcf0cd46af45f19c0612e46828d2d005a241412d8ec08b7b1ec43d787850f0e148c16b81a88393148c7018897097200a40158d0527b6336a046c08d0436388a0d4d2dd251d03be3d987b107ae5812046cdbb0be208640f5835d06c602340d48c95193a194431280ef193e16f40008061190e107c1818cb905c219e410c8cb90c4a19440f587b10f5a23cc47891f5236624440e4825b27fe148c3b18ca70e1e10f49b78cb507d6322c32194c08193012412880c88b7b08640778c9f0ca207ac3d887af0b7a23c48d9808f26a632e416b951c8b7b08642de40ef843207ac07785bd9b3a329a077c625084e01a44808cb9079a19440c681110f4a1ebc47988f111ee47d48d9927b03964d4c208825b05ae0b6429185bd25c632c425c84b30dce321c449807326063d4426f8c83013a00dc3f783eb07d21664680887701de35bc38a41a9811a36ec2f881eb0352328421a805d1b06244c6e9867f086a017432787af11e246cc93d81cb26a6104412d82d70a464b8c6e584b927fe33fa0d4c08d1b7617c40f581930352360c02d8d87122611246e14d879b7a1ec43d78dd319de151c33693450c3e1e3c21082d7039906a66dd85f103d6189422081a92802361c8fa88f30cfa448c9cc841f1b31361e0f58dbb035211043128d87100e23dc89192fc9b0f07ac6dd81a91b0e4bf2a00c4410c4a193433e88f311e247d48d9929325fb365c6b88d8a83531104312803103d61ecc3d887ad0c865004326867d11e623c447b91f52366201c97e83e9252613c423987510352069c36f8d911ca6022c6628057019233daa00c643088218943d985890f620da42bf8577032652ec1eb861d24fe192433e88f7100e5002a60c4f105921d42a5dc4410c4a00c46c2912311ee201ca5d8ddaa80336646c3c05b267933be3d9858906d215fc2bb8dd31b7a0f5c93f408d9b760234a0094ef19de10d40f58d87298200ac6128df0a9df33bc28a971ca98353bc9ec87ad0c42188c6708e2704a21264a6054ef83d636ec046940119de361c21a971b2245361e9ec8d8b29de00ac66282511abe526c6cb88df11e249ec48c8d990cce364c25c84ad19ee361c249969aa9df5c5c48182530c46526c6cb4cef886a01740f58cef1a3230949a64cef886a01749ec81eb19de5c7c21a802d1a52349498f8d390cce12b46984cef886a4f640289721005a53bc694825109264c7c0648d3919de199c25c8d30ae4310d402e971f984a022ab8ec4070c8a01443398219080a4f9c2698464ae2f36443108902a9df00ac0168cc2a803023410c8dbb0be23254034821927b219240f58ca708624c7c65c8667196212e433f8c8711e246cc93d92f303965004208408d843232f46f6808d1b7619141ea87b30b120da42bf8577032649fc97282531abe0a7c6cd88ef1c694b966c8919b1c0a016c2248912811b07ac6dd971727b215fc322819307aa15dc3d9858906d249fc310864925ca53bc33c8d8b11ee112404652e5a7b21924706844925ca5c6e47b808d900e0232b8bc1eb1b0a5c5c47b88071bb611240465717ae123822a77d2d3252552ee2248df0a5af00ac0444da78e1236ba2f8c21903d6086c2f88c991afe36b46a2805b0ca2369c6db92d72976367c99988f7100e4cf2a5dc2191932086c6d692d70ca21ecc2c483690afe15dc0c983d50c8a49fc6d194bb11e249ec38c8da8a97715fc0c983d50aee1ecc2c483690c8a49fc6d182191932086c6d692d70ca207aca778db52976094c9728daea9df237c6d454bb8afe064c1ea85770f6616241b4864524fe368ca4d8d1d005a53bc6d452d7888210d46cf8da30cda4f626d3c2190be232646bf805b1a8a086c6d681eb25aa21248d9880711e20a1496b8da71b6a526c9a68d1ca5af11246d44e5380561884a5d480388fe0fa22f8c21b03d6200c2f892d71b1e016c9498849100e394c6e38031201e022a729c21b1b1e0a1472952d7900619342f881eb050a4b5c33f8679088e110421a862126aa375c729ce531abd4d566c38d831b0a066c6c852d791e223d447b91b310de201c9498d4100b2))))) (q (q (q (ReplayFast.packedGroup 6 0x373c33e88f111ea49ec43787191a9222c42808d21028e118c64e92fd1232534414f82bf1ba6148c6cf9399063217fc94148b19b9e16142bb8517033602341aa8363179a118c0a38d21029e22c46cf48939c2616142bb85170bda193c071870b080e066c0468ca11126243c5e6846302aa2edc46f88f126de49ec38c814f1a252ede3278d351112222c93d8719029e3572487c4fd09fe32d40aa8d34912717b40718e131942193c0cd889309fa13fc65a8d35028e49d46ae88f124f61c62449c5850aee145c071870b011a1e8c5ef45ed81c6384c3858407033602342bf85770b0a371c2f685171c3a13f45e684631126243c0a3854b1aaa14ac5ee490f9b5a38741aa83631a5a22c616782ab176d17b63858dc701c6384c203819b011a4fcca2c8d2d09fe2f342f6846281c71c2c0718e228f4b190c68240e38c9e038c709819b011a1e9464e81f71b061c0c3848dcb1b9236ac478927b12321c646e982ff1a911e963d2864f0e16384c20380e308c602343d887ad1162243c633c64327e60b04a2c8750921f1c24709864f01c6243c7138c931959243e70980e30c9e243c6338d8b1969319e6498cbc921f384c3818cbd0336243c7168dab11e647d472984b919c235f4685490f8c9e324a458cc990e12376c4588c931b6922c60cd808d0b1215dc32193f32446516468e84a3116233223d2c64f0e16384c20380e308c6066c04685890aee07fc0fa8c9d192a4b7438487a50c864fcc91194591916128c64188b189fe11fc62f47a5993a0c3420384630aee161428b8cb509fa4d3c6338c8f05fe1e7a071ce130e16066c04680430f4a190c9f9821d036617b40718625121e34740fa8d190e123e841288d2f1a62330c6d5803727c5038e046819b0e16384c3d293f3043a17b43278d9f116207d46c18fa11b9636ac478927b0e3212e46a48cff04e2038a487c08d03361c2c70987a527e617b432793a28bdb371c69684ff02963554295934f0bda502a480c529121e1fb23d2ce130e16066c3d28dc71c3a55a4316852b2816054469648938c5a066c0aa8d2d10be224490e814f1aaa14ac99047a59c26066c32792eb0f4a373c44987191aba053c3d28e130336193c9758dcf11261c646ae808d1b6a07d46cb82ff0e123e847138cbf1c59224e0cd8899113a47d447b885f1a6a05546da81f51b2e1c247d08e271b5638b23d2ccf10f4a240463d819b0c9e384c38c889923ea05544494c7b9c26066c3278719113a23dc2c284070afe04442a587b106ba1ebc1b183010f1e199c63d81f51b6636ac6d34c7b9b0613f49a7490199e24bac480814b14ab35040fa8d449203193c709819b22fa053c0aa8a551a251e9667892eb1c26066c6c387a509fa374c6a4814f12011e966788d871c261c2c3d28c7b1b3245f60a78d489b3314a40cd917d118623048fa927b0aa200049784c7b829e35823d2c57f080e16142a485770a2e1e7c3d28c7b03ea14a46cc517d8336157a6c3ce1325d6193c0cd92ed0e3133c670992eb0c9e066c04693d719e21c6444d88cf1b0e13f42808dd31a421c3c8be82d705c655bc6cf85ff1c19361e0cd934e99e3384c97593d7033633c40a78d611a9213f429492210fd933c697593d719e11e962bf84070b0a15246db87a51b3d33c63858e130f3e15fc20385850a9215dc28b87091f42361c65f8e2f0f4a372a65fd2eb0086066c046835506c636ac25c869d11e623ec6788147059e06d40d785ff047a09449b486bb197e11fc67f4cf186ba0d8c1828cf104e24d1a9ebc64f1c26066c046866f05fe4f5c38c8fa126d2356425c8cf0a7af193c0cd92eca7a309440655399a3661ecc3d887af13be2f5430e866f0cce360c6e586ed1ae9235604685890afe15dc2c2870911a94d563d887af0cde0bdc3c3500fa01e19ea97ecbd3179a1ca45da52f782aa34a246ace0524462352971c30303e62ef2480cd831b3e01a448052dd8e1232b2949c14f1979403e65e81f71b35224e7198dd7112634ea706c04d27ad376e6d781ff195936fe3848e149b1707dc6cb4d878b0a15dc28b857f080e15247138dc91c0a1e948cd4d5183e64a4a682c08d0f621eb49f994590e91235623f8cd48fe3375c70992f71c651e9627e852918f5066e210819b0f4a1fc491595e0901b02342c48577093a05b424d47f18fe202349e8808d0b1215dc4068d6d093a1c14251480d8b1215dc36b870b09411fc63f887a5033632ac6ef84332de51fc63d2819b0fe210d4b8447f191aa327a3d2c19b011a010c3d295f910ca1fc4abc8dde8fe3066c04687a510ca010cafc87f1084e20323f8d5791b8d1e960cd84210fe21e9447fc76324551fc60cd88ff0fe2241e3858dde8fe31fc4036819b1a9601bc6c2808d06ba0d8c483830d03ea242e16f8301159d23fe3f8829f00da01bc47f8431120e362c6a882df03ea3982483c19b084215dc2c295792b524f9c10e950491ff1fc4035870b0e06341425c8e18901b109470147f1811a010c3f1c42101351e963d287e31bb6108c6f747e3886e10946ec47a59b7a36fc2158dc283371084046819b235a1e923b1c08d0b1215dc08997190941066e0cd86799226388a004c90712161f8c4068009017d066e6c38421088e11243b1819b03fe07dc33c920d1b0519e61eb8407011a1ecc2c483690afe15dc0c980511ada191443293d92456) (ReplayFast.packedGroup 6 0xd8c2c2819308f21d243389331120a190c28b92591c5a381c27e920718ee081ca71475383262414321808d266219c4903820726ce31da103c08d0afe161410394f48e93066c3a48d930296055c6ac88ed1b651d2610e84790c42366c0c987b10f660f5c334861d0c860874263880d011a19443a4830d03ea1e8c5ec474983261ec43d983d70cd21874321821d03361d2448e92788e93066c01d891d03360f943a484fd1a6a05543f84749a5ee36a233dc24707ae08740cd808d0f661ec40c98cab19623274334861d0c8632d433d932511e647d49d48ca68cf732ac3288c950cf301f492c45ed88ce2f2a123c21d0dc21abc263870c843b08746ff80e3048e241a2a8cda306ba0d8c33086651bd24b8c6c242478cf208766eb8dff048e038c6f6821d1979091e12382bf81c637b2123c2471bfe023415f88030e0638b42f68d930ca215422f6d33105ee38bc32685519926381a1f0c1f700b6287215fc2471bfe1c0c6d981ff07ae381c0cd808d0f661ec40c982bf0c864fcc30e8d310c924d6215fce071c5a4e4c6b842479bfe17b415f87490c960f8465e875323ea1e941f0862101c6066c0c987f103fe19ec47888f72366201c1238dcf0c8624146778d511b05091e310819b00620f8c12385511c16190c46a4551833600c4123847303fe22246f8933d00ae154467080c91a15154604681930c864fcc2a847f1811a367c6d48db511124fcc68e47a59bfe0f843a48cbd0ea6066c3d247538c9618840cd938e8bdb0afc3a4864b07c218840cd808d0ea623cc47891f52366200c2f687f1193a32d41f18d6f190623d464547f1900647d41f08621033602343f88d8d1b06365c1f18d6f198a346447ac251223d1fc61f091f51006066c3d286211b2e1fc412d8c96900702343d887ad18cd1fc66e78d0b07c601dc9818ce08f4b47d439087f08ea70f84310819b0ced0afe3a4864b07c21884071819b1b7a327c3d2891d033602341f18cd104a232343a98de5057e35bc69147a58062192c310819b1b4607fc99988f323ea0f8c1238cd108e64f423a4c0e31bda0876046821c8bdb02342bf85850ce24cc403e820705ee54222a8c9051a310f8607183e10e1237821f0c9131b7e0f5c3d987b103260f84334861d0c7e38aa1f0c08d0e123724712864b043a32b401883e11b92066c0468e050aa2389c9f9936f1a5d15462a891e124e90f86384808d043a32b4018819b0f661ec40c98ddb03ee36443389331248e536416b82f71aae389c8cd8e050a5a4e7a10ec4532359038e10e80e31bfd08762f687010e9217b410e80e3101a101c04687b30f5e1e9471184af1006032466281f707c2320a401ccf703ee07d4643815719f51d2671187af0f6617b43d28dd7095e475c8fa88f30e911e96139866b0df11d266eb86250c9e038c203819b011a343c1f0900e8df720342de45ed895a38c22dec7b30f5a18fc12986de87c3010c03594e6843b375c071880d033602343d987b103260f842f68639043a11e42de8bca843b17b431c821d01ea038c0cd808d03261beca2c87b10f5a1d243a88791053e37bc6fd84ff12011bee07a87b30f6215dc2c2851f1bf2200c28189e50df517b61f0862b043a00ec071819b1c46193c33d931511e613fc8fa80a71bdd0f860718dff043a03d40718407033602343d987b1032651641f086430f4a23d448184ff179a27942f649038f661ec470186830d26277c30e48f5811a16242bf85770b0a193c9b78dcd02db38140b68cd487c3087407a945901c6101c0cd808d07c219cc22f8bcd09fe140c70543e1843a03d4a2c80e3101a101c0cd808d07c2243c2818bcd13ca117c481808d0f661ec40c9816d0c7e336c37dc6850c390f86046847b17ae140c71388f50df6387210ec08d0aee161410e93f30a2e0f82487c08d1c4e05b467045bd93c216f2401cbcd09fa37ba1f0c3e1043a038c04693f31bf2101c0cd8def09fa2f345ef86898d26117a1f1c03710050f8610e868908f211ec1f183e0920718e4046922319b90f8e026808d0c72488c046943319b90f8623d8479011a066c4878bcd07c20f8c0a8890319b6320c02e92cd2481240e046816d1c2a240c656490f81c6101c22f48f5895a38b2344c08d01c620344f0819b1796101c3d987b10326117c31c85bd8c3a1a245ec421d81c62034203819b011a34944588bcb28b216f45eb8d2908c213f410e8d349163023423c847b112734bc0b68cc28b7b34a468e80e3080e066c04683550f5a0d8c0c994590b7a190c31c95af1a6a117c97e45bd880e1ecc3d8857f0b0a16f42a48d390a52279c5e78be10bdb5b6430e45bd8bda516420387b30f6215fc2c288930a960bfc68c85bd251e34b444e88f71b3916f63d987b10cc218742de89e50f2213f469a489393ce2f3c30e866108bd17b62918d250f661ec43d784ad1a62199c30e878513be0c6634993aa81c7023470980e30bda193c18c93f311264dbc69d48938632190c3d887ad1c2602349f994590ea20b042f6864f01c6101c0cd87b30afe16140c98d211b3e224c2a58d4900ce14ac38c8c8513ce226c6c1861d257a19bc98d82e31ba5224e18c86431c2602349f9819303361c2c0718d210296101c2318c9d00ba4d34400927b273224646e943198bda193c0718e130e16101c0cd808d0f6215dc3d687af0b0a064c28b92eb1126)) (q (ReplayFast.packedGroup 6 0x16e42f0845790aa236a1f0c1ff03ea322c64f8c95120219bc65c4247843a017401680e3011a00c4432819b27ce1d04ac38bd0843b0174046803110ca038c1608051033615fc1ae857706c6161422c8e65255e46b404d93e719f201b45e89435060229540bf8c6d187204645d3405d9c260234018886500a2066c2bf85770b0a017422c83e101364f9c67c806d286a31b46f681c98a56358a02ec02d011a00c443280e305820a7c9ec864507aa066c3d9858906d215fc2bb819300ba0724489890524fe32ac6c788ef1c41072664f8ddf08ae154202ec031043a00b4709808d0062219407182c127e64f64324829f033613c43a0934f00ba115c6968cab1aaa240471086670cde38646c781f31cc2072416b85f080bb00b401893d9011a066c5e88e230cca55f2016ce13011a00c443280e305824f640cd805d193200b46d689130cc2199422b85511b6e542c9f384f10fd90176709808d0062219407182c127b21924028819b08b246b404d93e71b4601b4278934f1a8900b6046803110ca038c16086450336064c64c802d1b4624142258d7f27ce07dc3a08bd0805b023407193f3006221941608d1d193200b4709864507aa066c3d987b100ba091c6db89190fda227c44e84f1101223dc9f784a5011612446bf8ddb251636ac6d94247811a038c9f9803110ca0b0468e8e1327b2066c12342bf8062135426b922a848f19bc6bf84a503ee3092071c08d006219142bb858501c6383428d821c81c700c4071821da7ce05b626993ee81c70234018886506aa0d8c9e54081857e020401893d9011a091c0b6866f0bda12b4046803110ca1ebc2de816d01c61e242c2857719f1038e123803127b205b433787730cda087407145bd80624f640b68771011a2b6a0b6c247095a0afc339803127b20234432819b0afe161491e85bd02da2f845e884130a9105b6046803101c60204263863911fe044c227816d1bc118fe1c094468c73091c15f808100624f64046866b0bdb044c6c881f51b5d16f631c85230bda16f231cc08d006202040898e048bdb038c018844f26e916f607185bd0a5614a40a58d608b7b37a4296814b1a9512b6263803107cb1d8c9f743e38e1e4bc494c872a857f038c0408031011a0f8c22d82be87c7131c47f803087c300c42278f50857f044c70a40e381c6091e26380c9819200c2071c0e3010200c432283d5011a1ecc2c483690afe15dc0c981131bc232b46d78913120a49fc9728e1481c70204263803127b2023420388ff0226038c0b6c4ad1c49038e32f846481931d8c06493ee81030204263803127b223fc071845b1226197c64f84ad1961038e04680311ada09fc07184c70ec64fbc47f93d906ba0d8c064846502da19bcabd934682db131c01888ff01c611943b193ef01920234432835506c605b41a4821d8afe0d743d783630b0a052c18082078a961e220b6c031098e1d8c9f780c9011a038cb8c8865033616242bf85770b0a48f45ab847d19a2336c6628ce519aa33240fa931e81c700c4263876327de0234b8c88ff0102219432283d50f6616241b4857f0aee064c482927f089e32540648c831956326491e847d03ea2f62040c4c700624f6404688650c8a0f540cd87b30b120da42bf85770326020447f97190ec61a149f784650192241493f923d01c611f45ab40e399b6331467296a919910326018864500a202342bb85852a0d022671884ad1bd900c615f80311226038c040821d098e119c9064031857e244c711803101c60874263880d033602343d987af0c4202246c181f71c120f84478825b236605b423e8ccd244603242ff8cff1b1a1be46e5416d857e244c0718081043a131c406819b011a17b2044c19b01c600c410e891123ea23cc7048d9a80630afc48983d701c6066c3d987b1032618fc6e48e15006205b471286690c3a190c71382071b2219440fb805b0112201c47b9270840f18fc15f816d1c4a023433c416d8c7e372415f89131c2a038c0c9864b02da364448286431c4e324c702416d8c7e08740b68dc908f6337415f89131c2a038c01884c7101a066c0fb93c50192341a0b6c0e301020afc489821d098e119c15f891301c60874263880d033602345e585bd1c2a07dc9068d9081c705b40718913193e359c11e8dbd0c720874263880d033602342de92231bc23344315847907c6223c47e931d0e02378a0b6c2bf043a131c4068207048e05b42de8cac82db18fc0b68cdd043a131c40693d082db05b41f2863f1c0a064c3d887b307ae3894334861d0c86389c27e867b0c4a0874263880d08f6475c8fa88f300e2066c33b86510ea6364231fc21d098e1bea1f2c3d70f661ec40c98dc91b9618fc334861c82db0874263880d02da16f46e4416d8c9608740cd808d0c4a19dc47991f523ae05b444483e5121e4fcc449416d811a16242bf85770b0a05b21f2c19b0c960874312867711e647d46b784fd07ca0544458467b811a15dc2c2945927e6145a123c207043a131c40685bd1c29081e1eb821d03361ecc3d88193048e19ec1038dc71c3219a430e86431c3a380c9d48891102a052c0a881571aaa34b46d682ab2675081e1038dcb03261ec43d983d70cd218743218dcf033602342bb85851b86145c7d08d8302ae367c0fa88ed1a92051c6cf835506c63484ad782ab1085081e10e8071098e2034046835d0aee) (q (ReplayFast.packedGroup 6 0x2a4c1e28aad073216e43d483d729d628dc0898a650cf227a4189859107aa0dccae4887d10fe24bc8e387d3233e13cc27f8875096643aa3b1c3d5154a1bee3a090a08c2f20ac68043e38ec61bec34983e30b52200a1f1c7630df61a4c0188aa50ec60f5c1ea84d708c21bec34986050c2e1c1c8fb87c102a20e2c1f1874e87b30f641ea947e900700c455247f18b521fb62e585ea8df71bec3b1c11312f51d4e2e485488e9300c453246fb87ae0f5426b845e857f1d443d1421f8b92152a089c2bf0842007400a809b057e055c37d81130e9207ac37d82bf07ae0f543a9912f087a052c0a8916520823f8c10f821521165c0c1538f7b04ad1d4e0f583d707aa109421891470296054410a90351fb653b4b81474987ae0f54b8a43e387aa0f6c99f41138df61564291811307c62a6c27a8031153d1bee15f83d50e921d4c3b182230df51f8e2d487a58b9217aa3b1c749057e088c8c38753084e0f543b18f650e0612e489f4763803a1d24011828101bd1d4e1eb82bf0e921d4c10690ca8ea70f5c15f875302ae43f23a9c3d70ea642343a482bf044645640a5815120723f742b191b524ed1d4e3a48219057d1d2600a801d0842026c15f46fb8df644c4213916c8df710b4211913a8cf75a742198449087e44a231cc5cf0b19186e21284311d1d13d639c83d507b624d21f1d6c11512155c53e43c58b9e0f8a0b6c43d1d3103962dd839d105900c601880e50227044c1eb83c502da383c2128dea878b044c1eb8e13084a37b20b6c3d707b20f541ed886d0bd2179c2c6411387ae0f540b684c710d903961ea83d701ca0f1427a861b006218e421b81130886088c894463982260f5c1ea9125087a088c8a8461b8062044c1ea842b084a10c411191328227044c1eb83d50c3513d627a80310c7210e4211843b078a0f5c74b822322b118e627a83c501ca00c41eb914f0852109c750822322d913d61ea80e522620f5c1ea9127078a00c4216842f07aa3a34111913a878b00c41e28015003a1f8a1e2c0e500620f5c1ea83c509ea186e2de8e8908563a2a2dec437084a3a5227acea107ae13d42118e9689eb0f5474643c581ca00c41eb83d5132a0f1446d81130aca10ec2179126822710fc08943c587aa471c8d783c519c653f405a86af093e260a1e2c03107aa154431c8113226103960728994857f0f5c1ea886a81cb039426383d5057e0f1446d91c7235e565467191b929fa03d405a87210d5e573c4c443ed86465a621e2c0310b4615942f085590b6616e41f68a7f14f60f8c54342bf8062108426c4247831e064442840e5898e00c44ca855b0aca238c3ff80e50506061c66b89a9038e25ca072c95d098e00c44ca855b0aca236447187ff125e46a430d86130c1a181430b9267284e4ef44a580310302039491d8a4c81cb06041eb83d52a7221aa018c3c5132a0f8415f85bd006203940cd898881cb17a48bb4031802a008c4bd8247018e0afc33d819b133a3cac4c191db057e25ec2d187a707aa11fc05e847512ca53f44ab892112560e243fe959501ea13d443a8679067216cc4a780e5238a0d8c01882ca8cf726241f0c3e1078a26521f6c3d507b64824acb867a87c70f5c1ed94f0878b16f42d183c507da0f8c4bd83d511b6471c8d78ce329fa02d4357869989a6127a1f6c2bf07da236c31cd1c7235e338c23f94fc87db16f42d183c487c716f42d183e314de17842d983ec87c70afc1ea88db07c618e21f6c3d707b617842da85b914da53c453a42bf8b7a05b42d183d5057e0fb446d83c513290afe15f89888cf716acaed467987ae0f5434c809908c50afe33c897b09a613c415f85bd02da168c3da83d50b6219ec2db85e111b6471c8d79595237214046e18dc123890afe2de85a30b6619ec2f088db238e46bcaca91b90df6140415f46fb87aa16cc2de85a30cf6178446d83ed131119ee2de816d132919e64ce831912f518e61f68a6882db18e42f4816c8c730f5489c424789a2091a2dec5bd12f517c62db85de8bdb0e641df42478b4e091a2dec4c707aa0f5c22f8693133915461c091c7235e51cc67144ad8996260a1f6d1c7235e4b6caca43e58ba259aa1f1d1c7235e565428191b887c30f541ed85a507c2565c28c43e187aa0f6cb8242bf87aa450a123c3d907aa526424e86af043b02d4a9a419b89fa13fca88416d87aa37546eb85e72389044e1eb83d5088a10cc89240e38a060fb2064c62f007a4a34918408d80b200bca6240818a3250ec28d405d807a0faa016c66d11ad0016018802d000a13c41f24005805a02046f7803127b2066c0028df312261984332805c800b00b40408def00624f640cd80051bee19a4335866700bb3764a2d87ed1bf50016040802d011a01749f98d250062219414f819b2e32044c6698df5006636ac47988f71026201c07f800501ce021c6a6814b1945017601680811bde00c49ec808d10ca0a7c0cd8df90c4601746fb80c91b562f0a064c081005a066c01893d9011a219414f8def1bf2188c1aa80c906c60b3c339864911e62424395870f1bf619b46ec934f1a9a051c23288fe819300b4064405d8cd219ac3338dd928b60f8c6fd402d8062091c2258247043a017401682bf1c260234018886501c60b049f9808127b2066c1f0816c894b1dc42a443e1853e0d543d687af06c613c43a083ef07c22f8c5f38be517b6) (ReplayFast.packedGroup 6 0x1ecc3d887af0cde16043c3868b1936388a02ac01500aa006c6dd87b30b120da42bf85771b36023c71a80731bda01ec44b927f1ac6384c34587a30c820b7c7118c891bad01ce0478e351b3636ec0028d7b008232f40fc87b30f5e197425188491aea4eec12d8d6300e6343c13194451c61128e6dd80051af6010465e83e3900e3774709408f9b7600146bd8041197a07e40178d9b00aa023c9ea884887b31ec43d7958487af00540ca87b30f6210c42128e231bae199431b861c828f199c3d887af23b21e3c2918411086200d471140419b7600146bd83d707b20f8c2518d9b0082088c71186511c2610f46eb94c91c56051cb8940418946366c1f18dbb06ba0d8c020806d1216358a27ac2df159d01061f18dbb000a35ec1aa83630082026a251c3e31b7600146bd835506c608346548041808234ec16582a715990f8e1eb8dbb000a35ec1b3858906aa15dc1b181eb02aa56240f68d3b0596366c15395d100de1c1c67593a71c5609642518bed1bad0f661eb8dbb000a35ec1f181eb2b1207b46cd95d100de1c1c9d383d887c736ec0028d7b06aa0d8c1f18d9b041a32a40208d3b05964f321f1c3d707c61c2c71143e38c2636ea1edc5ff0f090f5e6dd800507b60f8cac48e2307ae38d432684f487af00546ff87b30f62184c6cd81952ba23e84337861d19d60f5c718863d0c9637146eb4613800a35ec31386510cfa051e47988f1244a46cc93b85631a76051c6b144f5800a35ec313867d11e6489493b81511a750f8e00a83db1b7600146bd87b30f620d542bb87ad06c6161411183e31b3607b44ee847f1c6a198430e86352d2a18dc719851725f911fe1ae83630eaa0c0c5de43e3aba21c1c1eb43db9bfe0f6c6eb84371c250f6e6ff83db04460114709842b242a37b21edce230886384a0aac0051af605546dd958903f207b465e8d9b0082293a0aac015000a35ec3d987b102aa32f40fe81ef1c46366c0ca86650e0e187431b870b1bae38ac2c485771bfe126c21d847916850f666eb8e2b000a35ec1b3858906aa15dc67582590946090ca4443d79c5637fc0028d7b06ce16241aa8577094233ac12c847d04862ffa1ead4cd02cd0f163d6886706d50c661af8351059508ee11d83191e4211e4787431988fa11fc898423ba2de3c9c23d913c8227165c1b9926c803b509c8d29266802b0f8c00a801d030d00c625b8874802b184c1e285d5002a00c41eb80310f5a056c1e285ad238a16cc4b983730b2e044c1cc926c806325cc0188113078a175400a83d5155a200c4bd86fb0476289418a89e88227044c01884f507b62a4a089c3c50baa0054089897300620f642da8597003a13d44018a650ec619e451289e9062a255c18c8885098e599227ac973078a175400a803107b20e641b988ff01ea5c3a1eccaad07af13d4554423b89ea19e411d43c592e6060c4ca859713460f6c1eb83c5073227541ec868911c61ffc09149d583060f144ca859712e6346c47187ff13530e6409143c5878a26524d1c1830029260e1d6812d06464f1a443c315110d229645b88a492e700744b9494f873216e42ca894e92f7165c68d87c712ad005600a899492d714cc71a49658dda50e2481c775120525762e587d692af0dcc2f6494b875e1f7218fc3a7063d0076143801c863f0c7c9e34749aac607bc0fe90e6803b06144ca8597030200742638185132a252c01885bb1346255c9008989130512b634987a087b329fc2aa8a8e87af16e42da8a9880470ea43ec401d803a008cb6e89d48047044c00e96dd0e91007614184ad0046007406f83d907ae3d848ab49359d5207bc86c44ad830a12b44ca47f78fee1eea1ecc3d90c270f8c4ca43d98dc20f641e2895d126a260c3098972926b25741e286e1126925761ec84ac878b0f144d4493583022572309c59317f50f6630983c507b21b844b585970062247c4b283a5030224d21ecc4c707b225ea4eac31910052676a439484931352446c0496b80622ab24b2ca4717f62ab24aec597123e0e944a5494f86ea49b2484c30f06de59049084903865a51f2458c59706e642021f0c32f12050f164a7801587c20f1400a83b90baa00740118cd701be54e448481130062299427a86131161253e00a83b9248522c61b996c50b2e297c52c8a530b6a132c2ee88db238e059caf288b12a92285a11dc1130475237645388dc8f171f1c1df46138dba4802306c4cb0bc10f8600a83b90baa061c68183e1025e04b43c54605876a52021f0c01d0046174c1da8cd72c3508ee1f08a64802b26244b982890062268c01180152dba031c4c1838707521ebc4a78867129e184c306860507ae007400a8023050e0a0c0d9895701be25740f2823b017a0dac4ce81bb12d60a4c4b2819d21363bc4764870309723bca4cecef91d963bec25c87031dfd262625689732dba25ee01889a2926b00c44ea491d800a4702489c3ad1ea50f6e1eb83db07c924461c686d50f85243e1c6942c87b316bc1ec48b9abca22e428449098d26533a483c4a30e121272134c22901aa09a2476c38311d9240e14983af2b492406299904e91ff0f541ed88f58b5a1462476c293063e0b3a46ac3a7060122c652980bd13e1224e1cc8d1091231c0c066482d91b646bc6b9480d862a0f0a344c5df0bc25b141eb83d5098e1a22404c3af2ae91d8e523876315062a9419c8aa50aaa)))) (q (q (ReplayFast.packedGroup 6 0x1760398e2300aa37b40208075028e01746cd821317a1017602080731c46088402e41478f2a022671a85291c25017600a80731c460224718865f00ea148c02a8ded008200146bd87b30f621eb43d789dd17a62f54965861d1c66187c31b8dd700ba211497982d70ebe1e3c71a408980e6388c02a86e1011201e63858dfe80eb01cc71180551bda010403a80791c621954045889f109603246cd8069039608843d786ed17a903262bf85852496152a045d28f0822366c033924b1ac501e600a807500e6388c02a8ded008200146bd87b30f6215fc3d685850cbe08844ee8bd325961874719861f0c6e375c02e8899251e366c92585530d164d5202ec03d23ea489402e8729034901d60398e23008208845e7407380aa37b41e78041000a35ec0c5857f0f5e16143138e13086201d471880731c6a15242948c7118da01e45e7832d0dc64e3461b40798ce601cc02a8ded1c2638d429484310b0a15fc2a48c6d0f321c8403a8e310f5e31c43e587ad18de01040028d7b02aa07c40fe8d3b1b3632f4ae88ceb02c24a1c1e58c4480e701040028d7b00e607c40fe8d9b26ba32f2039c0551bda384c21880410f5e01e49aa8d9b00e61e2416b82f9039206a2039c0551bda384c218864f0a4601cc94740798862193c0028d7b0c4e1e4c33e8e3311e623c4912927b175a1c6469d81491ac501d602a8ded1c2610c43278041000a35ec3d8857f0f5e161403a8d9b0cd601e448a82f726ba1e4c3c78cbd1c66148c0fe94d125c2237a03cc0150f621ecc02a8ded1c2601d46cd928b0cd60654218867300820c342bf87ad0b0a38d42a4852918de31b43cc873f0e42578c3208c2718ca375c27c84ff23be34ec1478155186e0cb45e74075886200146bd862703e201a403a8e3529964b84978407580d200146bd81f10862193c3139123039a23c416b927b028d01ce0028d7b113a23dc7aa4055800a35ec03980751c4607c402a407580e6055469d81eb008200146bd83550aee0d8c2c28663259638cc16982ad00ea375c28f8503143203bc3458c3080eb005469d80051af638cc156836306aa0b4c3d987b10aee161431b861d1c26146c2808a1880e7384c0398e350afe0d741b1858500ea375c03c8d630a9a14b44928d9b06160b9c61b843d087e388c9be8cbc80f301d40398e3500f24f4c71140799bae0104326936f029234ea03ac07300ea19c43318e2300f2022c224814b1979022e03980750ce2198c03c8d9b03a6022c65e40799c6a388c6cd857f06ba0d8c2c28d630a9a0c2c29682e7187e4afc064879880eb01cc71a80051af615fc2c280751c46189c03c94cb11e246cc0eb8d630a9a4b544928d9a83af01cc03a80790082022c65e81d3248e366a0e9c0051af638d47118627299600bc47b8807262d022e0a7804080f301cc71a80751c461934020857f0b0a11242218cbd1bfe01c49af94c905aa10747188e2b1a1e1534b89821111e2366c8d9826300c2072a03ac7b30f6218dc2c0921280e7010418687b10f5e19b49a28d6300e6388c247935507b21e146cd852300ca01d403c832b261101e616b8e13008200146bd8dd70c624c8c0a98d3a80eb01cc7118e130cda4d943d987b100e2160465e8637087e375a039c66d00e64d8c65e40739c264d146b180051af600bc22481fd00b2022c40388f70c4e448c02ad20d1b3501060028d7b1b76010465e81f900aa01cc03a8e230c4e01e40e98ded268a384c6b1844900b202344f988071b3623dc953867d0c9609cc71841d3800a326c6bd4079800a35ec03a8e23008232f403c920d193637b203cc0751c6a01e43cd8e231b7600146bd8041197a07e46cd82271aa211fc4228441244a375c93b80c9a71234ea03cc0751c4601cc0208cbd000a35ec64d8ded00f24cc4047c281240501e66dd80051af632f40fc8d9b044e21da03acdbb000a35ec0208cbd03f20d541b18e1300ea38d403c8e33059a1e74154870f1852288447780c90866366c6eb8ded0c6e241203cc01500ea38d40208cbd1b76384c0028d7b03f200bc3d987b10c6a01e430e80ef0cca37b4a5f8d9a80f301d471a8041197a36ec7098073000a35ec0ca8d9b05c223bc51582a7087e34ec9c48dd680eb00540398dbb000a35ec3d987b106aa0d8c33083d90d161e4401a861d1c660b341548a1480e7010465e80791c4601d40ca80731bda24140028d7b1b7600bc0fc82d7280a38cc3208dd708822494291835d0f5a1ebc1b181351ac60c140468775100a384c63a8c7310de487418d85610b2a5a4203cc075032a01cc6f689051b7600146bd8041197a07e401786350c6e38cc6eb93cf107e48a46b88e1280e7005403a81950f661ec403c8e230cca1874107807280f300146bd8041193632f203ac2d71b7600146bd8041197a07e41ae83631b360c0c180934500f101566dd80051af6010465e81f906ba0d8c02a82d700ea366c180807b00f337b497983e3109101d602a8dbb000a35ec0208cbd03f21ecc3d8857f06ba1ebc03a81d300fa01e40ef81d902fe37b42c080731c4610d45ea8bb1003a2dea039cdbb000a35ec0208cbd03f20d541b186350c6e5a5471996cd05522ed202acdbb000a35ec0208cbd03f21ecc3d8857f0b0a015403e80791bda358c0398e350aa60b8c2998bc1186e075cb6684350b0218dc711407380fa37b465e80051af6) (ReplayFast.packedGroup 6 0x183c30c878514662a9c1cc8a8b0b7e27cc2df8aa10b4625141cc83730312060c4e794b72a3618fc8de86bd2d7e21f408881170c5246a44978a5b02ea350ca348a21013e1d6c3ab869d1d8127ce550819503320c34183830302220d341d689f3139e2884af5817293e706640c989f294672a9c5508a8b14661d7ca3b4a5f8b9634aa52ec5cb28f5296e0ca819903260c8cac7834d13e529662aa926c94ab24b4529c7ff038d293e2ca955a944b056c5124a4d90423602523c5af2c2926de1cb8393136d28ee07a96e8946f16e43e94a2d9f32413c1569008945716549434a258f5e0ed48e84a1d90fa56c250cd50d12ad285e2699340942b044446a49f38596042cac549f18332064cacc82cc93cf10e48f1498d862241fa17ac19503324a7a0b7c2f502de0c344b0899f13ce06140a6832f02a625bc4b3828f28be26144f9887d235248444c685c913e127ce1bd94b693e3169427291b10f2615324f4c30f078505be0c282f502de267a4f3c183128d275e8d791c706f6275a0b7c96f0f4e25840c98183128e279c4d285cb0cd251ec4b38959051e0c3c0b7945f022204644c289d51319279e1bd81c710fe471c8d789d79a4e57b246ac195033223524e5c3970732275a4dfc28f28bd0bd60c1894713ca060c17a89cb137d27960098021018a1b74aee49cb939650f44a949cb872e27146a7897e938b16a469584d50da6512a4dfc18512dd26ae67a8a5b21190bd618689610b5206540c982f513ca0d344e487c5138a1c840c289bb061e0c544db89ab0a42272c26e87f70aae26fc04c957293cb061418689bb061e0c544db89ab03320654180814b13e10bd64b089e9030a0bd4334948113ca0a54187896693cb1fc43348185061a20bc8e389e72c021c14b0142f593d225840c2830d032a004c0cc896f134a0c3c1cb85c712ce0c04088814502e60bd44f249f1832a064c34a822693d306144b7896106de0d344e48391299a27a214ac295145127a6af2898493cb20bc8d491c710fa587c4f249e793ca0c3caf28a2c93cb579451d4521826a14824f0c73923610bd62d496010e7214743d1851b05ea5be24efcdbb23a127562e79636918f0a9c463927693473a0c1e14995869a0c023b2c76b0eca0f5cb0042ed861e0bb24b9c6c112e61f742b8857d23ee0d443564973869a0d648fb85118aea1ab2281c5030a2125ae3be881a92330c3cb2447df8dee1f7a48ac7472765242e2658abc8b7b19ecb6585bd120b186c74440c7802e003406348ff8df648acaaa48f385260c8c16748f18f4e166c430456d890215b428348ef872a472246fc2372dad22e631a91fc913316d433e48978efa1ddc109488b9052255a43bc5971a35219e1ba93fa8d7b0dcc35e895690bf471c8d795fe907f03d4b85481b8b9e1f5a105c5a90b9217acb0087392dd25094a1a804f041520168e391af2b2a470c3dc47358b9616a43ed87350fb9200eb6a92668fef167407e88b8811710ec04547d9812e024c01347cb8f8a15c42bc87db23a213e23b1c62500b607dc99e92a922451d4630483250526182c2ff847e8e6b199c8fb86a3042919a63b78d32810b01dc20c40578d4619a4109402b80ae00ac0424719939258041a7834d24a61f6437983d68d9f1dbc922468986ea5a1233ec5910bbd19e6aca8d1519c512961b187ad06aa00141658750820b172427284a4802b00540824655802a4dfa326c01527d90ba600a82e88c4f0054af14137802a04da30ec0152c85184e00a96448b130054adc4581802a51aa2bbc0152729154e00a94748a3f005465b4503802a4c3a27cc0151975128e00a8d3689130054a2a447f802a3d0220ec0151c2d0f8e00a8e1a8273005409c43d9802a482a1ebc015292d0da600a94a086370054367430b802a1cd217cc0152529089600a9264844300542444215802a4952109c0150c39009e00a80268423484c3048470839b0164073881b0399081e2e7876d0fad0026004872a83bf01c496141d98c4e47a493b41d78b2a16e43fb41d3808a0ffa0e6c02f2625072e8ea8d4283931c84b4841a98ffe0c3cae441618ca24b020aac57f0f5e161444b8206829f1ec42bb87ad0b0a1d2c3a686410a310526a938062828f2fbc05e8c2c8193199410a956e8117362494292d6811319449074079925e509a039c26300c2287202ed53f10fd01562d196be808300146bd804100aa37b40398e2300ba055469d80791bae18c4709842510be222c93d80891b3601a494792f10a46051c0a48e348113010402a8ded00e6388c02e8e1302aa34ec0028d7b00f2375c318842510be222c93d8089197a13fc2c285770a32492c064935d1ac625ac6324089861a00146bd81ef1232366c71a848f26a901e600a80551bda01cc711805d03d6010431b83e71c6a19640aa8d3b000a35ec3d987b10afe161470985490a5201e40458a5d1136187495e86651b3607bc0348cbd029e358c173931a80f3384c0398e2300aa37b4215807880bb01cc71180551bda01042bf858500ba02243ca81470a92384c0b08433252502260398e2300aa01042bf858501120f6494e8148811301542bf85850a9202220b0cd631c6a0d741b1843307ae32f46cd830b044a0b9c5e04089811201745f080731c4601546f68041044a32f42198e12811301cc71180551bda148c04481498f621ebc03ac6610f09)) (q (ReplayFast.packedGroup 6 0x4e0c4f2897e837f0f1c1e489de83330ecc0e1416f86ea0f0443f91af1ae625844cc833714d900964cc8025078e08b40df899112de0e440ca818706e60ec41d6817d076a0cf44ac8967134a0c9c3d485b912c205bc1e1828f11ca21f4438826104be3d5a012c22d05020a24142896f12a60dcc12c830d045a0a04144828512a625bc1b982590f5a004c0cb801b004205bc1c5864d004a53ca0b7c96f032a06644b0830f12ce2664679816f030d09664b78959072a1eb46a783bb12fe21f443f86d32352471c933894702b647441c589612bca2614b008998845b08b40df8998845b09644a68197033208b41e383c4845b09643d694f323a208b40c3425984b225340ca80130332064c010836d07920e341c5896f0516254c0628961062a06746b48eed017a25fc3699079048227140c38cd719e626944b3839912ae0a3c93e422d876208b4145425993320f2c12c896e93cb530c4bb425986e60c34197833912ce25844f2839304b20eec4a9887f1a9e471c4bf95e52dbe2612506cd6d009a1472504d3312d6d20ee03780430c8624720fcc0e700be1f82079c29901e5023604681f91075281e3228e0c83b307ec0ec483d81ce20f2501c06b0446424a4ffc76905360c124fdc5eb02a6498a4fbc5ad0e72580436686c10f8a1e641a786832536084a4f7c68b2bd127b62cf84690add27ae46c88bb0812595201ac79d006a1e8a319c6350c661f024f0c2c1277127761cc85b92c5d1f7e2e7876d0fbd26c62e789b08ecb4ae4197876f0dde1bcc313879c8e331d9439c87188f8f1f1cad842eb86de0baa2c4c3250b11221e512888690b30e6c42c49cf8b56285a252c7b1094908be0ad822e81c700ec071461b8866186a4ddc437275126c609a9630935f0014640432787160c9a3d2c5a50f49250e2d689e08fbf0ecc3ef49418b4a5092365c6352241154e1ac855285431b2c982424384860a820b4c37d02d11f3e13187ce838b06340e2493f873632ba49ec7ad1e910bbe1cd82ee88ff0eac23f42eb861e0baa46ac379237d16261d58588910f056cacd485dacea387a1a4c33906912056197961c8fe70e34b1a455386ce154a3f5c5cf112e1f6a3f4c29b0e3d1e2e1d494808e471e2c2ef45bd8532049c95644ef832e06643d783a906d50e161cc863e864f06640c9885c848b0a3c12242f586e65a9a14ac37304fb03f4b874259832e064c1c686d504b109761b9970e845b0e340cb81930daa279412c422b82a614620e1c5cb0fb907062779414804b16a48fb87090e0e55140df860f0026006c01280210ace5a340e0815718fa484c2de8a608383183c0ca8013003600940cc819300420b2c0a88c7d1cc65a2c90985bd13b906fe814816e837b165443341899cea07c474c412386e616840b240a587021654b8782ad250d01861a2806104560284052812303120b5c1c0859502ce20848d4892f037a28fc5018295137634f466b8a48837b06f40df827d140d06fe1c2892f23524e9413e89b1144a34f450641bd850627aa0c4c3810b2a06240b38821235206fc5148a3f0b6a05d43f489ba8313290c4fb827d1411048e2ca8193064e5afa030c3450312064c0e0893d037a1fac11687ef0386018412e812305ea0c9e18689cf062a258217ac38103120efc8de887f0e4217f48e38961233e03d453289f682470e040c4812313da0bd41868339237a17f44b042f5870229a44a08961110e24b2091c19302460cbc4e7425d84ba28a451f8a030b6a290c46a832f13760bd40ba87550ede20d452489390fa109760df828713ed06fe19d81bf13d627b43f482f5135e1d543b78da113f506fe13e833b032a06644ff83a70fd20c0c4d887550ede368450641bd838224f41a2818904be09740de81bf00161fcc40a8723064e24fc1438a3e927f0c9c49e8287127d25060c491b914d217f4508493f8b6a0d14514893f137605d441791c7235e290caca80f503120cbc4a08a13237217f639387250bf925060cc819307120b2a49fca2911ab1fa4521432793da27bc1d38195033227dc19387e911aa0c0c4d781110ede47cc4fd4723870216540c4970f10ce4a1c31485fd0e4a1c8c07f493d868a0e041e9893d128621f414383c1128107061a28189038206ec1e9893f127a250c43e8a7f04fa250253fc38113970c4c1df49438b2a1e9c1e889430b6a21d2290c32f0a41048e0ca819902461dbc1d7832f0605048e4b087e91396064c091887f065e275a53ec5591a2d29ee02f95808fd306540cc832f19e507060dd81c10fd120fe1b983932b9220fc8de4a75875a515a51dc721147529bea3685ea928b25144cc4a6d8326273e2d18373078220fc9434945928a05bc19c81930c1e006c0cc89cf0eda52043d0834d0d260b2c90981450a9d273e4d281931442267a4dbc70904b125164db8945030629745368a6f12b2499c4e74a6f86e64fda536c397072a060c4d84a69871227c2532c19903264cda4dbc9450b96267c0c1816f004a006ca328143067226dc1b98a6502b203d4a924a658b46064c0a8965f05a1296e26e87f693e71be4386483f8e4221fc41f82d0928b26944a289f3133e0c340b7819314432884390971105a128ce43f81c69443168cb4849f3928a064c0b78339133e27cc4d2482381ea208a4f9c39906e6168c8de942f0d7908fe43e887f10e2471c11f96c6928b) (q (ReplayFast.packedGroup 6 0xf341e880bd1b02209c41288a7116e121c28386af01fa33b4513468993fa02f43448d80954f0ce437d95550e8219143ce95a30f4613e447f86950dde0a846b646898d12209a552c0130d9a1b043b3c7710ece084a550c0bd090d284e1e983d11425264e0cc8992953f13aca204a9d8d4a47da3a2c7450dde1c6a4b9c6ef12e52a6e36d87c8953313942e9854c952704bc4ea4a8f8b7e239209cc5d1027205fa546c2330462505249ec3ef12791d3e31d874e951732cc4b380770162160406f450ba502142a544c98f0aaa261a543c9cd0aaa271a541ca410aaa28f2283c3cd07a61644283496b8de625aa536ca910f162912505c76d0b9e066454e83cf07a251ec1038d03141626cc37089d30b6e0354262921702e929a61e983d10b764e6a532c6f3040d29861da926e94a70cec2564a49865e54a2521c3d307a2177c52188d9068621d2521c3d307a21c8c1a3939a947f116c8ac489987a60f3cb2a91f1113106660c2819912e128ee3d483d307a2168c4308873126624acb1387d0914b120445285069453485c25d4a25a8d212c4a814a1785ce4afa50ac46b0425284eaca85a3210928468d791c72b2a28ec8dc49f7ad7610624f2c5c925bd277e1ec802707f614624b4c72d0839255602591b6833327dc4cd819912aa169c26a8a5f1a5615f42d985cd12d21b4cb6f960913ca27124b4c3d307a225244d389a1131e168c3d4887510c2277c490893312d246e46a1832f2c4927e62968d4292ab25544c049f792aa1724695898093cb5a8c24d49a5882e10642ff800d080125560c1895492b710044a0495592aa172ca3d819912b5267e20b942b13c9256e4bc89b31292256c26489a492ab25544d3496f8b4a17ac2bd87392c025bec962851a92ab1ea44b7943d0b8625541e983d1133d25be0c189a1134e167c3d383d307a225242e3896e93eb19b416a49f187fe0ff400693b493670e541cb89b293cb1bcc4ae49e1943e56dc54649df8f520f4c1e885bf284634f24d2c0d513490ece1d9869e92c71dd44dc43f787ee52724a2c2932acd22be14983231b4908761f789450e42469cb7f86af043a49aa455c0f5016a57ca0ccc19903062522344c8a7090d066634483cf07a2258c3f884c709a226042e288af12b60ecc0cc869f0dc20e3425d89552cf222aa4d2c3cf07a2171490c817492c7269c4d2896309a226024b1c6890b5217ac2be89a50b8e1ea41e983d113025514369838b298e258c4c395e50b3a42124d2c6890b8e1ea41e983d1287a25544cfc5a1210a36024cccd8113e926161e983d10ade20dc0b9468993421a244c249918a5a51da4c2c18512e125fe3c0854e8d13168c1e983d10f4e17142b787ff0d1125de23683d892df294c2b748af8b8a03541e783d1098e12f4457883724cd259e2e8943483bf19b40ef496185464e024acc58102fd254e2658b58929b447475c81f321cd251e1e883d310c125162d59511237203d4495957720011b1e3638212927b1a4c269846691af5aacac74491892259d244bc34504820f5241fc3712d4d20f62968529203d1fae11a80b28fb30134afc47cfa03e409c2949020834b0ab40d247658e1e4e420d2d55f0349004e00989f68e33004c38c475180261faa3a4c0130ec9140e00985028e6b004c3ec40578026015a38dc013112d1a7e00987348c9b004c3a8402d802600b2077c01301dd005600980148c4f004c38d42e980260ba230ec0130c4d04de00981368c33004c30e46138026184a2c4c0130b11160600985808a3f004c28f4615802624f227cc01309f1128e00984a28913004c244447f802611fa20ec01308390f8e00983e28273004c09c43d980260f621ebc01307ad0da600983688637004c18d430b80260c2a307c01311ad089600982248443004c110421580260852109c0130425009e00980268c0f019497a44ef869e1efc38f43c980a227821e2c313107d0c9e4e785832b81097e376826884b3140401c883c84871724903422da0d208b487081ef1d6508b60fe81f11cf9070e1c5874e81d703ac3d541bfaa8e48ea0cbc3151a9d065605e94611b01064ea42899d22f61104754416f9ce242f483f81ef1d0d01860f690e6804b447485e81f120fd008686f90a303de3ac200dc7492ac641bc0fb90aa8027006c030801304fe009401089a512a6071c2e1887f110a471c8d7887b11a625fc1ba89451322168caca91b91236178407a8721130a4e0c7a68976814b1724695402180260a0c4b7401b8026065c0ca86f7076609ec00d802119ae0372030c025133d004e009828712de05bc0098285050e08f40128945030e28941c4899f12c225140c383b506e606540c987a70b4625644a68991072a48ec94388672e1e02944cc887d01f20a9407b948110e241bc34f806082df2694009816f050e25ba0b7c025133e256491d807980f221f206dc5a509ae17aa009c0250c2a183c30381950c3205bc06d81c307960f1c1e4822d133e254c4a389590f4e0dfc1d0801309de06fc8e889a51b361f3c1318967142a47ca009c7a712a6004c0c980211af236e40628ce713e2090c4b0422d9a1a343c8e841c382de00940c3894512dd05be0b7818112dd05be012801300420ee44fc828b038625641ca80c50b2e267c43386af02dd070e0128945132105be2ca85d512a625641ca85b710ce05bc93086b9130a) (ReplayFast.packedGroup 6 0x1c4b1834714962a144c98373090e2094450827d144d001e003860503320d1c4c982e306861d541e680a3147a141452043cd932628bc2828a3081470dcc1e683430eaa066405189932b920c3c1e7850514361fdc54045058aaa22621e7c3cd15221fdc50f43cd86861d54171819901460d1c4c98381079a16d4520940914610f361c087a7068e264c2cb83d3079e0f44509939b10ea218407a8a831042236449088bd2372246c53c8a2f0ab214ec1c995c914fe295c088830d2c22278a1a1cd03000d0b8eab580068333066438c89a08333264c2cb83d307a21e9c1c0819906860b8c4c785b510ea208446c892119c651cc2f04343932616dc1a0c3810f4e264c2cb83d307a221d4509882111b2248407a8ce30bc246e43dd80b5098e1c84357956085c71e9c00389930b2e0f4c1e88a6b0b6a4e6c43a8a130ab2248407a8a5123721c8428e83f50a3d066654980068147221443d887f238e001c4c9819901460b8c30283411512345a1a0c0070c0a03341da87af068e264c53c8a412bca467c50f89e101ea0ce439d8ced071616bc16886a30f9606b44cc42e3868e264c5228a812e1a282c54840a390fa264c2cb83d307a2028a0ccc87f238e21f44c9859707a60f444e189a101471e9c2db8874800f0d044c9859707a60f440038199139a2a1c2da89d1014621f443a87a7130e274a051c3411326001c0cc89cd0ab227044e88a87068e26f41b980a3137257241878313136a26b43a096ce81470d044c980070332274454389630e922762003c3411326165c1e983d1000e27341e689d30f4e0d0a003c341068e26f44b189930b2e17ec00383d30bee0f3c2da8d171486236446d88bb238e14dcb2a919f05c6028c40e89170ec10f364c98597079a17c41a08347137a264c46d91c7233e03d44a189d0879b0d044e38507136a0e2c4c983cd0b6e19f21e6c341068e26f44b189d924d226e41c98507136a0dcc4c98597079a0f4c46d88e3238e22d43ff919f0a0a0efc07a8721061a2744167835729010d1e1a0818112910d0e2db939a8683264c2cb8971134e264c2dd859707a60f441a083430f4e0e042b78873128e20dc415892b11b6059c8dc87bb0bc202d4a39891b0d5e131c533953328f6499c50243438682269c4bc899315021554551834715210d064bc83410f4e0d0c55189791522269c1a3ca0b14d90d0e1a083430f4e25e44c985bb0b2e15645318347105e46a48e388d902ce05942f080b501ea131caf98a68868f0d043d389791326148c5518347134e16ec1e78173242204442968a35065e1dbc18393491bcd0d064d38979132616ec2cb83d307a215bc4398837125623b41a08721237226049088aa30e9228d24c0c3d107a6264c2cb85bb10e624ac47683410e4246e42b78837134e25e454889810bca04444ea8aa2930325e41e883d31326165c2dd8873125623b41a087212372269c5368aa291db264c2dd859707a20f4c2b7882b12f203d450996d30216288a1a0c9930b2e16ec1e883d30ade20dc4d389790a3a26041a0837306f20e044c28a45144604444768a3524222a4419884e50b9e4b7c0ac81df0a95260628e83d107a6264c2cb85bb10e624ac4bc89810d5e53f45508a7107de494453184e50ab22a42550c9930b2e16ec4a388db0c1926064c985970b760f441e9856f1056059c05a96b1128e236c2f084c710e624ac4bc923f130253f4534c60d14e126064c985970b760f441e9856f1056059c4a388db0bc211f44c04a3b8b9e0d341a987dd294a1d423a1c5cf09ca16b43d687c123ee1d0c1a683530ea2528c3ee4a39871a1b741fe96750c821f0a4d4c64107f925e64bc816b033306640c389a70f16266a4d3c963134d25e64c98979151226a44cd49c38e7216b44c98597139258041a6836d02ca03d428e851b0c7a15ec3ed87dd0d4613e24d4c16b130f591c0cc818692f3264c2cb89719c2229a24b1c96312e2264c2dc859707a60f44a4f88db0bc220bc4998181144a27424b1c9a9132616e42cb83d307a21ea49cd896312f2156c4c3496392e206044e189a907a60f444c9949f1266165c3d485b927361d546a187d1150e0e7c4b149c394a625c24d4c971132616e42cb83d307a2527c46d85e1098e1ea4439892b147220acb2389a902ca059c07a80b5134246e43dd94730e421abcb588a3b247e06044e14a3b932616e44b8833b2c8e26841d28a3a935325c4b23833b13260f4c1e885b9293e24cc1a0837907021f4451187550e821e724b8c97113260f4c1e8949f10fe26a2344c9930b2e0f341e886af0daa1a2254bc5ad044a1f0251cc9930b2e0f4c1e887a90b7215ba4ccc99914d5283e903841f00ee32ca500c61d0f361a2cafb821293fb1dbca32857b13664aec95c86f30dde0f5cb03821293670a6ca6e48a187260e541cb834711420e4c1ca8397136626e466b8a00936755ac3b78cc1136522864c98597079a0f4c1e889d9141e28e45548a97090e16d42d696012dbe21d448786af14e6228455089fc95530a8c06c881529d61a4c4204825ab2233b439d833907ae1dc43ce47f78f5a56dc676838b0e7615cc2b886cd0d821f2c27c83570e3e1f5c37983d68a0f264caf280fd104a22dc283448793260f4c5428a970aaa2aa44fe848714e616bc36995b70fee1f02554c3d3122255243fbc7210fee289a243c9930b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbae0dd82ea93872c4459b91db167d26e64dc8b64929325245b0494fa38e46bc4a78b632bca2c7a4e0d1db16e926f65a295e5162526e659091db16f126d65a289ad9626476c5a649a7871a1cdc54d49a1861e26fa4cdd30d02b1266661580fd18d51b6e36d80c1004d264e9338afc931f1bbc10981ad0e0239a24c6c14d0f4122864c688a11599263618a8313161d262e2dd965a930f153c99793fd19651aa6354963a8da30ed436286d10ea1261637786ac930353ac290d20d0a4125165b18b59169a0f7c2ad894492f32aec2ad8abe928b133c898437b864a2512190d67f167e2c4459a837b06421ee24b8c3cb1615258e2658b5092b315cc9db494f963a35cc5b0494996ea1ca458e49478d5a084a36dc6db004d24fe7958f8321be3ac4851918b03de36c248bcadf15962b4456985970dda13345fd46798cf22532476c73b2399195614987830ca9237e20293ef0c6e18f49b842b7800a0ada46ec3b112b12336275854c8e2b21949dc8516844b1eb42e884e52c26259c399858d0cda1e1c11282a308de1c52364d6130d92497245fd4a5054122f6272861d0ece0fe4b7a46db85f24dea364c6db0d921d9a38fc4eb0e3d22c609988b0917711c430886090f0d22ce27285ab19f122c6094802691430c3c567489989f21bcc0114839871a27222eed25709f1120e2c9855b07be177446e84828fdf530c4e783272d7625da1eac37307a91f9607381210fc34af400547cb8db61b2410941a986de06a23b0c66f0f1d1c76ac687d08def0de40b346e98d5e54f2351c4d52a6512061ef84808d3b0fe428e46898a0a14ea33cc1ff2b9919662e188e48ca71cac486850683f317dc41c4007800e07e22fec0070cf117ee00395fa838b001c0e2400b800e002a2fbc0070fc114ee00388cc8a0f001c4594505800e1fba118c0070fc904de11881368983135c3f644bb8b361ca469f448788be19b49ab43d38dd21f3432c84ba879f0a3ca1843cd898e08721d9c37f045224fa055c0ab06d50dc60ce898c863f1dac4ae42918b72132c234926701aa1bb426040ed81da2b040c182910b6e2d9a148c29116ce03b418f434187320dc4ab242a5ac52236a148c29116d60d0436e8b5309960a445b58341121e16b45ae86d50b2e178446d91c72bca2c646768b68852303b4560829116da0ecc1528b39079e0f342658b52879b0a9459c83cf098e03b4560829116da340c06686ef099a2d1c1e6955c879f0e541c0859724c10f368e391af19c653f405a86af093e0fc427c8b6885230e042cb82a516725a9c1528b3905222d4c2678b470aa224cc43f945112ae1d545b4830d09590f2e26586ed17f50d0e1c096a685230d041c0829107990d060768ac115de0a9459c834116da0d0c5a988ef0767335c582434381da2b041a08b6d054a2ce4577834316d61c741c58b19019a340c3338cd70da61bbc5828a97072a0a545ae4341854a2ce45778399068247245a94341854a2ce41cc8aef06862dacaa2838b16320d0449794510eaa097407e8b5d00262da21a1c0ed15820d0c5b680cd1aa62d4c1be85970dee2c141528b39072a48ec51581bd24c23ffc39086af098e13345ae91a7168d0d0e6a98b530b2e0a9459c883f099a2d1c1cc85972d2209740de894f0a0203d4357832716b90a96076818115810a462cb83a3284e1bb44998939123e471c8d7887b098e13348dc8b4712360d0a076c3cb16720dcc1cb80ed054a0e3414883cf07662c141e8d54707810f3e1e5934a879b09fc58243cb850e03b2152cb6b054a2c1413f80ec854b03b414382a4864322fc30642a5837e2ce2076c0ed16722bbc148816b04422c1452e818684430e5c8d5926681db03b4577829104422d9c2dd859704422d9cb6e8b531b0222b430640ed95de2dac1908b390b8a001c2d183970f4e0df4148898b037e2c1452e8b672b624a1c433926d04ba21f443f88972352471c428817502e6338c07682a514f50c865778b6b06422c641e5828316090f2e3d383a124ce20bc8d496172a7d0c86148816b06422c1452e923686430e0c3d3837d074208a4933882f10a20f2c146885485232db4148801d16090b961d287a9235224bc1728870835f06bca0b8a0c83a30a4c19081d086832084af28b5d2dbe2da2148c29116322db42e383a513160de41a08b67079a2ce41e0887d10fe46a449791c72baa540c3e887d32bca017c3298b5d079e2dac2e383a5125e1f4c370943d15de47245a986d32a8a237c26a870d069a0d4454b86652c1d0f3e0038379078221fc8e385a3250e219c67195950d3a027cafd85fc879b0d040c28b6686830a4458c837916da171c1d2828316720f0443e91a9125e540c1a087d285232db41488b6b071609fc57783a5050655141e6429184fe2bbc14f898b05220a0c59c4291800e168c1be85c7074a1ea4ad88867250e21f435b86b3112e46a449788712baa1f443e980ed05ca1c443298290879b2d4c8e48b38868f05ac91b4343843a2d721a0c4b111610c7e0c18ac085c70d34a07427d905e24cc6a195d50eaa044418f419987e6524a051c66d141d001e4cd89631326165c1e983d1000e16dc051819915561e9c43a88d90c1a0d0453941998146001c4b196df2c021a2453940a39326001c4b185b7150a06640518aaa8333264c2cb83d307a21e9c50988752736248428091b88147) (ReplayFast.packedGroup 6 0x1e1c5bb83e5165a5abc18984c715b6026420740f78baa028400a8225030e298445788eb03561b4407b80f903421c6a0d5c2332aad06862698389035a0fc434692a526c2119a07cc0f70efa1ddc3688605025e0e2414f823d2cc6033486f90510dde019438d861f035a4a948519361131e3ac40d0802f297903de368812f130e2564a46954109a6128405fc0c101bd00562ea8187025e02849d885d1017e139408592df0a9619b407b83b111ba49bc007800d05aa1cd400a81590a3a516415a822e81ef17540c3812f0ba202fc272854b25be028407b810b0712066c07c94f905ea06ac1918a7485eb04bc2e892df09ca152c33689cd28320a8c93781592c1a0d5cb3382d2833717540c38321014102fe13f819b0baa061c2cb80bf098e0bd43aa96af16ee22440c342f5898e340c2cb82f516ed0f965bb888b2d5902fe0cd85d5030e04bc2cb80a10a420a1405f855f0eaa0f94b578b768bcb224c5bb455f8a9e53e42f283070abd1796191855f87ca412486c918105ce2cb205fc5d529e6061c05083890f5e298405f80cd1a06214c46f85b10dde1aa438d93110d1a117a290c19b2cc65a1c8bb44e3964a133c593444b89962d6a207c66d0cc211921f2c4cb16ad0f4e1fe864110b9066e13f80a12a9217541b48339030e0dec2cb8c170336131c14284d90d26568c1e987210eaa0f9410bca4f042e46bc2078ade833702842ea818706f60da460b95490672165c0cd95a30e4228ac1f2cb5912e22de20cdc5d50142061c1bd8339050a07840978369182e55242cb9697122e25141ba819b07ca1d5420791c7235e5a84aad94730e4200d45a1440f926621fcb568a7f16610f9619c965f0f39066e8bb95172272066c59443d38baa028414295490672061c1bd9591025e165c2a79529291a104c390873f0912084c11986ad0dc22fec5988b7915be0dcc18991bc86d318140c342538e36206a112c5ab09ca08940c341ab8cda0e243c3960d0c220a5c169851d0df206ac9e0844b04a61c32190c4e517e204bc4b3866d27620e2453086d10eee214c03b92a505f22a2c0d68985042508960ad85d1117e1394085812f17e24824928802d12cd03e6a588099283103de272810b0df60ce40978bf112ce077c0ac40d387320e4c5cb40bf8ba20ed43ed87450199028605f859701422c441bc80f9166e089446c88db238e46bcb69816701ea570c59a80b9167a2cd42658469162203dc07a88a9125e2cdc2db896d0a46250c59f83210f4e53f4392872710ea1ac43d584e30a7617ec1e9840f16821a8430280d3157108962db860d166a17941b48b3e81f316dc8ed95e5167e471c46d860d0dba2cd2050c5d5030e03e405085210f9216b41c6815b0daa04bc11240a18d9203e42728597017e02842fb88d911b6238c45491c70ffe467c4f48a0b01ea033cae183e5080e1a842af8b588d4316dc23484cb097917de2db84e50c1a157c5ac86d70b56570ca61810301820f9420a89de8abf17945ab40a18d9202fc07c84e50b2e529c05088db11c61ffc4f48a04814316dc30685e1098e02842fb8b58814316dc2ef860d09ca529c1b784f1084208f429187a70bca2c9c1c9828f061e27a430296232d7e21f45ad855f10e22774a1388c501421a8440746c98baa061c3648b1c8f9303e42d687f28d9302fc07c8521163e179458a84cb0d26181410b8b2081f31b2407c87c9141a16dc2cb860d0dba2d5a3e4c9c116c103e62ea8187017e1b242db87c90f96236446d88e31152471c3ff95e513d22ca436e896301f11f2e3e480bf0d9216dc2cb860d0f9657948e3887f13d21a4c36e8815164d1f2e36e8b508f931b2430289b907320a545b189dd0dda09fc58146c9a4862c742cb86c9163e1814590827f0dba2be41e58b148d932c5c2db83731ffe18140e38b20844b09fc11287c88c2b2a7430a45f78dae17440ad84e5234e0fbc2d588bf291e18722f2c13d2b2e570a290c38d025e1b2207cc775075a0a8c0a094a7265a033ca46895909d6101c20994e5134e130c3e5821306be1b8435640bf8baa165c05f8b33162213342db85e111b62cf48e395e5166e5b4c07a91af06f2278c59f88d50f72217c39085ab0a3a1364915909a817f02fc29084cd169502fe290894f0b2e26742db89b5017e27a42668981164902fe1cb823d10fa21fc8d491c70bca05d4b50919f00be027c07c80f70996133405f89750bee202a4dac4cd15752676290894f098e17444de887f13d226d44f1890f122228e42b9812f0a961534a5394190f22267459249b5899a26d459289f589ca529a4ded1c713ea278c26689bc93eb17440ad84cb099a26d45a184e5025e16ac45f88bc929f133458945218baa4d2c2908ac513ea14844a789e12cc61594506c8db238e271a4a7c5970b6e178446d88e3129e1ffc27289e9139a282e1518b2c93eb2c74290c59713ea282c4f185b70bc2236c47191c70ffe57944f48521157d282e2cb85d50b6e178446d88e30ffe061c4f491c72bca148427294a7140b2cbc5498d2712ae2cc2290cb29025e148499649f58b2e2ad42db85e111b224bc3028b21284e09fc57c49e389ca16b41c68739128649748e69412917b22f4b0949e18b5a243a45ec77111792766909963d02b1274e69388da93a3310caf28c22939b04bc2e88bf113ea152a4e4ce81008a21b24e3d5e516c1)) (q (ReplayFast.packedGroup 6 0xf561a7899485330a64081943684930df412443d192e6340c0668667152d099e133893685cb127c25083fb08da009a130c973198251ec2b882148407009c1ec83f6833725cc3a1819b0ea21c6c3999680840325ac42e419f86e60e5c1e8400b90de002a05dc5a107a902e61b984e0810f0dcc2e383990f520f04a1f887d10fe220c43c8123235224bc42680b9017657540ba94691a86039c02f80070dd61b9413082630a0a002c400885105ca1c4c29d884f033e0c5410182010cea021a505c23129a928160808107004d1d0e27287428323594c6c0418f831e0644438459987be3c5a240c59908d21324240469f87161a7a30bc4dd0c2d27b62d2851a937b26f4908485990b221f44e5c395139520161c08804936720dc30646f78b8a132440146b5833a3bd2358c3d723ed0c7e379831e89c3579418a92b289bf1d7c176440b905e20cc8e391af10c21fec37b8d3f09be138405d80b908fa1ad4358840b0979215e05e93391b0101761ca830f051e017442b4905a966360243cc5a12d411d6e200800f001a08423abd69f0cf62412344c4670cc611822fec0e70bf918be3b6895c8a0704444f241a58c5e0692206c5ff0de6140a205c40b081a1a2209bc7a907465b4443c87570eb604da335c325295917764b9890f1222495c2ee857113650f8695c88090cd60f824f3c6b906fe09224f1c3810d7208a412442cd87161cec676832505261b3436095ab07c654ea08dc38902b60eb41928293289a576416695312a5e0adc1f1811a937b20d449c95ba93671cb43eb86f30425269e6c08aec933b24444b98d03019a199c18541a1899606824c7c721149d261e1af8351059d04de4278506823704dc08d497f9b022b9a4bac7a1060a0c0c34a868329ed225e1cc8a1d06ea54ac172889729f91d0e2d694ab0e85240e26d8874828305044814971817a2ac24a6cb7d033a2e0a124cd81017a09224a2c4cb2ddd245e2678ae891eb1dd447a49158dda133448f48f5865212b2456c5b7115a0b0a335c66b29ed0d5e1ab854891db02f457b43f78b5a0fda44cc5b705850f2e2c983ca8c1b1e9c4f642c38b26183215bc2c3056d20ee3048898811b113c51f402f805e0232104c2091075034e1cb80d291bf005407648b98ed226ca326c791117118b61d5864c81c718b4071423f86fa08fa42fc38110bd235631289e6918f0e047ff48c5872629fa45fc1fb118d22c60fd9404863b07ec18e48a9872a0e64586489381aa522a42ec9730716217418585730f861b341eb871b28811c8e2cb83730e45222e26584cd188121761c5830b0f89203e5cd801d189d202e1ca880a83430e840d0480b8d7206f23f9c3952b611f6e55296008f9716541a147c989962cd2237d5910e7e084a11cc46f04711eae1bc8bea8f0313a40b3476388821d8a13cc5cf2ab21e0413c477d961a03545644777a3521b6a33cc67916191d1614d82128e4f0354584472580362b6a36dd26716111b465658adf003a2aba364c04508091a867f781f51f6d19e69338ac88cab0aac2808c2082c307d40b043e587ca153a31cc54702b1014e0a2814b00a622c22fdd1f70f8616b4a4a427984f20c1a0f0d4f903c204d44bf45f78f5e18e22f7c4e511e9179620986610a9d178e2b892e6892b13ac24a455f8c064772290c783060d0f96275878680db01b4038943486d31dec109413989d604e21abc1e90a950c869069419060d04ee2b9857112b250642a540f3827603ca09cc77b0fd1007e00f80112c7204e217cc2f50f450056143801485eb117c030846485df0bbc27e84ff02a23faa177d13702a214047e84061808a5af2012c02500c207d40fd906e8593253433c8e8703ee42f215fd09b057e07ec0f690d4857f44240f890b28543441c0f690d280c301848554233a7a61522117c82f235208968e391af11b23c7a10bd2c7057d06ae0dd82ee833725cc38d82130de6206a050c8150d26260200ac5d5014206ac1129243002a2cd42cb819b0b6e18345a088d9125e509c0d6c27f15f9066e2e881ab28f6066a0d5c015167a09fc00a80a10baa552457e8b37167e16dc08f942706d22d0208fc381023d068606a898a82fb174409788dc823f24cc79d893881f316b448a40f789962d0a061c10b2b8502fe1c9839515f5005613f80150dae03dc2ea80a1044a061c09785d129e602fc08f81ab09a60a14061854b0ae6160c2c284eb093603e41f881a081874ec41c4866d29f21054061817d10a60fb417c96a483571d542cb96630bc906861d68654823f005436b80f70baa02840c3859706f60ce44768c17050a047c26986932b461c3439086e1250e2de456e8b2f0b720dcc18988e4823f02842ea818706f60ce400a822501ee02fc14281e1025e305c47687550dae17442cb8917023e1c8439f87910ece11ac15086e1034250642a58573035600348db849b098e2fec10b8b788357030c429809a83430564164816e823f1e8c01a848f06262c9205fc0150dae1754050822508e6061c097816b0b2e08f4291854f034202fcb31920d2312437c8c8905100ca196c173811f1032207447d88490bde073c1ba83950b6e49b205fc12f12b2523436b84d32a82128405f80c3a7620e2493786db06b2030a0d0cbf109d604bc2a789590dae0ce43ce87a10e7e1a4c34188410426003415084030dfe178a07cc7550b2e) (ReplayFast.packedGroup 6 0x99646f8201003a499c8d4887d0fe6303a05bc11f0df602dc00e8c5a837b007462a40b7823e1bec10080b70b2e16ac2728c5924ce201441740b78402237c62985bb01aa499c41788332352471c8d7885b11b222bc274816502ce31648dc891b18662fd48d791b929fa18a43d38033074208a405b88510d66099438881bc823f03b40048ac51166002456280090df6047c2d78015170a21f4103892f284e2b224cec68b0f31047e5ce85af174216dc08f9427040e2e8a4bec4cb0b6e5aca449c5970fef0e8444946fb95f20e765848009121a1fdc143839c84fb19ac13e439d873a2c0c241d5550df60a246b6439d95c2120c55985bb07060ce458683a5073a047c3e8855b0eaa12b457f4945843a2bfa241c483161633b439d85af0d5e5b9c4be85bb15c22c044a28afe89072e3c5bf8b9119da1cecb2385af0b721abc5c68b8b017a120cb738b888fef243458480090fed25f6585964716051fde3c583830fee03b45538b032e1a236446d91a90cd65a0a3fbc7f716152596083815892bf0a4c3b783af12e9254625b939a840f0ce45328ccb040e1bbc2374945817a120e2678482926f56cc69e439d86fe16ec2ca87a70bbe236c8e391af10aa059c3dd828d0526090457d839d10a1244e26685e08bfb017c2fe8164921b002492146b7864604d43c183070ce2153a166d5490599039608c80e480131adc004818115f9234e30592a08d6f1adc00481811621231e84d9171220e45b47f2864b03b123168a19187214637448af48678146420c997480b91b65c3235bc18100121adc49b8b3c8f971334599477f8d1a52a2374cce329fa02d437446e598ae156462446b780121adc0c08b3c8d6f06040048b4100121adc0769427127221ec19c970d166e1d04ad1803516651ade2dc8015104a2cfc5739427126646bc4698b351166047c59b41d78ebe2cb209bc4d3043903a61d187a904520df42cb8d1728725b440eb88d911b6238c372875f0d6e21c48e38247026e03a40b247198aaa30c20e2c4a9146d02ee1b985970176219c23e926080f30ce442a400980f20024584407980f2002458e407980f200240e280150b2e0e544ce95d30baa2ddc7a78964838b1c641c58973038a0332395caed06822d9238ccaf306822dda2a8c3950225141e8d080bb16ad0716379830b10de1f0a0d3cb7515e6202c5ab407980122dd41ca81a711be005403c41a796ea0e540d341bd81d207120d3c3750782221443d887f238e06f43578a2b0b2e0974b5085b701ea4684930891b099a2d841938b4a80f316d41ba85970baa0f04515926d24c221fc39085591e9e2d2c2a8919d16ad00260048079034e552457c41a7801201e4aa486dd0bba2c541e58b2080f3002403c8af9059a1fdc4128597017e2bec586856701da1d7c58185551a2101e6004807915c6165c1a08b210c0a1c641fb80ed162e2c542da8555023725146c040798b2e0dcc16687f7104a159c076839500f100260048af9034e12bc5858597017e24dc08d8b0c895f0e2419c815b075a0a4c489952f2a620f8a0d3c339034e181428f8aa701da1cfc5818d032b465c342aa84dd0eaa27ac57f41a795c22c2c19c8b0d034e03b425796ad1a7a1d544898afa895f22a4ad941a7961a16e45708d53160222cc58188c7038d00261ca800911be00542da81a7163e16541ba8507164255ac58788eb1a060a143aa80a3159a49840dd8859095e4342283c8df072a141a329c7692bed141e1ba85950b6a4a1c93694770e4215643aa875f1626292458741a780120ce42cb88df0b6a0e5449b850706ea194c0d38a5916c9069e1ba838911be16d41ca95550e825b840d38b3115be231443f926d24c215442ac84c716b61bae10e8b4e8ca7165c1ca811b86ea0ce446f85b524da4a1ca3b85590e421d543af811b2a522c92283c8df072a2de41b9850723465ab2283c7550ebe244c5974009872a595c0048b1f15c6165440587f3162a4a1c0de88850e421abc43d85071642181407685b72e1a498458b84c7234e253a283c7f310fa24bc1ca81bd0d6e1acc2ca928712be16e43e996ad0dd61c3c283890d118e1caa03cc5b5078249b443e8555125e2d9469e8b2880130ce43bf85972cae0e541e0887d10fe221449791c7235e21ec03c8af512a22bdc94381bd04ba5a8443b85b90fa65ab43e586290066140437586e50e1e51cc0044079872a595c1e0888510f621fc8e3887d125e165c5079287037a202c31486b300f22d6c4be85b90fa6194cb564079941e0e542cb92870e42595c1e0888510f621fc8e3807904ba16dc07a9261123613345b28f4d169d194e375870f1236194a507c3952cae0f0443e892f284e2de249bc3390eff548c28f45af8b5e56da3bcc77f0ef20c6c49b4a0d8b461e9c50e863f2bae5afa4efc5ab13bd26561cb80b892d71abca994967865e056249bc49f247e0fe450a485d90ba39bc85381f720d524c61a7909082870044006814291070e3c1b5486f8dfa033242ec85d03e207f473f485da1c607bc75a484f909e21740fa81ff1cf9217687081f31d65213e88c8e8503ee42e2426cea32cee10c474a4801809e10023a8cead230607dc86e4743a7ba5af2389d349044d19d6498909a8a0b054cb19822a89031204a0d887889c31e24b06866d12cd0fde2d786d30f821cb4aa2834d2c1225cc27c959d0425))) (q (q (ReplayFast.packedGroup 6 0xa42010c12f076249bc9d8817d01f2165c0838523098e11cc0b583f30d12119c56d80210bae09d413687070d1a4f2424f8213016a2a7c3aa8b2d16ee0cc41cf871c856b073415a82bdaa3e042c46892510a3a15ec6b688dd029a554a15ac597056a03b42db878f0bc10ad60e68473076205ac14f8523025e49bc9d8817d020e09bc0ab8adb056a038eb3180219fea4144758918f01ce016408e881923ea038c8a18d6d04e2008215ac42107e60ad4269917f20923fb489c933b23fe35ba15ac4d322ed09be0838159059e399416841cd8e4203e40c0815b039a131c170951f02160434076834300820a442b28157056a0b0415e826f0aee00822b2c29101da15942bbc5590bb21b9463a969118e5159688b849b965a0c4c59e434387de5704af9857b2d76524c0a5809711b90b860e680f90b2e56d4b3082e101da16dc100856485c3131c1d8815b0ba204bc93793b102fa041c44582b5057a25642a7854d291a0b542c284eb07e615dc31d849a839b056c0e6810d01da1e242db88af05c205340ab82b505820af431684d3008209bc385801a85c3060407c81cd021a03b42db88af02160b844598559068522ce8bb91170e16461c0ff81f503f63ac486f92af21450b863c484d3064e0b84316870726624dda1a1c5970dca31cc1a18c74915f165c135c5070bc10436a8f810d02f9073607c83b102b656d4b3081cd01da080456d88af02ae0ad416082bd1c260dac1358020915f45dc2698417222e46448af853320a204ac0a581e703e5073607c96612b6a0ec40b585230ba204bc93793b101ae03649df817d140a222c0ab82c10a9e0b5421084d30399222e16782d504d10b3e04b815881f31eb41c580f9052604b41918131249e4ab411a81db140a0b3a433c31309c520962da85970bc2236c407d1c710cd03e607c880f0e760ce40cf480f81f252d40c0873b0f9a03b419c880f0b2e209422587c912c60e642aa95a31a221d7c2714825a96a165c07685b50baa178446d91c7104a1554433c9a716a1209639d83392b4613648bb480f8b5e03e23e6c3390ba204bc9d888dd020e57bc16840f9850203e2150c3b10ba204bc93793b111ba041c04a967081f3060435f82a101f11d1e07685b50402165c2b2c78f0bbd03e635f818101f203b42da85650402165c08587470bc2147446d88e31ada471c3ff9553245a2fe22b2c0f9030203b42b288d9125e165c5bb8d3d186a20fc5f9478f91b224bc5bb8d3d1659141e46c892f061508062ea8f4e81f3060435f80f904020a8622587c90732141a100c30d0b2e06042db8b770bc2236c47191c70ffe255c5fc40f98d7e1e3c1d8926f01b2035c50293b102fa03e4097818102b21cd402182a10896222c26585b90732080408942a1a1362b6cb31827105411f0e4bf8b348f1f165c9d883b124de036406b8a05025e0e2c2ea84c709b21cd40ac878f0f8a25643aa8b2d2dee2dda3cdc7090f851e3e1c587ad0762056c15a826d06d50b863c4918121b2443c1708b2c8c5b41248c0852d22ed01fe0a8807f140911fe20e8293064a18b423f831b0aa64f2213ec5df11b246a41d294391a22540caea853112a107761c1827c80ff077403f4757a66255bc33dc66f0a9d1626316873f0e6216242a9831b083a4f2230dc2810e161c0c9fc879a82db5a7c3ab867b0c3605b2388d177209214ac8ab46b3885e456222bceaf1cb214cc74b43e58ae6510a1abc35f06a20d5a1d4c35f06a257620f9d0df03e63ac21abd69528410d2e8218533229d0b2616493af02dd0cce1be859702c90c2e5678d3d15bd0b3e1d8815b25f20c2c16742918baa0a42198cce32d8e2bd2148d38515a5073684d8fed209224d40e68ea884d30f942a5426580f6219a086c4e50219047e30185ff0f1d008e1d494030666008c37786f30e024f7c10940c3851a0d2a05bc0ed016e002437d811f018506866a98b748187030c00a8ab11aa62b1a061c825158902de37d81a1016e002413280c3003a2d6a061c0150186120c00e8b7681875b741d0801d0b761df40ba8b7901862d92132c78b0b9e496c370801504d22bca0d0c0b70df600240d0422f8d061c043838221a792084a0d0cac5157a22cc2cb85af002a1e2c19883830b6e2b1c55887a704520dfc0d08ac90746088446c951908ad08864bc85de83431e2c2db96e70d26134c25687210eaa1864b64870d12421b8449787cd1591067e34a87a281771a0c18d40b781da02dc37d8009017608840cf8593034200544128b8510fe46bcb2c4221833e047c55c419f833e2af44128220833f081c407411f8b26068205dc0bb023e067c37d4225a4060d5a110c1bf16b1080663b855b18c5047e05b811f01f2313405d8c4b03421bea0dec015167e354c573411f816e1bec05d85bb037a047c62841bd98b2312c100829118b502ee05b80090df606f41108ba9072a16dc05d422184422eacb34839512f908861008ba907962eba0dec009173d047e93380c3870208ba05bc0ed018602dc2d7811f0df6237c10381bf003a088460840c3816e1bec08f85af1166081c0de88df0b7600749338c5d17fa20bc8d4837f044902de37d811f016e099446f85970d6613942d5810b0186146c39080d524ce597441791a9099a46bc43e955b0fe6300a359d26706e616ec41791a9238e46bc43e88d90fe63034527891b1809) (ReplayFast.packedGroup 6 0x11a0b2c18100222c420a0c181168104c6098800901fa22a412e413183660594008813102f6471c43f88db2e1a03b44068b7702822b7a0d9c1b302cb0e6414a85b90b2200445718165039a17841cc85b90f520dcc2c8825d078213cc43e8875125e07120e6c3990f8d06ce0088131238e21fc0bd89e9166105ee0088b208263579459040e99a7a20a44f440c38aa61ab205bc04b2a6500462cb829f002200249218131053e06cc19c8011016e0024061855503b22afa061c29f002202dc0d980e900120e0c086839d02f608a409883390b6a177c56388db10f61e9c1bf828907c22adc42a839b018503a60d98483053e004405b80e90aaa04c40048abe81d30a7c00880b7039a05ec0988009073a2b240748ac682f704c414f801100122ac2098c597053e00444868131053e004405b81f30ab215540bd41d98e825554afe94b482f7073414f8011073a0e840d98339016e16d41be817b031e46e439087a30342555410d94b483435b9c5a2417b86722d8c5a68741289e52d2098c011036605ec098819990120f8410786ce82630a7c008817b026224320bec2e30cd504c614981cd053e06cc19c8011016e148c1c183490262345cb86817d03ba301a098c3a707060a4c46c813111b505ee0e6829f00220e741d081b3067202dc2da852303322a9c0d087f70ab215540bd8c01180e0dccad1818f131d06861dc8179074206820ccc29f002200242ea8187053e00441ce83a1036602dc291848303322b920e6c1b3021b0ce4676873b021906ce0d9829f0022002456241b38b2e0a7c00880b7039a15640ec839d0366042c57983a109e216d41be8b751696063c3dd8d530d5e0c9c5ab41f3853e00443fb839c83b3159c0d941cd853e0044449839c83670a7c0088009158a0a7c008839d016e165c29185d51e9e1fda0d0d05f02322b920c7c921125646a43fe817323521e9c0ba818f0bf90666abf811920be05f66048555181505ee5fa855517ed05e65768af315ce15543c580ec82cb16e41cc811280230a0c00841318cd6503c6084101a42203b207cc78b030d03de46d85f081e34754b6440e3a662079c332846481b346a4aea407f8e425a3a021d3310cf6079a017d6950d3500462ea818719ae0042010c1a116ad0046008832300420544017804305a2359c3d1404381f20a7c00882932c7e008401794b50b2e0c8c09692ad2ace4d242db80ed026256fc1b6815103b6260c0ad872104121e44021809b084201fc2aa858905ea131c2f088db235e1ee45b1407fa22e457c85191871fea193c0ec4043808a025c03f91172146461c0fd88c4805f0a4cb1f832302a204b495681db130600bc1688043280e038c993402f85260c8c09692ad03b6260c38b936912c100860088293064604b409883b102b600844ff81590202041c50288dd0b0208d42be857f0166036406587a30d1611fa010c01105260c8c09692ad03b658fc4c1802102b24d243c293350216041c30182010366445c7589051231e428c0178421080621aa03fc55900fd0366163936c80ff15545a2401185020042010c12f12ca038a008c0210672004406c807f02ca01fc008802101b216dc0c080ed296a0ce41d8815b0baa1e8c3ce869306ae123c26c80f7056e03c43e488672cdd03de1d8967102b20bfc380827a81e3165c41285e10aaa5c04283407f8022008406c80ed296a0ce42ea873f0e6201fc0a5815100c2501c07884d926ea21b40bc85f301ee18b20bcc0ed0f421d84aa880252cde05f2078c5970d2616dc07687a10ec2121c01284c704d501fe07c8011004252d406c873f0e6217542d883390762056c0788101020e051416382bb0b02237497c857f04260dac34182350f4219b403f40f18e7e1cc420e94b506720ec40ad967102b21294095817b01e205e418c827b0ec2564c0f3417d904a155446341798762056c16282b903664be49f040d9867203e40c083b10baa148c097926f01c603640839671059e011402184d902f21f24b3784e3078a254a0bcd1772272426c7f686312816272421e884122f500860088020808f09d4386402181f22d5c0d08af280230a0401080110f9a0ce4023816582a20b440218178808f03e401094b5030200443e680ed0672011c0b285590aaa05e4ad18c69188628846354165808e03e4010859700221f342db81810672177c46d91c702f20b4407a84e902c905e60d993af023e1e7a023c02100220ce408383a9008e0b446b683b102b259c430d849f021b1c1c3d1401185020042064c3390541004607c80210e82165c3908181021a03b4008855516c62d94b488b368023008419c8597021a03b42db80110e7e06cc2ef850702f2445c85181fb03da461c06490de82f306ccb784011804204340768741002215642aa8b45012e05f2008c107001a00440078021021a16dc07685970672177c46c892f033205e4b38873500861064185911722be414485181fb0a66461c2f9919083330ec40cc814b008a00fc0bf85710afa241a0ccc021021a16dc2cb85df11b224bc00680ed0672445c1858eb103e607fc0f38665230d05f600684d30331043619c83b1025e49bc0718107059e05644e69513008a15cc2c1953d093a1864aef40e3a76205f2010c281039a008415e874680430ad40e68473076205ac291812f24de4ec40be810d020e09bc0ab802101c6)) (q (ReplayFast.packedGroup 6 0x46bca29803481ef040cb6e8591034e57948e380f6834f004c008811b956a046c58a417b854a5c320adc5bb23ca177a0a0c1cb0f71046e2dd8593023504f631d874a825f164c26783df0ab604bc46d85db0ad615a4452412f914622d42b6412b8076062c0fc8256824f20b4b864125874a0e8460d4113824e0a62081c0132485037e2db890b29225a2200fc393003d035e4818804819b0a3cad6921081630e8c48a40af8f52156413e40ab944a1782054c15f016101de1d080d5099a262a023c9f92ba9007e1b9828f0225004e0c0814100260ed42e987af008e056c00880a914c204bc4d884e50a96007c4298a9900ee2a2c14e80df0bee02bc2d68882815305040548013008e0044055838f019a1f2406b96390206069c58440d7815203342638013008e1754a9c8cb3029a09940d996872bce1192066c0a9002603b40558011071e050402380d72c720334081c1bd1a05035e00980ed015202ac0a08047196605340d980cd8b6a165c2f088e30ffe236c8e38b570f8605eca6b8780815702a400985d30f5e011c0ad85ad12e60f440668d03110e1efc36686f30c4e1aa4b588145196502a60c08047002602ac0548a608157004c1da87af008e056c0088103071e035c263813d028202ac659963910a606f409240ab8022011c00983b50ba61ebc096814d0366571443780aa824b06a49588778815716ac0ad812d0256049405882e50d5602aa06bc01102060e3c2cb801301da0ed43d7804702b604f40a080d7196658e442992b1037a06a44488778837b0ed43d7815b0e9209dc06640d78b6a004c023814d0bc2238c3ff80d7036727bc28f41a9ab8a0a74739414199ae004a09ecd030025040e00980470da60f4206bc1b3167902c62d5858d08da277a009c18101ae011c00980ed016200443d585d1025e4b7c3aa81c50206254c3e483992d5a24cc49784cb15d62c5469396171419040e06b8047002603b405885d1025e4b7c3aa81c50b2e5abc0de8b348163011c00980ed01ae00443ed80b081d3208c49940d78302011c00980ed01ae00242e8812f25be1d5407481c50b72165c05495a70546040c1c884e10fa204f449d8b3d035207fa054c0d709ca1744097854b0b56273403b80df07de134c0544103825e569c1c88d0881af13942e8812f0a960ec493789cd00ee035c0a040b18ba204bc96f84e50a96056c3d685ad2622040c1518299139a01dc05882028207174409792df09ca152c2d684e10a36145c08481031abe077c46e93c1044a054c113828a81d303b42d5815b0ba204bc27280e8838b2bdc0e2844b0b6e07ca0e2c047002603b409781c516ed073618d87ee838b056c2d584e50ba203a645e86c308d623a2009c0e9002607142658aea838b06040e2801301d2132c0088b15166a0df42da834116020a0456a8315101a25ec472887d10fe12a4497949f0a4a5ab20e2c01301d2112a009c181039a2bdc57985b5008e004457183790b2e2b9cb5785e10eaa236c4718013038907360c085b5039907ce2cb898916b507362cb80e90bc2236c8e387c31b0220fc5ad407f8b2a16d42ac803500fe176a074c59701d22bdc0e684c7008e2bccb6f8af5043a133457441cd808e07340c08ae6839b004457183790b6a178457988db11c65b7c0e2c7ff15ea349c2f640e9808e0604100820f098e07cc07481c5039a2cf410e816510ee274c4bd41cd808e2dd436984cd0fde2d2a0e2c047025a0a641d681f3098e06042cb85ab0a460cbc0e681c5043a09743e583770f520e64b1196ad143a1d54182828d141a21c4693822911b629f457f425d85022374148857b100a21fc46d880d04d9073608483fb2b42425a0e2c181008e5b7c59f84c7099a0d045a6825d161503a607481cd165903a626396df04d608740ff80e9038a09b653e8b3284d72cfc0748b2e84bb24f40a8834283e7011c008894f0fde1b4c0f9420f840206042cb85b5008e178446c88db125e34f441f8b23025a0a6459e91af238e16acb6f8b3f100a15ec37483fb284e237457e42018302165c02380111642080426384cd169e08743f786d316f108065a085b50bc2238c3ff87f3101a2c341408ade83ff133459241f3898e2c7c10e894e83bb178453e84c70dd507664768b5a839b2ddc0748b3c838b2364471892f0ffe34f44f48b4082cb15645a5414187b25702098d04722ea14ac8aa4113861e2832023c131028204c45b080470c0a0594098804701da2bb42da859716060e5447781132d662d442ac84c7168a147c2ff877e82cb335c0234131808e04c40c081650c0a2cf20b2c131008e059400486052bca471c43f81b3961205ee3f98af282cb04c40238a610fbe04bc0b295e5238e21fc4f483c3061a09e4596416580222c72098c04701da5c3446d91c72bca335c0044047826206040238b030e562cda098c1310302011c0088aed16ca2c5c59b816516522aa45b0416587321ea41be8597051e27a4187887f047e353c506886305622d445b18721148d04c609880470283060459b413181da04c4023872b160504c62da83730b2e011c0088b65162e1ea41cc828115ae203418a887d110a1c8c47296b3125e12a4b56852510e5011e2c88131028216e40b295e523b620848e3892f11b65c3433e85e10ab6011c0c0942715f9011e26383b101da060493787c916662cfc59e86d30d26) (q (ReplayFast.packedGroup 6 0x2b720d2c1f90026237c100956b19ae17744758285167e049c00a80a315fa2c8c56881bb034a156486f42018406004c4f082008407080c0768b61138e471c405422583f2490a101c015002508060ff820104062dd45ab8b09072a083e0928898840708045ba8013002a03b409385b50b2a2c245b08395024a177c2f083cd02c908060fc8b3c83ff09fc00941f9850e004a0f9d211023220bc29c880e83bf0cbc1f18f34812724f44e78327012625da0e6c32f03970f8c3d041c58d86128cac98a00837b035458541b39ef23dd42948f6a835f2bb40ce8ad6835317fc269877e834f2bf406a8ab8834b147c3458b33166e06cc1fa964e806b4ae43778035065e1dbc1d7945d0d9e25d434587448343436c85f84411cf105e63d487a718fd02be0cb819d068a02ba0b4c57b09dd056e1fa93568017002c18b40a38146340a0a0c31b2a6504be31c87a0825314544b3412586f2236cb1088e282370e3436a85fb04c1040e04f8a0a82030dbc49140a98f5e173c27289d5025204cc05489de81ef1a2c11740f18b560b92072c379055d037e1cb8196815f0df442b40ab8b8a200a012c57d004901feb6f896e80ef16944fd4047872e049201ac609081900962ba8614804300e40d240138042040c009802500fe2bd455885bb006a011c495887b0585011e8dc87212dce2bca01ac0210206004c0238ab10b76165c0128af500ee178446d91af23722ba43908af3067600d203fc021008e2baa03bc91715d5009608180252c8e0084579404780ee011c012802115ea04dc57440478042011c5794077adba040a023c0250206591c2cb85ab0042011c07685b71226236c42f8af4808f040c19d80252c8e165c0108a7d11b62bd48d783810f721c8401a4021808e01fc03b802080ff0094023810300ee16b4a3786af090a2d5a023c025008e01dc08196dd09a608745ba4077804a011c03f85bb02060cec2cb96e7095a1c843aa80771aa65b24490892b235224bc3fe887b1a865b1c2f084c7043a07643a4878b02022c9a03bc025008e040cb73872f0e7a01fc2cb964700ee1d243c5883b01da0734597895301c901de081833b008e12b43aa807f0b2e0094b238b79074a350c6848933125e131c8e38a4d06665b1c4558b58808f01dc5a5807f0206009403b9647169a354c19d859700222c4c5a185ab008e2d3c3a4878b164a03b4908882f238e46bc4eb88051abe1ba2023c0470d2a1e843d187550e4203c46a1404796262b4c0d7819d06e2275c8518b25126620bc4c0804701d901de03f8597020602ac03b8283161102ae0818289020602ac03f8597004a0cec00880350e425b24495887b14fa03b43c585bb0bc20df427885d5035e260405783a5031e4e141b881fe815f2c8456f8371166102ae05580af16ea02bc081802500220e1cb6e85ad28c6032c58e8adb23421ad2057c1030512004401281032c8e2c7c19d8add035e06741b890a3165e15644c080ec81570a24081407f82060a2400980af00fe0674557407f8026009403f80ab158e00440d78137019639ac77a40ab820602bc01280130022591cb6e80cb1cd60a240d7894d1de901fe0558013015e2aec1bb8ac502060094009964706761e2c56380ed136a01fa057c01302b502ae0098ac500262aec0098103004a591c2cb833b006a1c84055892b2d922b1a055c0130b2e21ec05589b50bc102ae2dc8ac8804b0094576802502362bcc01280ab0206037c2aa80f715ee03b405788f502060cec0578ae52bca568c14788210e42347c15940f7804a02ac08183b901ed046e0088ae281ef05e406fc379034d02be57483790ab6069a055c02500262ac2012c02516c2009408180130022037c2cb833b157e2d8c057878b137202acb648721006a0682055c5bb124224ac8d4892f10f602aa057cb631aa62d4458b83770b2e0cec07680af137203dc256869309a61dac3bf821681ef2d1403b8283160502be2dd833b015e2d140d084ad0e421d540a040df82060cec012801300222afc58b85972dba0a0c0658b51160602f40b44025804a004406f80f723b62c7207bc9c1163d037e07b81032dce0094008833b0d26085c321863b0c0217fc39085910772004c06f837f0f72249c45b81a901da04bc065859106fe5b9c39087b912561ff4af2811b156906a62c8855509ba445c8c390a3063a142206fc0f702060094008833b095a1d5400980de825f1e2c34984d30e1a0a0c37c40df958e2c7c1be81a72bca155441080ed125e1e2c6a18b78804b037c07b81a902065b74097855501da00945ab88ad283d009608183870026004419d84ad2dce1a4c141878b11ea1c5c3b883d728de15cc2b882250512592c01286d0825f04bc0d440df8026040cb6e859101bd06a608196dd0196004c008815b0237046c58a8555017a360458e80ed10420cec3c588f51e162c8468f8b0e82b7004455a412f86ee069a07bc0f7295e04bc07b801300220df40ad81a71639056e4e08ab4825f004c008812f0b222aec589837d02b504be08196dd0026004408d8377025e069e2c8815b81fa056a097ce6b157a03f409740f781ee156c00889ad020603dc2ad85912dba0a0c065801302060cec00889791626537c57f816999d23c2c11483a102d103de081833b0b22004c07b837d034e476c07e815b158d069e0088ab50b76177c46d8b1f1626) (ReplayFast.packedGroup 6 0x7cae4826100f221fa066c2250046060413c80e50f6a0e642e1825d06fa0e3c19c94792c4a479a054c25d06fa008c05482770302089413e83a304ba08a42e187a904f2046c1489427126624ec42887ff077a0b6c16c80cc823708941d182290f52046c146834f10e2551443e81c7045d046e197812d075a08a411285c319e60c140dc8755019b1bb41d182670fa902a6011847304fa06040c84023804609dc0668187015209ac112825b0236294c10184690dda1bda08dc7550235064613c827711de0972066c02304ee09ac0668187120a0a1c12e40cd804609dc135827d0fbe09fca2e80ed04ba06441484023804602a691b827c80470a3c1fb822f07021e9c135802304c2033413c9267105e471caf2826d01521d240768909052103361d0878b050e03b412e9267045220bc06691c7052257943a4826c804709ac147820701da096c19c895f0522046490888331062216c434818700460a243aa825701aa06aa147c18704d648dc13e8225050e097c12e41f9826a1dec14d92df03f1039611780e5050e0974141818104d609f4b6e890504ed0396049829101ca0c340d295490e76159c2d7825d2b4609b4b4b827701960d242cc820281cb09e4165826101ca244441c8721123209b2072c28f05a609dc1c9825d01ca065c19e825685a75b7c523941104d9039612e839304ee032c1a48197198e095c07286952c0609b2165d54904ba1cec2b385af0672568c136827701960d24b4b820307be3c0a162c2c505a60b2c1718e9686af0d5c5f242bb857610e4216902a86d7180c1ed436591a64cd21b1d0992a050d5e5ef872917710d2605e82768687135c349845f0f424b1cb61434192b60cde4a0804f2dd10cc61988fcf1fbe10f47ee433186623fbc2128fd4866310c419843339e4a3c3c2138f1a8663109c7e943278b3a317a14ac4ff05290c76b0c899a862f1b64363430f808a4bba17ac7e707fe01140ac42eb85d643b4877844321e10bae175910708724442175c43d086e4422174c27904c209f4148825706de272c44083ce85cb0b9486681ef211d0b960fe81f720c50b8e169842d1d550b8684d96b52c9a39da169c2c50596110c2158e988597111c22286b2858b2134b3b844908664542161c83d22050b06294852b20b10af685d81f1041d0a869f782d30c7a0a8215dd0452076108c81742b9a1e6442c23d8f08856f0c8ca6d423f86ca2a320bec17d078106ee2d1839912ae479c43f8721235e06ea105c20b028a250a0ddc1bb0f45035e2d187a710fa035c43f40e5861e0a3c072859d047e27a215ac3370f41012e025907c8567150445d858c8563129c29b417d864a0a4c43e817d10fd0abe1b1800505950a96341868b0d8a0f8c50042a1809e101214ec613119a122214cc45b008a100a14ac43d23da2222004c00911190a460048b2a84fb0024583427980122cea13bc00916a909d6004856084df00242ae426d80122d7a135c009158509960048c4684c3002458d425d80122bc212bc00915b108be0048b70844b00245b9420380122d220b9c3a50b8e2844499882f1a8605cc3aa8502840307fc100820303e2408c29590fe843b07ec0fa906a841f438c85381ed2235080e858852b2021080688881f1216907fe83a939d20e501ae03593c283f31d3438f4055873201520eec5a90bd5075e3d887b3042506ee24795f12ab506960048b3b16560c3c58d419f87c606ea0bdc46901aa17042d187a70816499a009c5a30f4e004a0b2c55714b50406a138829020100c62df83990f52168c50e91a9125e5754a818d4328d214c4018401381fa13746b98921125621d43fe80132839049e3698a470bc62554a99412589264fc208dc009160e2dcc8828ac281d3492410940bf8ed21fa2058c33d033d028e34981a9042d024e0048b6e802b075c5bb40138b361ca423a84770a1612ea008cb232afe2ae2004c1ff0012237c0094009844a0604008809301460e6405880130b6a005411280090b2e2c2441c8b0b024a178453e84c7128902c61cc8013002a08940048b09160220e444c81251615028e00a8afc802300540088b0c81270054112800902f62c0a00ac1f9002a089400480b1044a002400a80a3044a002400a80bf0026237c2cb836f0dae046c0938a7d1a3603a4b6f8093169903a60b2942701d20c9a08dc8df0dba046a05fc5970026237c2dc812702f617844b180bf1072028c4a940bf87962d5a058c3a3017e165c37680b1123e2ccc26387c9043a06920ddc12d272d06960098b3f167a58b405f412786de0e8c92f411b82f62d8a05fc01311be05ec59b4015844a060408d82250012005405f83950026237c2da85950f6a0a7c00889b9024a077208dc2250012004400a81f9017e0e541078b5a817f00445a04015844a002400988df017e00445bc8839002902fe008817b16c9028e37689dc802b2ddc008c01501460044112827f0011028e00a80a303fe0022051c1ff0026028c00a86fb017e2c7c0df8ab4817f237c2da801512e6177436a838d0bf60ba408d87190df61544051c01503f22c4200ac2250402004c00a851f2ad6335c68180a306f20a140d281bb0026237c09385950d1616d414f80bf11420494b5f83bf23ce38042f08a7d08fa21fc39084c70f46471c0ab96d32a9603d45a1869d168906ee3aa8013040217745858b2f05d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe940f980fd161d06be0a38b2905da2cda0bfc55702fe046459441ab82ca2af455c8481157d067659294df03fe20848d49211157504b60a8949b02da089c0964191805a1ed402380e50b5240a408d87670ee21b048fb83510d5a160c2a5936313b106064b984f882ff05fc8178425207505fe0048431205505964b88abc80c71ed402380e50f461cdc3d092c72c0606140168183287a40a408d87e3033a1c343f880ed0ec250ac1fe86af035e059412d80e1051605fc0c08063043205b2031c2eb01da06ac0a8806306620a9c0c88119156905fe12d817e835f050c0a59483035505963da804701ca1e8c39b943d205205940d8949b2a59059608d870d0d5e00b43da804701ca1e8c39b9603033a0ff43d087e328564b1c3f88761030a03b43908183287a40a40d5815102ca0a040708063035e2c945c48c19121230520d7c33105d60604153819102322e1a0b2c12d05d619d40b282bf03f607b48668423218104b6592812d04020c441898c2283570b140d2c2271cc604b2016c7b5008e03942d4943d0236135c34984c10fc6067438686cd0d820694b0187a30f420be40168342834b032c0c287e301da060c814815702a60cf40a6846728ce0a2c12d81a5080a1ce403b41a588ca4d24210802927ba5944324866d034a24fc0d581af0a5a3afc75384b11c8d06be72f8e57096239120d5c1ab035e070402c852d21ae43a49f2906c8383405c79e84b1203506be872852d203106ae0d581c10a5a465c85481af1f0d070682a900b1e8606be0f793c4835707dc3408c96834b06940d581af00b607040fb878d11f23b5a0e0cee90a5a3cba0d7ce430a5a38da0d5cf010a5a3b8a0d2cf291c7e3bf473493c51da1067e0d2819e80e7032ca6f8edb1dc23b7476c8ec500e63b7a0d2c1a5089210fc7ea41a59c9e10f4724419f9fde39342208fd28033106400b8019038101ce3158072833b046c369819d0e1904b65928bc917aa2ed426f8b7a808f011c36086cd039a04b42d480470e0a1a0c1eb96f9117105fe5998ae91686065457f412d825a0ca402386cd0d820f8cafa412d830e011c36a832f0d821b341d6812d033e27fc1eb81d503b60a2a023c32f0236011c92b81ab121e15d492482130d06072a023c1ab0236011cb6e96092a8a0d3c1a68351279206bc1094047808e05fc39b81a5039906be1f1832f03be0c0c0ea828a82ff046c0d2870d270e0cbcad184d8808f046c0d2870d008e1e6c3e083510a21011e02381758b52007a023c11b047218240d2870d2c020b348fb946f06a21ab42c1804709b205d40c38151025a0b7439a417589b205d40bf8187025a259a0bfd63d102a481a0bac4632d7a061c197812d061d011e08d91f706da0d341a7946f0c0206943869601059a27f426b83fd02fe0a0419689750eea5c1c0768183035e05b4a6f8abb008e17040ff8821235246ec0ba41ff93a2059c43c8326835f0d341a7820d02960c020bfc60107fa0d44356857d047206c4197828b06a20d341a787a10eea5c1c076817f04e24c64180417f819609ec17f817f035e081c1108ef11e363c747868f05087a07ec56941af8e42537c0ec816d28e20cc40b281af074a0e6455c416595ae059456641afaa2a03f459b80b9062a06bc0ff4221844214ac25c8eea844312e479442079d9e3b1c2958ed0834b06ac08d868b0e161a0c34a8213040e0a2c0d285530b521ab42be85ea840f1a2c34181ab0426046ca3796eb05060f1c19485750f2225d41af86ac83571cb445c85730f81069614583ab046e1ab42ba87c123ee1e5c3c8834f2a990676341868b0236291caa2872d06a2088208dc11b003d065e3a1935682371bf408d4163832e2e9208dc7010e0616a42f587f10fc650f49c38d6b23ee1cb408d834f069a058c145833d0132552c3d093490a8a0c04aa841638b5247dc1b6834d069e4e1c08d872d1ad61c0438196010bd617342d987f10fc650f4814812726f21b84076828b067a1e843aa9551034a04440a582c529be2aec0239205033a20d4410893902c61f544cc41a58dc20c047d082c502b2537c07a816310422aec0cec92f2352011c95a87d50ef9065e5bd8b93173202bc5c04181857606020c8cc1317d2307c0ca8c1c830341148168427206d046e39b896882032aec3348b2514be0dcc5a18aff24ce24148d48ae910fa272c1428ad2815711a405540cd8e6e4e1a064c40124e60ffa054cb23166e2cfc4df8b10812746dc320860f0a1a11ac200405d8ac607d496940238f4e0eca00fc0930046060400f805d04f20a440548313050a095a054c023003e01740548225052209e41c98373077e21f413f892f019102a613c829104fe147c1428d0304ae1d54189807905d1017602e8279003e008c25782610152089413f828504fa040412b40c9a84e09f2054d56b004501760c08022803f0974011801f19ae147cab5827d052203943d3818104f2017413080798672548a00fc023044a02a40c082790732007c140825700f203b4096832f0192260c166875528ee08ba064c25d04ae0e641308315017206740cb826d04ee5b7c3db822f20ea2644801407986f627d413080b904d9007e11280230152060413c82910732097400f81a50626095c064893701d9007e1128023030209e4072829107321ea412e837d019a015450e863f003e0904a8c401f86fa) (ReplayFast.packedGroup 6 0x2ae42e58b410b66006459f807f001602fcaea882f106223c43fc82b0817f01fc00c8b3f003e179c2e480ed09e213742e58b410f52173455c85b30afa044408c8b23065e02fc4178831106e471c47887f91a025654671828f0a6a2cd407a80b50eaa05648fd81c30f4102fe00f85cd1572172407681191646002c2f3859d09ba172c5a087a90b66540c4c984ab0ade20ac13f95e50f8602fc588400b80fe006459f801f0bce172407684f10b3a13742e58b410f52173455c85b312da0a240b48117022a0464430856f164620bc415832f2a065654af2910701a203ec005407f803e172407684f100322cfc1c085e70b3a13742e68ab90b962d041d287a90b6608940d495d52dca20bc41b8501238e46bc6808ce30f7a01fc59a41a98d26006400f85e70b9203b42e58b410b9a2ae408c852d164644141978afd2b461e843b981970b12028a0b4c01f08d22cd400c85e7166e172407685cb1682173455c85b30512044408c8b23065e0a3c8a78169060e1d54a158769220a06a4051847f15f90a3e1d284b5096614cc1b1428989ba0e94aea8539208620c43aa814d0ff21e8429b869302010a1e00f85c901da1b842e58b410b9a2ae44de8b230af62cf432982890eaa441457e86f1083a0a1c146c15313dd0a2600f85c901da1b842e58b410b9a2ae44de8b230032194c59f828d15fa0a24882428d8de21bd420e861d13390a2600f85cd1572172407685b30afa16943708afd132603544178833106e471c3fd8289259e2cd2144c4690c1a14bc2624287a67e27b4333860e84db09b4480918c8507057c0ae873484fb0114064427992964e8213bc57312b2506410f427595a2286456f426f84de09d489b81f322e509d610081ef228109be8ad912b0342454a040c5a50101024e2e48093286909b6295852920b509ae210867684cf108413a426588420faa130c42107d10976210826e84af10842084249884219fa031c43f00c5090e2208062848310f403140838106018a11fc4c900c508de21d8062846710e4031422f888a018a112c55700c5088621a8062841710cc03142078862018a102c42f00c5080e2168062840310ac03141ff8852018a0fbc42700c507ce212806283df108c03141df8892018a0edc44700c50646221806282ff06440bf405d8ca201720eac367047d00962c58024828f16b40a341cb86aa0aba0e1c6370531070634f801e831f168c0c741bd8b4620120d8c1eb059106be0eb862683574dd4b6d812c834b18dc40040938b4a17244f284e52dd219b428c9213001a024a07cc1bd158d01ee07c85cf00f617ac381862e80f703e431785cf0eda15cc4ac854900f64d7c349898c834310dc03140f98c0a03e20cfc4c30ad612fa0ced2df09ca08ca0c9d1f703861f020c8c2c1209614cc8c24181a2d2456c81f854f0a5a03b20bfd03b22b214b48b1416d87ca54cc250854d08d60da20b4c67100fa090a0b2c4e5265616320b1c7271589051e399930a825b064c2338062824f11f4a9b411b800a48ac9f3848b246904062048062817f162419280472a4602fc23f4015802a03b207ec69729f5039624a831a81bf1194162806281bb0ae478184791e0d03660b68062819f172427287a51ab617ba03fc0b512d501ce36b84d52dd9018e039807f00c6099203fc185040501ce5a58073040601fc0c1810080e701cc5a740cd8d2a0ad205bcd4f068a092203fc073169e29741014073816e2ba41cc80732a9e56c2039c07f0eaa01cc05b83990f52080c5748abb0b86097c57f85a3143a00c444b91a9125e03b459295032baa1f4c2e480cf096e044437091d310ea4834b05407380e62d3205bc20303062aec00e827f15fd01fe0c1820280e700645a54063830a2cca029c3fd080602dc69540478ae65be2016c5c914dd00663da804701ca16a40168053067a0064341879525964e1c3e2870507ae05a42f5401980a60cf419d8063005a1ed402380e5030650f4814815702a6032c00c8523041601cc03f819f02da4834066816501b203f4a8a40d9828e2d4459b8ad701be2bb2066c0cd01b23c4421f8e4081b30a542248e38819b38fc7928f0f0ec6068203fc7b5008e039401680630032082c03987e30236148ca1e80cb00a6054ca6f8f2b04ea232447b807f1db63b8476e86250c9619da03fcf3104ea232447b82951e2a36ac3848f1280331ed402380e500c650f40658053029a054c19e833b005a060c81480ed00322c94a6f807f00e6058c08c8ee91dca3b9c0048ed480ff011c3da80e5005a01fa00cc7b5008e03942d480530676018c0668157005a006403fc07f0e12580200cc5a90f5a01cc0c9816d0bce105c3058609003103361a994ff23ed01ce1fe96750199018e01687b5008e0394b6f84d5024e34aa029c0530d061a2c3da804701ca16a408d870b0bd615f4383938723ee1cb41a8894680a71ed402380e5030a00b42d48183287a40a408d9603258e1e8c3d0873700c6135406583fd030204b40888145268a052c0b694df02fe03b43b381330d8208e48fb80dd00a60db40d8820503fe07ac0398821157603644cc417f8a461d840a19483034904b63da804701ca1e843d18737030200b4b01806309aa0ff42f3943d01961d549638185030640a40c880ed28561d8409687090f6a03942d4943d23ee0db40ce8331035605fc19981af03b2)) (q (ReplayFast.packedGroup 6 0x64a091c167026a17240ab83210a96160c2a787830ef65bf413b898102460c5c8fb8193069e0d3432083012ba247ba091c167026a055c19096fd05ea50f406580f50245059e09a85c902ae0c842a585870b0a160c2a7877b2dfa09dc2f581511302193415d874d0526538426a838901964684091c26d1e6103ee1c580b4819b0c8c0a888f305a20d3495783ec8047008c0b48b348047033458a80fb02322af4011837316ae048c593952b23721c840668b1500460ce40dd80b106262b52091cb5700460dcc08c8abd072e03340be8b148047033458a8119157a007c5ad8023075e07045ac8a5d037e2c02011cb5b00462c9a066c0cd16b200645ab40cd96ae046455e801f019a2d6c1d28169166a476cb118b511a8605cc07687550ebe2c9c19781bb0f420c5434a8ad4819b046455e801f0cd201ec59380ed1212048a011c169166a0dcc08c801f14ba2c0455e83a116ae01ec07689090b822c5405f8023019a2b52011c119157a007c52e8b01074205a416b80228247061459a41198306007a07ad43d0032468206ac0d515f502ae0558a5d068d02d62d486b081570ca419285cb09aa0b0426380ab0dc21f743eb894b069a0d641c8802302e250f407a811913262cfc4178833106e171406a84690b420e048e387fb0c1a059c09184bd09b602d40768407136e48ac2a5814b0e16036208cc0f5064a172c05586e10fae252c3ee834d09aa0ca41c8802302e250f43aa816b023203e4597837310b20a1456e411981ea0c942e580ab0dc21f5c4a587dd09aa0ca41c880230582131c08c926710661fec09180ed00f62cb208cc375064a172c3eb894b0fba0d3426a83290722008c0b887550232035442c828515b5046616084c700f6046407641238b82035423482c481eb0c942e580ab0dc21f5c4a587dd069a135419483590722008c0b8943d02d60b0457e8b0b0b42171423487a70586048c43c80f5016a26dc915819f105e218426d8b0900f64cfc07684dd1605067e0b5819e858720848d4819f86665a0a0b8c329064a1354263819f02e2535c57085a108d25a8416188271616229c2d49428833f264c97d87c282e30b0426385c501aa11a4933890510661fec25e810101da01ec57941198232040406a817080471d5459a8b01064e2c9c933837310b246a456a887d050a2bac4f483bb162a008c07dcb59021a2d5a055c16b064a038426a82c1033e19a4934899f01da02ac19380fa8157131c0558b08833f131c160832509aa067c0b5832d0b8a11a4198833380f62c22198c0ed2d060404514432d864a131c16084d50156067e580832724ce20cc3fd819f020203b403d8b5686530614192432781aa2c02192c169269505c62348170860b16fc1cc91a328a10c0e0809158857b0af483d42ffa43e09aa157c5a726b507fe0ff82af0416018c89741ff9d62450c0ff915e8303196c0c042ed85da44c4745820b22490bb6176806303fe453a176ce9503e63a82175d31128550ba6400851305c717fc16680172425056e2ff869102b50b76389846485b74a2401542d98b924cc4504821e85a70b4c89e81df22890b4e121806323050ae611b822f2279049e15c812701b90b3630083f908e10b2e16585730b4a0a8c0c342cba49a0b26164914322ee08dc75842c9859244e41178e92859306840318ea885472734151402f8ae604d42b8801f0a9a1dd42d383230b4a0bd42a586b702ea17a4164812d0c9a04d41918293241a0fb446b834d043600ba164c01f026a09da162c10109790b0e2d08928851f0a3c161820b0442461a161ce9f22ca077c8af42c189ae007a074c48901d10aee286966c826304c41a5852d0a5240da15ac2b5057614b42998f6c8577337c79f42b59ee23e042958f4485633c641038f22855f3a4c0f98e9e854b3ae41208e9285371e4c19f429985320a6c7bb82011edd0a6e0c882071ed50a667ba8f6d04063df2148c2911eca3db40fb8f7c85230a447b182411edd0a460f982071ecd0a3e7588eb9040e3a7a144c1332df90a1e7668ed104823b4a136c26d1e1e07dc78d426d840e090478641039096232a02cc0e700b2040a126c81f04cd08962e49234835b011c10f41a98c9e065e133938b04ad060630382e711cd05ee3e7817b21fa14cc88a417b8a560b0a0bbc26d030105a60c2801e822f1e84243819700c2103a08acb5b15ee2c344f18b7882232d5c57986b916e903ee0808f7281ef4cc400d40bf823254044e5407fa5461fb2005cb3d003e173455c85c901da002c59b807f02322c8c329832f017e13540e296ed0d460a1c38683f90d0603dc12685532a4102fe00c8b3f003e173455c80bf016a032c6718821235209fc4c940bf803e2cd4234807f00322cfc2d185cb16821ea42e480ed0b6602fc671882110ea149c79540bf966a006459f85a3003e173455c85c901da01fc08c8b23065e002c59b85710af602f457380bf29560a9436281cc817f007c0058b370b962d042e68ab9017e03ec12d86ed01aa03847c485e7050d03ee0d68ae6817f2b9c00f8b3508d2172407685cb1682173455c847d02ee06b203fc019167e01fc58883810b46007c0058b370b9a2ae42e58b41074a172407685b30af625b4aea96e5105e03d48e391af13da338c39080b50f7a1abc3518b350f8605ec0d6407f801633f459b400b803e172407684dd0b9a) (q (ReplayFast.packedGroup 6 0x33a10dc1f703e6461a0e3d12f2286081c8a341b7850a032c8d0828101c2058c143419598ee31e44d08c2e8277026413681c1029604ea0afc1f322a104f60ee820704824492099d1eb04cd039609e80e52b8e05340d640e5827a0b0c017826d060203940e08047035a15d42a4814d0c9a1c6c4c3898481cb0c0409e80e5058609b4099815f0cc21934134869b029a086c168415f84da0652099c301276209b4342826903ae05340a5813308c2057c0cac0470a91057e13685410c9a0b449f780a1247104f60a281ac81cb04d40d640b7811e0a140db40a1837e057c8e7405784da5064408402f80ae05a4357826d060203940a58707038209f401681ad0b1e19b4017807b01420a743d18721004602dc1c087bd125624b43fe87ff1cf61f0c0e381d8816f2cfc5978af5032a02dc585831305022b72017c0e5029600b46528151027a09d4180805704f60b4458e80e502a2329402b8301027a09d40a5802d04f60b443838523129200bc6fe90ac84f718ec8fe427589ca0c9a09fc163052104f6072826d008a18f407bc2750381039638380df01ee039402b826d05860704023827d06624fbc0ac8135027a023e0478226827b0b64097ce6315b503de072805704da09f416181c12cea0cc4349812f05f10396383812c815304d43bd802c80af1c1c0ab814d066e0ccc136812d01be18f420a81d700ae04fc18d92ab01c9015e0ab814d066e0ccc096863d03ae037c1a0830102a604640b4826d01520cd4191933101ee534c36f8d6d29fe015c35286a705760a94b3984052ca209ec14540f784da12241c484eb01ee0a5c2a6960d054a0a82054c157066e0d040a6833302a60c340b482f106560a14096863d01be0c0413694d300ae04f4152833f0fba0e44054433f8602534c3c3802c8153008c5798d4f01510bc60ab814d066e0ccc096863d03ae0d04180816904da0cfc0fc848904260e3c35394ff05e200b21a0c157029a0cdc199811902d209b41978339067a0a74016946700f602d219bc1570e0e0b0c096826d04fa59d207bc26d2cf902d618687550f2a02d407b80de86671794ae54331809e48ba119c26d0a1907760ee9131224e080c89d41dd83ba453c0fb916c83bb07bc1199158803f077400f40cf819e007a07ac0f5003d0abe157801e85b30b6400f432da70e007a194d6fd003d06b60d6801e80e701cc00f407f80fe007a144c289003d087e10f801e8103020400f4327a67e007a112c225003d024e049801e814b029400f4325a3f6007a190d2d1003d0c7e4f6801e862f257400f4047808e007a029c053003d0326064801e86031f8c00f42f78682007a016c02d003d05ce0b9801e85eb0c7c00f42cd933e007a165c7ed003d036e06d801e80ef01dc00f42c794ba007a162ca5f003d0b0e3d2801e857b271400f4105820a007a15bc7f1003d0a96b74801e85475bb400f4293adf6007a13ecd2b003d09dea1e801e84eb4a8c00f426d8b92007a121c5a5003d08762e5801e842b173400f420f89aa007a0ffc4d1003d07062f5801e837f169c00f41bb803e169438a41938ea6007a0c1c10122b905c62ff84028283487cab64139803e34ac26a814080d701ac94b40d988c60362075c5c306ea0efca3c88e523ce18fc35e887d0eba1d643af86e30c5221d429d84f701d503ee43287d90259033e276821e819b2bcc6c08022809b2ee45f291db17bd010602682ce805f43dc88d9113052a3f2a012c2bd043a083a00bc0cd09ca005c1518170802f00bc0128981026a2794b7e833712821e0c90680cf24260d8400b80fb0916010411240fb92825ba419b85c9008203ea066c0250272260409a801f0b92060c0ab80cd02a20c842a787831a5609f40dd8949231e45ac0f9914c830704d40df818303820a3c0ff830f2d25060e0df8183005e00944c0813506460cac10a8243033e0a3c95b849103264d7c909801b270e59443c1835723a6058c7c5424388a2153c0ff863707cd085617b9542838348342909212837f00bc0128135037e054cb1e870b033e0a3c95b920d11ad06fe0178025130204d415b815906561c2c0068193033d06ee1eb9386833f067c0dd91430486461a0ddc1df00c6451a0cfc2a51d61064e95b84912d264e1c147920d00360d5c8c78ec303be4662017c13502d2007c2e487a5005a06b42f587832832169c017921305960034b1e80c90259061e117820103423a220c2c501243505f687f81c321d505c60b4818682d7048cb5d4167959a476c56b412384fe058a07dc7e708020b3428940b584ea2aba012c01f130204d42e48123004a16943d292df286a1dec3c1920d2426005c00680cf02b2042c1ea80b50e9618041b080412622135423840cf89ca172409a92df0b4a0c8c2828153019e0202012c123130204d4012832306564faca4a92cb01f6153c30780d881f71d342d4949527d6172490680fb0a9a24c4275874f23ed03ee90980170b521eb42e4821506a6059c9884025824617244c0813502b24e2407d80d9025a48342f483070f06484c00b963d058e563c1ad835d262200948fe860102cf34ac23840fb82ce03ec38281ac81f748344208663060e58f43bd80fb0c99059e2e48167241a2104183963d23f219320b3c6350a9e152c3bd864d0ae6064a091c5c9130204d413b85eb02ae0c842a796fd0ef6059c09186330e0a) (ReplayFast.packedGroup 6 0xb443d18bb8800b000c0a584070652070c32e80690372015c0a88523000a0b7c0198257002e4f9c01d94ed000e07b484e403b8d422b3a019c2df0372226c44f92bd109604849a980e70d4100160ab91168007052c0ab80030066001482882df222d0016002800321bd00ce002800321be000c0a59051031a00f4019800302a2015c0ab81190a46019404b80171fea039c01d8121103a212438591cb014e034455b40a79ebe158c7be409780ca063401e80330006052c0ab81510a46114c22e80cf0e6a027401d8fc31fba3fbc32e825725d2158a01dc03b0fc902561188845039d00f60a5803d014e01ae017870c807b00bc00280330006052c0ab8151023205a41368301012e01ec13e81c10aea163c05387a32a1e1c8401e809500d603e43be9691034d025601780032c32025204bc097060200bc001815104ea052c0b481ad054601c49af96190e6a08ec07993b10329029e20d81ac812f00bc0028033000605440ab811904da1c040e085752a1e00f40b1806b801e1fac13f80c4807b3d6c7af8f371eea3dfc7be803b08f219440fa88d4800b3e840a580570eae005c0358455102a052c02b8757002e01ac229802d02a2052c02b875701e6005c39a806b08a600bc11c867108aa09d40ab877b042600f43d6800503961d34323403d8296015c3ab877b05f601ac29e801708a600bc0a880f30e6a53e41d586710506000c13680a126d600f405680958476008a035c14b00ae1d5c0a880f3002e1cd4141854f043e55c433782fd05f61dec2c1858504e200f202ec0e700874b6412b403d8fd6095406581ff06360c8201bc26d038100ce0019142800f07d4a76400380ae052c0ab81510232148c04a8003002e4cc400380331f7a4074857803705ce506487c403780ca46b4838818b01ce01c404d803f1e0600a498d8819103a08c4424809f1eba560c9fe825b007a43d2019c007012a01c402b8003013600fc0148017266246b40a8814b0232148c019803720c24014777818d00ca039c16f8121103220741188849013e3d2cac193fd04b6422401ec657039d00de0b481510296015c13a8003002e02548d69331000e00cc01e80370a022b6c0fd81ed2182431c3319328807b09d48d69331006601ec01e81fb03da106c860403d80e2026c014803d2662432201ec2a7177e2ecc5dd9405178e13ec0869691178900ce7c98fa51f6207b427a40078006054412080331ff6000c04a815100ae005c003803304ea055c0b484ff006e50643d0403798a22f7c1898c3c8067106c04a4007812a106c0a881570a4604f2001c09500e2015c0a5815702a2148c22a809708a600bc001800702763f047e384790066031411e8fc50c4a11e41288fa31aee00f4447889511fa1fd498e81a31f9249647d740338d32008a003c003012a114c017845502ae04640038f5d00d61a640938022800f000c0ab809508aa43c4229802f21e618840a88fbd0296407407380570a46017c133824d11920b5c47b933104d619448574003812a114c0178283012e115402b814b02a204642918003006e001c81780e70066430416f8065049900ce29181510296025422a8453005e000c01b811900ae025c1418007205e039c038804305ae4dac7b3805f0499001e20980710a46099c46188c1102648948d9881724ee001c843903101ce158c861804304120b5c8a4931b0556140400080fe800f188429182671186489493b88c911ee230440b8453049209ac0fa85f90c9601748309013218a039ca878f5900be0474068800700663bdc12880c480bb01c4291804305ae0174a749259206501769b58fa11ed100de7ea8f931fae188402e82671f62232447b826b0c963e847ec4003812a114c0178283012e1154209807102a2015c0a581190a4604ec099862504ce230c46491f511ee36740af81b50006099405382ef213608247da40038a46099c46488f71b3a230c47d8001000600dc0db8f971f6a093416b8042836f189423c826b0bea192c35d823d018a3b8492c8ed8818b031406580ad064106d62918267118647d43128fe91f763eb47ce91d70086082476f82d71ffa01ac27e8f3904ca017c001824c82bf07ec12441338a46052c02b8455012e114c017813b02a23f9c7fb847902be3eac0998d7682bf0544291814b00ae115404b8453005e04ec7f38ff7036a3fe423c8f9b050601c4321815e836b04cc4dd415f9fee18ac2098523123a3ee416f806504ce230c46091f5102e4c04130413b89fe0a5401d825d118647d440982650c3e18c4315905302be429204ac09502760b0422f415fa6760a7c0da413da23a3f3414a90fa8277052c04a821f0ae609b422e81c0812b052c10f857304da025438581c0825704ac0c8813c825704ac10081a1225104ae0af9132812b071c10d824122c900260e3821b1fc64594004915e80af029404c8091012a052c0ab8151019204ec0db82690f461e843b88057004e04ac23787090e0608e2095c7a12832006404e87a304ea07ac29182170c86083409540578296015a095c1c703ee07cc12090ff20763f7c866908f01ce019409541f783ee44448258fef22b253b486d41f783ee457a134c695036f04ec04c8017012202540a5826d036e1a3c34387050dfe484c0678269004e08e412941b782a2026404a80c9023206da0cacc3b032a312a02bc4ed00ae)))) (q (q (ReplayFast.packedGroup 6 0x3490982110bfe0ff428682f6811b38546e4863701dd00ae0108e911d6618dc331802b152a1002015c1bf0c6e32b471496db108209b40068403044a122c0e040219c5219cc0158e91195a3ab40c88ea500423aec9c48e51014e06fc2458067241a466c73e808d0a4609b408d858d045a14fc50b8e5c814f19044d48401001e00344d282110465008675681911d4a32b471480212336150c033809d8cda50ac04b9213001a0322033c1bf09160baa010cead03223a9465686731c521c3c01081bf0916483473e808d0a4609b408d858d045a14fc0338e5c811b03b4a06852d1cb9008665686731c5248ac73689f109e2483411680211ca226941368096805700ac046409785d21f9a015c1db03be19cc8b7802b124a1d4449290dd281a50ac4d28085209a466c2498f7f0c0e0b6c793402b83be076c8b78e051c5209b408d909f03fa00ac12184e50b1a122c171875a805727c490690dd024a3c9c13685231c0a38a40df848b0b1a4c4429f919b209a0b9c303884710924af440394b900563fc47bf804f02e20b52046c67305a501c60388e9d040e3ada038c20b03be458a036c191045e3ada02ec05d1e4101a603491771d6208148af406980d208bc105915680d33a7c1008ea880cf1c3c0c0406180024dd202ecf1b04063c9202bc23f0045010e09581dc807b1c1c151403b837e12742be81c0807309f434a80730afa544c192402585da061c17680251d1a07bc74b40158cc21c2c023819301da005401c917502624554105814b1d4d00e600a86610e16011c0c980ed03060054330870b008e064c07686870d061c1c0d08201045e44b474e8d651406052c13e9533056a04640919512802b19843858047032603b432f83170d06199400a80390a52455c1178e9e802b055c0a58307002900e68af91770a660814828814b1d6100961768205046e449a003d0e11f0a098c8c94005875616f41f6810e8007084c20e80c2800305440a58057000600cc194854f043e033c2c2858709d600140038001004a116439a802f007600f484690cb011a3f743ab957105fa00e416b94eb046a22c49a8915a807b015c001814b00660ca40128459019e1cd4017803b0002001c002821f09d6161c2c281c30a9e055c0a88523007a1d5cab882fd05ae53ac11a935105a2010c7d381852129010e0218fdf22c20a9c0304043917e07ec0218fe0807b43347d9906324ee489c133403b9ada4fbc06082ae804b000400380050006052c02b80330652070c0228151002e4f9c8db875720c6433c80a90cb219a3ecc0fd82588003001c00280030296015c0198329038601140ab81510a460004012803b27ce46dc168803d040e419c87182a70a022c5a01ed0db20ca0a9c0fd8acc8077052c0018057006600f2012cfb71f1e3ee403381a9040d0006003814b00ae000c019821f09d6161c2c2854f0652070c067804502ae054429189af00de1d5cab882fd0136009c16b94eb046a02749a882d1004a01743278267118249ec12b800100ce01a445f900d0c4600ea034cf8d11623e7a02ec52300ba3fe47d5806585522c7202ec05d2016019c038405d854e017482b80618a0230c2012c02520963fbc84e805d80ce039c0304025804a3ea47f981fb00870aa45dc40258c9e0094804904f007222c2012c06700b9001e00280030296015c01983290386055c0a88523000e009485a8fc3204243f4888875701ce019c32782d7008500960a58057000600cc06780070e6a0274002821f0b0e0ca40e1854f07ba055c0a88523004a05f485b8fc5204626bc3ab80e700ce41dc16b8061a636062c01c87e0804b052c02b80030066033c0038735000a087c27585870b0a153c194815702a200948588fbf135e1d5cab882fd20e653ac11a935105a2440428082ad186100960a58057000600cc0038459005e033c39a8005043e161c2c185730a9e0ca40ab81510a46193c012875705ae019403086c90c3e01a488690251f9636540338c6080d3193c0d4806700763e42032c66f04da0fc40d78fa104710096291901100ce06a2003c0050006052c02b80330652070c0ab80170eae42d48588207216d00160a58057000600cc19481c302ae0014003802500ca081c88e4065800e0014291865d00d2065a012c0070cba01a40028523032e001c00280030296015c0198329038601140ab8151002e081c9f391b705a200947cd900b20ae0a9c0f68842804b0b440dc82df09ea07b401286551f55001e00280030296015c0198329038601140ab8151000e019400b93e7236e0b4403680971fbe423c8b081ed04b1025e16f81f5159d01b67ca903b200e40fc0fa89da80cb001c00280030296015c0198329038605442918459005e019481d903d0ca207d4310814104cd019619481c30a46019416f806d1fbe01c6073824c80db158c0818266800f00140a58057000600cc194804507ba055c0a88fbf203e05f4003803d88b206b201dc50105fe0972003d3e7236e41cc88081f104b1001602b80030066052c0ab8151000a001c87e4033808a01c4227809a800f01141368523000e026c0368071038646dc81c8fdd22b24b248ad4007889e023481c81611fb90016001804500ae052c0ab81510a46101c034865d0652070c0029021209607d4003845904ae00bc44e904d11ee1884ab64007880e0ca49f391b7145a) (ReplayFast.packedGroup 6 0x249420c8417281a00342ff81590806042c28781bb057e2b6a010c007002a000407680df02961c4200ac015260d003e0b181b2800f000407681ab008600940a581510262198434d863500b6571c28e894904dd00160108005001e0464ade8299007e001c0b5809b02320a6414081628043003c01f80212d2600f4007803f018e4d0a010c00f004235940a88047064d00860108499007900860028007001e088c00a93070545005e0428074801f00140344007800a003c00380692a2600ac00b400f818e003c041803f0136005e34a8042801f009402580de800f0014039802b00d1001600089f7000200140638418800b1b5c00093792db61c32000c26d04fa001400b8021006e001c08c82c3001e2b1406591a10e0602ac000804d0091001e91581d3249a26a41ff83fd2cea001c00685ff065a04441e982851292079c030400f84860b0c2728037000a48ac010801704da0754007831f05ee05142ff854b25be0554909809d018e0d4c4db400f84da139412181d5058648ac9c486410102238400789b706a60d5451d80a702ca0acc049404d806e00149c484e50042005c1368051009a05540a681ca80a31394002803727120204006800f04da4b7c9b9814d0422072c673850c809300dc002938909ca008400b826d029e0124026937319ce029a026d3890102003c121960d0c1219b433084710a1a3354667820719b1012601b802103360bcc40d4001800205a42728037000a48ac010801704da0c7c17b81a5028a054c30185ff0a964b7c0478787058e0a2a010c005002e01ec05280190092090c08c88ff09ca0004028802104ea145c11580d90212483402681bb050a526a026c08f0099014600c80a504da1a2c0ce86cb05ed008600280a500920144915826d0042484c3b8898d25bd0146272800d01020a3420040218092000408c8019014a01ec002801706520414144814d0042079c026ce63155e2b7c0b98adc80930294002803703a649341478005014a27c401bc005006e00040cf404196c62b7405c8b1e806f1c2c0028001059100be4508b2315a20c4458840218d2a1e8420f80d92456089c14081e8800b008403d8169167a008403d800502322b14163830d07861ddc43e402182d20b0400282c3061a04641808021065e0c8c4dc89c3158a0e944a4802da3ce2dd2010c005029a000408c82c102d20084052869308ce0cf401693ef0169008600282c1060205a4186811900422b12002c26d04fa0012010cb3d01a62cb44cb8b6116ea2ddc0bc859b06ea171c32c80eb096e268a002c0050d261a5c56d82c1000a1a5c346802f02d2008401b8575058e1c04145924904a5008616080050d2e00040268461082a00840718041009209fc0d840498582001434b8001009a118420a802101c6010408c8169076e1a5c342868d058200dc2ba85790e020a2c074816f2bf2092c12793ac80430b040b480050d2e1a14346802f006e02a42ba80030e020082020c2c1000201342308415000a1a4c16186970d0a1a3408c8301005e09b4007965100920b3c020831d020e1d3402881f9006e15d400181e502de0d5c7c590ad20ba3ccc8bf8ec3229a017c04540518d261a5c16080e302de2b6a024c2c100020134230841502d200143498697005e04d40718adb00a201240b740518046126c093404d800a1a3416081690d260b0c34b8001089a10149f780e5001a0c3c09a80e3060205bc56b8acf15a22b744d08acc800b0004160826d01be04b40028159026a14fc2a3806b009a01440478a091cc61e8456d406b8582037c29f812d060209b4320864507ea568c168808f12922824030c85d15b5013613682c101ed00161608001025a01340238004809b029464895a2800b0004160812d009e051406f84152b960c04017826d058600140df83f103ae02840138a0502ba125c0b680b701f6038c731804c800b0514136854d00020b0409682c3009e572c202860100c249a4002806b04e61be2035c2c100d50016934802f000a27ca030c001058204b416193ef01be157c04782c703c204ba015c169008a055c01581c3236e1e8a015c15702a2020c03080a504fa15f4023804507f233f418f872f011a549c4328149012a1e8434180bb005502560ab8151008e0c7c397872104fa33f427880a501da08542d98019037e0b2c3aa87910532002c04a877d04fe10743d5870d0d5e07140698b790b461ef4495892d0ffa1ffcaca83bb054e063c5ca4095803251dc07c827f0f560c12046c0a501da09f410a8019037e0b2c34a82810f4203843aa829901f21df4a3b800a810b139c38b831e810701140e9907d08021cf40ab87a280cf062473340639c9a393c1038e4a80b705d43194007800e3af48b3820b231100ae380869500060086074828a800f001c75e80632311001e04b8021011a00ac90680ad018243840c6805b00ce07ac041822d109e4f9c1e48a072e320a947fb8f2d082e50340429379285619248298f85000e466c17380e7013e0252033d20d21c206fc7149183045e45e424580672336030ca0680ed0a5a414a061c65b1c52148c136858d0a7e414c1738607108e4af446794b90eca3fdc9c49194818302b404b8021011a38a4b6d8841001a5a4c112848b058502b604b820f015a00aa04bc021011a38a404b914a815b0ae489a4097934a09b404b80c9001e)) (q (ReplayFast.packedGroup 6 0x3e006800902d2003c08c8ac5074a2cf45b0957f23b62cb458e81d12c562c22007c00500121a5c1608099025a0fbc011800d0012354c1428af2801b0024001800d16f204641428ac705022bd412f8b0a801b001400486970582026409680070006087416280db27de2dd419e8035011d0026001800502d2003c59f8add06e6046456385c1072e00245bc821d058e036c58580bf00822cbc0cc8b748013003c0018119158e00140b48b3f15ba002401182c116ea1a4c023800d048633e458f80af062a091457a8b2f065e1e8413f8755220a2c2a006c003001e2d8c26e800500022dd434987a902322b1c2e0800900460b049199211001a2cba007c01515b6003c1ba80110012008c00980151466471c06687a70732091c043827f1611005600780110012008c2cf800514aa1a4c1ba82c10f721eec39086af2b461c3418686e1151d004e00780110b7e0024011859f02322abc5628015156a004c18a8abf00aa255c1c2824308ee035a008c0110232003c0048023000a005c9088019166219e45bb832f2b461c8413f8af703b259ea00cc5c12522484400c82c70db50066163803501a9005e08c8001000a0b045648aaf043a0b1c06d8ab3157e0e5405c8ac5156a1a4c17a807927e9004608c800f06ea46a443e801115922abc1638ab3158a272c01a8ab6802300141608047001e0dd441791a910fa0024011801700222d9412181bc8023087416380db002200d45b040178b8220dc26e860c80232b5c58189cb1651003e0048023000a05a4005800f1682046406d8ab9166e170426e89b315720b1c4c9400f800a05a4005800105822cf4349811901b60044006c32f022e568a004c169001a003c004800502320b1400b8ac90b460e5c5bb83392cbe568a00bc00f001204642d18017002a2b1200bc00f0012168c00a801d161200c413f8af2802b001419c81c92b45003e0048005058a000c0b48b79167e0dcc5ba869306721e843aa83048013001408c82c500060004160816900120fbc0078ac716f22cfc56e8b1f062a09145ba8b2f0d26056c0e6860926ad003e0028137001305a4004800d801609f2004c005058a000c00082c100121a4c05181572a96119c9a488650036059c56e400992922b6c7a389b9073200b2001c001000a0b040b4801904ee007c08c800b00060af43698a470d7e5aec3f79495240e001c56d8ac516c2265458e4007800a0b0407e4003800a05a4160801f0016006413b8af3056e000401180cb000e159c05e80091abe000c007800d05ba0a0418688a91a9d003e04c800d963a02bc56d4003800a008c13b80cb000e00645798169058202f400486970d0a0fd400f857d0516000c3088707152d000e1eb80028013159c00282c1008e0adc0ba816900020a4c1938147045605440a29493025a118434486970be601f41eb8307005e0372003c00502d20b0400f800b0b660adc011801901ea2ddc5b088790f52185a002c0070e160012003c001000a083c0039375134a067a003c00101da0a3c003800d051e00240008005041e011491584010c820dac0a5815102ae26ac0bb82d100ca05ea006c119001a002416380e1027d0036002821d051e00241078001008a10043818279062d00260008009001a1e84a15828e801b00240cf832f067a0ce419d800900020014076820f245626940078799001a10042ff811f02320b1c05581e302020054557400d8f3248ac19e8339001a013c97f8101002a008400b81df22b642347ee90cb0c4602245d640179cce018c00b8e9a80433f7c8479161002f0ab4566401585ca019a007c9a524560a6c9c4864111c2100408c80292ca2050c15a817f1356003c110820708ad003e0c5817f001e3a5c7ee8f1b207207f402c400f80e2077c2968e548013055c002820f0f460024022943a801300049ba800782a20022002c001000a001c0158157001e010c18487a0801f0014003802b00024df401c814b01da015c38840078002001cb6d8068800f001408c8019000205a407680df025a249420c942b059a4de44d2940d001a1e643d0870d04fa1b5ca248741025229dc186833d0f56002c06983bb10fa24bc1858e6905c208bc03681910a5a396a002c001000a001c0ab814d001e2494b6d812d0832105c9bc89a5001a1c3415e86d72892005403b88d329621c9200ac6e71ad9003e003815700d1001e0038015001e00044928419082e5b6c9ba940d001a17fc142822702b2100c0858d5e801f0004076800f002e037c0a5817f0262080c0c8915e802f005400780df008a005c162800106d6100c003800f01be086400b8015000e003c06f8091000a0b140008789022603c42468045004e0464010810b063202cc14080e08043005c00780df000a0b1400082bd06ca011c0a8831e802f008400382852341003e00a8007000203b400286370e0e0a040298119048603840e0821d2a66069402b8017001d008600380050042088c02e82b10402064478e40218042009478c820b1c79009611782011c7500867908f1b040a38fa00ac007000206ac02182230049001e0038005002a00ec02b40158042001c0008033002a2b6c022809b00de03b401b83030402459201bc2030322432c0fa90fc802b008400a40338042005406f402180022494984803315b6398c9f38865021650340ac4007800e008498480330002) (q (ReplayFast.packedGroup 2 0x2cf46a38b08801f000c004800b000a2dda003c0030012002c00282c516ed00160028697058202640968007000202c419e81190f424b1c142840f0502003c09c96bb240d003e3208c91022a056401a814300fd002e006800500121a5c0b4800f067a1e841428755050251dc57e800b15ce09f411489e70045) (ReplayFast.packedGroup 0 0xc00080ec800705a40018009001a002c00280070046003c163828515e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34056 : (runProg 6 (evenMask 217) (s34056,get4 s34056 0) p34056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h60 h64 h72 h76 h80 h88 h103 h108 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z7307,(R u1 Z3 1)⟩,⟨(R Z1010 u24 24),Z4375,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1761,Z5466,Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R Z6630 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,Z3616,Z7522,Z141⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4667,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1946,Z5954,Z1946,Z1946⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6817 u64 64) u128 128),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z488 76),Z3823,Z7702,(R u76 Z488 76)⟩,⟨Z1407,(R (R Z4817 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2152,(R Z6142 u108 108),Z2152,Z2152⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6969,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4015 u8 8) u72 72),(R (R Z7817 u64 64) u128 128),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5212,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2321 109),Z6410,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,(R Z7156 u108 108),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z7346 u108 108),(R u65 Z29 65)⟩,⟨(R u88 Z1033 88),(R Z4458 u60 60),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨(R u49 Z2523 49),Z6668,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,(R Z7550 u108 108),(R u1 Z200 1)⟩,⟨Z1309,(R Z4722 u60 60),Z1309,Z1309⟩,⟨Z1974,Z5998,Z1974,Z1974⟩,⟨(R u49 Z2694 49),(R Z6856 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3873,(R (R Z7729 u64 64) u128 128),(R Z536 u12 12)⟩,⟨Z1441,(R (R Z4837 u8 8) u72 72),Z1441,Z1441⟩,⟨(R Z2188 u108 108),Z6196,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R Z7009 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z905,(R (R Z4043 u8 8) u72 72),Z905,Z905⟩,⟨(R u29 Z1567 29),Z5266,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6498,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7202,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R (R Z7369 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1105,Z4531,Z1105,Z1105⟩,⟨Z1834,Z5708,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6725,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3725,Z7591,Z283⟩,⟨Z1348,(R (R Z4778 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u39 Z2001 39),Z6034,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2762 120),(R (R Z6880 u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z557,Z3931,(R Z7751 u108 108),Z557⟩,⟨(R u29 Z1468 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z6244,Z2231,Z2231⟩,⟨Z2988,(R Z7061 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z944,Z4215,Z944,Z944⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5357,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R Z6542 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3205 u128 128),Z7240,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,Z7491,(R u1 Z100 1)⟩,⟨Z1164,(R Z4578 u60 60),Z1164,Z1164⟩,⟨(R Z1866 u108 108),Z5755,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2603 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3763,Z7618,(R (R Z350 u72 72) u103 103)⟩,⟨Z1369,(R (R Z4799 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u45 Z2096 45),Z6092,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2787,Z6913,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z3998 u8 8) u72 72),Z7784,(R u14 Z689 14)⟩,⟨(R u93 Z1494 93),(R (R (R Z4886 u8 8) u60 60) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6288,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3021 u60 60),(R (R Z7127 u64 64) u128 128),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z983,Z4280,Z983,Z983⟩,⟨Z1729,(R Z5405 u60 60),Z1729,Z1729⟩,⟨(R (R Z2459 u16 16) u64 64),Z6584,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R Z7313 u108 108),(R u1 Z14 1)⟩,⟨Z1018,(R Z4410 u60 60),Z1018,Z1018⟩,⟨(R u39 Z1770 39),Z5493,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2511 113),(R Z6642 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3620,Z7527,(R Z164 u8 8)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4676,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1950,Z5962,Z1950,Z1950⟩,⟨Z2662,Z6839,Z2662,Z2662⟩⟩,⟨⟨(R u76 Z500 76),Z3843,Z7706,(R u76 Z500 76)⟩,⟨Z1411,(R (R (R Z4823 u8 8) u60 60) u72 72),Z1411,Z1411⟩,⟨Z2159,Z6158,Z2159,Z2159⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6987,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z830,(R (R Z4024 u8 8) u72 72),(R (R (R Z7826 u64 64) u108 108) u128 128),Z830⟩,⟨(R u93 Z1531 93),Z5225,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R Z6422 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3048,Z7163,Z3048,Z3048⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R Z7352 u64 64) u128 128),Z35⟩,⟨(R u29 Z1044 29),Z4470,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z5614 u60 60),Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z7555,(R u65 Z221 65)⟩,⟨Z1322,(R Z4728 u60 60),Z1322,Z1322⟩,⟨(R u39 Z1980 39),Z6006,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u113 Z2719 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z542 76),Z3877,Z7735,(R u76 Z542 76)⟩,⟨Z1446,(R (R Z4842 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2197,(R Z6208 u108 108),Z2197,Z2197⟩,⟨Z2965,(R Z7018 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z923,(R (R Z4048 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1583 93),(R Z5282 u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),(R Z6508 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7208 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R (R Z7376 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1119 u24 24),Z4550,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1838,(R Z5714 u60 60),Z1838,Z1838⟩,⟨Z2575,Z6754,Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),Z3730,(R (R Z7596 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1353,(R (R Z4783 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u39 Z2031 39),Z6060,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2769,Z6887,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z3983 u8 8) u72 72),Z7760,(R u76 Z594 76)⟩,⟨(R u29 Z1477 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2236 u108 108),Z6256,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2993,Z7084,Z2993,Z2993⟩⟩,⟨⟨Z958,Z4229,Z958,Z958⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5363,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2409 109),Z6552,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,Z7244,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z7496,(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),Z4596,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5772,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2613 113),(R Z6799 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3769,Z7628,(R u1 Z414 1)⟩,⟨Z1381,(R (R Z4803 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u109 Z2116 109),(R (R Z6099 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2804 39),Z6926,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4003 u8 8) u72 72),Z7794,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1498 93),(R (R (R Z4891 u8 8) u60 60) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6359,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3029,Z7133,Z3029,Z3029⟩⟩,⟨⟨Z988,Z4308,Z988,Z988⟩,⟨Z1735,Z5431,Z1735,Z1735⟩,⟨(R u80 Z2476 80),Z6596,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3321,Z7267,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7321,(R u65 Z21 65)⟩,⟨Z1023,Z4422,Z1023,Z1023⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R (R (R Z6651 u64 64) u108 108) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3637,Z7534,(R u76 Z175 76)⟩,⟨Z1278,Z4687,Z1278,Z1278⟩,⟨Z1962,Z5974,Z1962,Z1962⟩,⟨Z2668,Z6843,Z2668,Z2668⟩⟩,⟨⟨Z512,Z3850,(R Z7712 u108 108),Z512⟩,⟨Z1415,(R (R Z4827 u8 8) u72 72),Z1415,Z1415⟩,⟨Z2179,Z6170,Z2179,Z2179⟩,⟨(R u49 Z2902 49),Z6995,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4030 u8 8) u72 72),(R (R (R Z7832 u64 64) u108 108) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5234,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6432,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,Z7177,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7357,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4491,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,(R Z5635 u60 60),Z1826,Z1826⟩,⟨(R u49 Z2532 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,Z7579,(R u65 Z233 65)⟩,⟨Z1329,(R (R Z4769 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u39 Z1987 39),Z6016,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2742,(R (R (R Z6868 u64 64) u108 108) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z546 76),Z3881,(R Z7741 u108 108),(R u76 Z546 76)⟩,⟨(R u76 Z1451 76),(R (R Z4848 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2205,Z6220,Z2205,Z2205⟩,⟨Z2976,(R (R Z7026 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z931,Z4198,Z931,Z931⟩,⟨(R u93 Z1593 93),Z5330,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2381 u78 78),Z6518,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7217,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,(R (R (R Z7382 u64 64) u108 108) u128 128),(R u65 Z71 65)⟩,⟨(R u88 Z1133 88),Z4555,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1850,(R Z5735 u60 60),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6759,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3737,(R (R Z7604 u64 64) u128 128),(R u39 Z315 39)⟩,⟨Z1357,(R (R Z4788 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2067,Z6068,Z2067,Z2067⟩,⟨(R u120 Z2773 120),(R Z6894 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z3989 u8 8) u72 72),Z7770,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1486 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2240 u108 108),(R Z6268 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2997,Z7089,Z2997,Z2997⟩⟩,⟨⟨Z967,(R Z4243 u60 60),Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5379 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z6562,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),Z7249,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7512,(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),Z4615,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1920 u103 103),Z5778,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,Z7691,(R u65 Z447 65)⟩,⟨Z1390,(R (R Z4808 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,⟨(R u120 Z2817 120),Z6950,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4007 u8 8) u72 72),(R Z7799 u108 108),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),(R Z6374 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3033,Z7143,Z3033,Z3033⟩⟩,⟨⟨Z993,Z4332,Z993,Z993⟩,⟨Z1750,Z5441,Z1750,Z1750⟩,⟨(R u49 Z2492 49),Z6606,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,(R Z7273 u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z7326,(R u65 Z25 65)⟩,⟨(R u88 Z1027 88),Z4442,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1813 u103 103),Z5532,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2519 113),Z6660,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3644,(R (R Z7538 u64 64) u128 128),(R u76 Z187 76)⟩,⟨(R u93 Z1292 93),Z4692,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨Z2674,Z6850,Z2674,Z2674⟩⟩,⟨⟨Z531,Z3857,Z7718,Z531⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4832 u8 8) u72 72),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2184 u108 108),Z6184,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2927 113),Z7001,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4038 u8 8) u60 60) u72 72),(R (R Z7841 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6444,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7181 u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z7363 u108 108),(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),Z4511,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1830,(R Z5669 u60 60),Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6721,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3715,Z7583,(R u14 Z256 14)⟩,⟨Z1342,(R (R Z4773 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u39 Z1996 39),Z6024,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2754,(R (R Z6873 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z551,Z3885,(R (R Z7747 u64 64) u128 128),Z551⟩,⟨(R u76 Z1455 76),(R (R Z4853 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2212,Z6228,Z2212,Z2212⟩,⟨Z2984,Z7048,Z2984,Z2984⟩⟩,⟨⟨Z936,Z4207,Z936,Z936⟩,⟨Z1606,(R Z5349 u60 60),Z1606,Z1606⟩,⟨(R u45 Z2385 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3181 u64 64),Z7221,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,Z7386,(R u1 Z90 1)⟩,⟨Z1146,Z4564,Z1146,Z1146⟩,⟨Z1857,(R Z5750 u60 60),Z1857,Z1857⟩,⟨(R u49 Z2589 49),(R Z6772 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3758,(R (R Z7611 u64 64) u128 128),Z343⟩,⟨Z1362,(R (R Z4794 u8 8) u72 72),Z1362,Z1362⟩,⟨(R (R Z2078 u72 72) u103 103),Z6078,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2777,Z6904,Z2777,Z2777⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z3994 u8 8) u72 72),(R Z7776 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2247,Z6280,Z2247,Z2247⟩,⟨Z3012,Z7097,Z3012,Z3012⟩⟩,⟨⟨Z979,Z4251,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5387 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2446,Z6572,Z2446,Z2446⟩,⟨(R Z3259 u128 128),Z7253,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7517,(R u65 Z128 65)⟩,⟨Z1193,Z4651,Z1193,Z1193⟩,⟨Z1936,(R Z5814 u60 60),Z1936,Z1936⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6811 u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u14 Z476 14),Z3800,Z7695,(R u14 Z476 14)⟩,⟨Z1396,(R (R Z4813 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2147,Z6126,Z2147,Z2147⟩,⟨(R Z2839 u103 103),Z6962,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4011 u8 8) u72 72),Z7803,(R u80 Z755 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4903 u8 8) u72 72),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2317 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z7150,Z3038,Z3038⟩⟩,⟨⟨Z1003,Z4362,Z1003,Z1003⟩,⟨Z1755,(R Z5461 u60 60),Z1755,Z1755⟩,⟨(R u49 Z2498 49),Z6620,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3333,Z7280,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,Z7309,(R u1 Z5 1)⟩,⟨(R Z1011 u24 24),Z4378,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1762,Z5471,Z1762,Z1762⟩,⟨(R u113 Z2508 113),(R Z6632 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z157,Z3617,(R Z7524 u108 108),Z157⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4668,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1947,Z5956,Z1947,Z1947⟩,⟨(R u120 Z2659 120),Z6833,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u76 Z489 76),Z3830,Z7703,(R u76 Z489 76)⟩,⟨Z1408,(R (R Z4819 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6982,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4016 u8 8) u72 72),(R Z7818 u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5219 u60 60),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6412,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,(R (R (R Z7157 u64 64) u108 108) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,Z7347,(R u65 Z30 65)⟩,⟨(R u88 Z1034 88),Z4463,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1819,Z5598,Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3672,(R (R (R Z7551 u64 64) u108 108) u128 128),(R u1 Z201 1)⟩,⟨Z1310,(R Z4723 u60 60),Z1310,Z1310⟩,⟨Z1975,Z6000,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6857,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3874,(R (R Z7731 u64 64) u128 128),(R Z537 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z4838 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨Z2952,Z7010,Z2952,Z2952⟩⟩,⟨⟨Z906,(R (R Z4044 u8 8) u72 72),Z906,Z906⟩,⟨(R u29 Z1568 29),Z5267,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6500,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7204,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R Z7370 u108 108),(R u65 Z64 65)⟩,⟨Z1114,(R Z4542 u60 60),Z1114,Z1114⟩,⟨Z1835,Z5710,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6729,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3726,Z7592,Z292⟩,⟨Z1350,(R (R Z4779 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u39 Z2002 39),Z6036,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2763 120),(R (R Z6882 u64 64) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z564,Z3951,(R (R (R Z7753 u64 64) u108 108) u128 128),Z564⟩,⟨(R u29 Z1472 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,Z6250,Z2232,Z2232⟩,⟨Z2989,Z7062,Z2989,Z2989⟩⟩,⟨⟨Z946,Z4219,Z946,Z946⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5360 u60 60),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6544 u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3206 u128 128),(R Z7241 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,Z7492,(R u1 Z101 1)⟩,⟨Z1167,Z4583,Z1167,Z1167⟩,⟨(R Z1868 u108 108),(R Z5758 u60 60),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2604 113),Z6793,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3764,Z7620,(R (R Z351 u72 72) u103 103)⟩,⟨Z1370,(R (R Z4800 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2107,Z6094,Z2107,Z2107⟩,⟨(R u39 Z2801 39),Z6919,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z3999 u8 8) u72 72),Z7785,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z6292 u64 64) u128 128),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3023 u60 60),Z7128,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z984,Z4287,Z984,Z984⟩,⟨Z1730,(R Z5409 u60 60),Z1730,Z1730⟩,⟨(R (R Z2460 u16 16) u64 64),Z6588,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,(R (R Z7264 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z7314,(R u1 Z18 1)⟩,⟨(R u88 Z1020 88),Z4415,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u39 Z1782 39),Z5498,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2512 113),(R Z6644 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3632,(R (R Z7530 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4682 u60 60),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1951,Z5964,Z1951,Z1951⟩,⟨(R u120 Z2665 120),Z6840,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u76 Z501 76),Z3845,Z7707,(R u76 Z501 76)⟩,⟨Z1412,(R (R Z4824 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2161,Z6160,Z2161,Z2161⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z6991 u64 64) u128 128),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4025 u8 8) u72 72),(R (R (R Z7829 u64 64) u108 108) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5226,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z6424 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3049,(R (R Z7171 u64 64) u128 128),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,Z7353,(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),Z4474,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1823,Z5616,Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R (R Z7556 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1323,Z4731,Z1323,Z1323⟩,⟨(R u39 Z1981 39),Z6008,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2720 113),(R Z6863 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z543 76),Z3878,Z7738,(R u76 Z543 76)⟩,⟨(R u76 Z1447 76),(R (R Z4844 u8 8) u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨(R Z2970 u60 60),(R (R (R Z7021 u64 64) u108 108) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z926,Z4190,Z926,Z926⟩,⟨(R u93 Z1590 93),Z5283,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),Z6510,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7209,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R Z7377 u108 108),(R u65 Z68 65)⟩,⟨(R u88 Z1122 88),Z4551,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1845,(R Z5722 u60 60),Z1845,Z1845⟩,⟨(R u49 Z2576 49),Z6755,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3732,(R Z7598 u108 108),(R (R Z297 u72 72) u78 78)⟩,⟨Z1354,(R (R Z4785 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u39 Z2032 39),Z6062,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2770,Z6888,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z3984 u8 8) u72 72),(R (R Z7762 u64 64) u128 128),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z4865 u8 8) u60 60) u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2237 u108 108),Z6260,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2994,Z7085,Z2994,Z2994⟩⟩,⟨⟨Z959,Z4230,Z959,Z959⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5373,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2411 109),Z6556,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3229,Z7245,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,Z7498,(R u65 Z115 65)⟩,⟨(R u88 Z1175 88),Z4599,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),Z5773,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6800,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3771,Z7688,(R u1 Z415 1)⟩,⟨Z1382,(R (R Z4804 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,Z6928,Z2805,Z2805⟩⟩,⟨⟨Z724,(R (R Z4004 u8 8) u72 72),(R (R Z7795 u64 64) u128 128),Z724⟩,⟨(R u93 Z1499 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),Z6362,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3030,Z7137,Z3030,Z3030⟩⟩,⟨⟨Z989,Z4314,Z989,Z989⟩,⟨Z1736,Z5432,Z1736,Z1736⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6598 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3323,Z7269,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7322,(R u65 Z22 65)⟩,⟨Z1024,Z4426,Z1024,Z1024⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨(R u113 Z2516 113),(R (R (R Z6652 u64 64) u108 108) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3639,Z7535,(R u76 Z176 76)⟩,⟨(R u93 Z1281 93),Z4688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5978,Z1963,Z1963⟩,⟨(R u120 Z2671 120),(R (R Z6847 u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z524,Z3854,(R Z7715 u108 108),Z524⟩,⟨Z1418,(R (R Z4828 u8 8) u72 72),Z1418,Z1418⟩,⟨Z2180,Z6172,Z2180,Z2180⟩,⟨(R u49 Z2908 49),Z6996,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4031 u8 8) u72 72),Z7833,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5237,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6436,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3082,Z7178,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7358,(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4502 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,Z5656,Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3706,Z7580,Z244⟩,⟨Z1330,(R (R Z4770 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u39 Z1989 39),Z6018,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2743,Z6869,Z2743,Z2743⟩⟩,⟨⟨(R u76 Z547 76),Z3882,Z7742,(R u76 Z547 76)⟩,⟨Z1452,(R (R Z4849 u8 8) u72 72),Z1452,Z1452⟩,⟨Z2209,Z6222,Z2209,Z2209⟩,⟨Z2978,(R (R Z7035 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z932,Z4199,Z932,Z932⟩,⟨(R u93 Z1594 93),Z5340,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7218,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3525,Z7383,Z87⟩,⟨(R u88 Z1134 88),Z4556,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1851,Z5736,Z1851,Z1851⟩,⟨(R u49 Z2586 49),Z6766,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3739,(R Z7605 u108 108),(R u39 Z318 39)⟩,⟨Z1358,(R (R Z4789 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u120 Z2068 120),Z6072,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2774 120),Z6895,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z3990 u8 8) u72 72),Z7773,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1487 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨Z2998,Z7091,Z2998,Z2998⟩⟩,⟨⟨Z970,Z4247,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5380,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2424 109),Z6564,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3235 u64 64),(R Z7250 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,Z7513,(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),Z4619,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1924,(R Z5786 u60 60),Z1924,Z1924⟩,⟨Z2628,Z6807,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3794,Z7692,Z455⟩,⟨Z1393,(R (R (R Z4810 u8 8) u60 60) u72 72),Z1393,Z1393⟩,⟨Z2140,Z6114,Z2140,Z2140⟩,⟨(R u120 Z2818 120),Z6955,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4008 u8 8) u72 72),(R Z7800 u108 108),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z4897 u8 8) u72 72),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2314 109),Z6378,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,(R (R Z7144 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z997,Z4345,Z997,Z997⟩,⟨Z1751,(R Z5451 u60 60),Z1751,Z1751⟩,⟨(R u49 Z2493 49),Z6608,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3327,(R Z7275 u108 108),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z7328,(R u65 Z26 65)⟩,⟨(R u88 Z1028 88),Z4443,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1814 u103 103),Z5541,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2520 113),Z6662,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3647,(R (R Z7545 u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u93 Z1293 93),(R Z4700 u60 60),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z5990,Z1971,Z1971⟩,⟨Z2678,Z6853,Z2678,Z2678⟩⟩,⟨⟨(R Z533 u12 12),Z3861,Z7720,(R Z533 u12 12)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z4833 u8 8) u72 72),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R Z2185 u108 108),Z6190,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),(R Z7002 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z883,(R (R (R Z4039 u8 8) u60 60) u72 72),(R (R Z7848 u64 64) u128 128),Z883⟩,⟨(R u29 Z1564 29),Z5259,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u128 128),Z7182,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7364,(R u1 Z44 1)⟩,⟨Z1091,Z4526,Z1091,Z1091⟩,⟨Z1831,(R Z5677 u60 60),Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6722,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3716,Z7585,(R u14 Z265 14)⟩,⟨Z1343,(R (R Z4774 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u39 Z1998 39),(R (R Z6026 u64 64) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2757 u56 56),Z6875,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z554,Z3886,(R Z7748 u108 108),Z554⟩,⟨(R u76 Z1458 76),(R (R Z4854 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2215,(R (R Z6232 u64 64) u128 128),Z2215,Z2215⟩,⟨Z2985,Z7054,Z2985,Z2985⟩⟩,⟨⟨Z941,Z4210,Z941,Z941⟩,⟨(R (R Z1627 u16 16) u24 24),Z5352,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2386 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3182 u64 64),Z7222,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z7395,(R u1 Z91 1)⟩,⟨Z1148,Z4565,Z1148,Z1148⟩,⟨Z1860,(R Z5751 u60 60),Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6773,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3759,(R Z7612 u108 108),(R Z347 u72 72)⟩,⟨Z1364,(R (R (R Z4796 u8 8) u60 60) u72 72),Z1364,Z1364⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨Z2778,Z6907,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3995 u8 8) u72 72),(R Z7779 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2253,Z6282,Z2253,Z2253⟩,⟨Z3016,(R Z7100 u108 108),Z3016,Z3016⟩⟩,⟨⟨Z980,Z4267,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5388,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6576 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3260 u128 128),(R (R Z7256 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7519,(R u65 Z129 65)⟩,⟨Z1200,Z4652,Z1200,Z1200⟩,⟨Z1937,(R Z5840 u60 60),Z1937,Z1937⟩,⟨(R Z2651 u56 56),Z6812,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z477 14),Z3811,(R (R Z7696 u64 64) u128 128),(R u14 Z477 14)⟩,⟨Z1401,(R (R Z4814 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2149,Z6128,Z2149,Z2149⟩,⟨(R u120 Z2867 120),Z6963,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4012 u8 8) u72 72),(R (R Z7807 u64 64) u128 128),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),Z5198,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,(R (R Z7151 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z1004,Z4366,Z1004,Z1004⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u49 Z2502 49),Z6624,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3335,(R (R Z7282 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z7310,(R u1 Z9 1)⟩,⟨(R u88 Z1016 88),Z4395,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1763,(R Z5491 u60 60),Z1763,Z1763⟩,⟨(R u113 Z2509 113),(R Z6636 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3618,Z7525,(R (R Z162 u8 8) u12 12)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4671,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨(R u120 Z2660 120),Z6834,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z495,Z3837,(R (R Z7704 u64 64) u128 128),Z495⟩,⟨Z1409,(R (R Z4820 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2157,Z6148,Z2157,Z2157⟩,⟨(R u120 Z2878 120),Z6983,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4022 u8 8) u72 72),(R Z7821 u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1528 93),Z5220,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,Z7158,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z7350,(R u65 Z31 65)⟩,⟨Z1035,Z4464,Z1035,Z1035⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6676,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3674,Z7552,(R u1 Z206 1)⟩,⟨Z1317,(R Z4724 u60 60),Z1317,Z1317⟩,⟨Z1976,(R Z6002 u108 108),Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z6858,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z539 76),Z3875,Z7733,(R u76 Z539 76)⟩,⟨Z1443,(R (R Z4839 u8 8) u72 72),Z1443,Z1443⟩,⟨Z2192,Z6204,Z2192,Z2192⟩,⟨Z2953,(R Z7016 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z907,(R (R Z4046 u8 8) u72 72),Z907,Z907⟩,⟨(R u29 Z1569 29),Z5268,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6502,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3105,Z7205,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7371,(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),Z4547,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1836,Z5711,Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6732,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3727,Z7593,(R (R Z294 u72 72) u78 78)⟩,⟨Z1351,(R (R (R Z4781 u8 8) u60 60) u72 72),Z1351,Z1351⟩,⟨(R u39 Z2003 39),Z6052,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2764 120),Z6884,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z3963 u60 60),Z7754,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1474 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,Z6252,Z2233,Z2233⟩,⟨Z2990,Z7066,Z2990,Z2990⟩⟩,⟨⟨Z953,Z4226,Z953,Z953⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5361,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6546,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R Z3207 u128 128),Z7242,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R Z7494 u108 108),(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),Z4584,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u108 108),Z5768,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2605 113),Z6795,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3765,Z7621,(R Z352 u103 103)⟩,⟨Z1376,(R (R Z4801 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u109 Z2110 109),Z6096,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,Z6922,Z2802,Z2802⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4000 u8 8) u72 72),(R (R Z7786 u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z4888 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3026,(R Z7130 u108 108),Z3026,Z3026⟩⟩,⟨⟨Z985,Z4288,Z985,Z985⟩,⟨Z1733,(R Z5415 u60 60),Z1733,Z1733⟩,⟨(R (R Z2461 u16 16) u64 64),Z6592,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3319,(R Z7265 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7317,(R u65 Z19 65)⟩,⟨(R u88 Z1021 88),Z4418,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u39 Z1783 39),(R Z5506 u60 60),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2513 113),(R Z6648 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3633,(R Z7532 u108 108),(R (R Z166 u8 8) u12 12)⟩,⟨Z1254,(R Z4683 u60 60),Z1254,Z1254⟩,⟨Z1956,Z5966,Z1956,Z1956⟩,⟨(R u120 Z2666 120),(R Z6841 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z505,Z3847,Z7709,Z505⟩,⟨Z1413,(R (R Z4825 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2170,(R (R Z6166 u64 64) u128 128),Z2170,Z2170⟩,⟨(R (R u120 Z2887 120) u128 128),Z6992,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4026 u8 8) u72 72),(R Z7830 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5228,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z6426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3050,Z7174,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,Z7354,(R u1 Z37 1)⟩,⟨Z1065,Z4486,Z1065,Z1065⟩,⟨Z1824,Z5618,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6692,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R (R Z7565 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1327,Z4732,Z1327,Z1327⟩,⟨(R u39 Z1983 39),Z6012,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2731,(R Z6864 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z544 76),Z3879,Z7739,(R u76 Z544 76)⟩,⟨Z1448,(R (R (R Z4846 u8 8) u60 60) u72 72),Z1448,Z1448⟩,⟨Z2199,Z6212,Z2199,Z2199⟩,⟨Z2973,Z7022,Z2973,Z2973⟩⟩,⟨⟨Z927,Z4191,Z927,Z927⟩,⟨(R u93 Z1591 93),Z5292,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),Z6512,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7210,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R Z7378 u108 108),(R u65 Z69 65)⟩,⟨(R u88 Z1124 88),Z4552,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1847,Z5723,Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R Z6757 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3733,Z7599,(R (R Z299 u72 72) u78 78)⟩,⟨Z1355,(R (R Z4786 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u39 Z2035 39),Z6064,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2771 120),Z6891,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z3986 u8 8) u72 72),(R (R Z7767 u64 64) u128 128),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1484 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2238 u108 108),Z6264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2995,Z7086,Z2995,Z2995⟩⟩,⟨⟨Z960,Z4231,Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5375,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z6558,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3232 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3582,Z7499,(R u65 Z116 65)⟩,⟨(R u88 Z1177 88),Z4600,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1906 109),(R Z5776 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6801,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3773,Z7689,(R u1 Z420 1)⟩,⟨Z1383,(R (R Z4806 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z6102,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2807 39),Z6948,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z741,(R (R Z4005 u8 8) u72 72),(R Z7797 u108 108),Z741⟩,⟨Z1500,(R (R Z4893 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z6366,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3031,(R Z7138 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z991,Z4322,Z991,Z991⟩,⟨Z1737,Z5434,Z1737,Z1737⟩,⟨(R u49 Z2490 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,(R (R Z7271 u64 64) u128 128),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7323,(R u65 Z23 65)⟩,⟨Z1025,Z4430,Z1025,Z1025⟩,⟨Z1800,Z5511,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6656,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3641,Z7536,(R u76 Z181 76)⟩,⟨(R u93 Z1286 93),Z4689,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5980,Z1967,Z1967⟩,⟨(R u120 Z2672 120),Z6848,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z525,Z3855,(R Z7716 u108 108),Z525⟩,⟨Z1424,(R (R Z4829 u8 8) u72 72),Z1424,Z1424⟩,⟨Z2182,Z6178,Z2182,Z2182⟩,⟨Z2916,Z6997,Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4032 u8 8) u72 72),Z7834,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5246,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6438,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3087,Z7179,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R (R Z7361 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4507,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,(R Z5660 u60 60),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3708,(R Z7581 u108 108),Z247⟩,⟨Z1337,(R (R Z4771 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u39 Z1990 39),Z6020,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2751,Z6871,Z2751,Z2751⟩⟩,⟨⟨(R u76 Z548 76),Z3883,Z7743,(R u76 Z548 76)⟩,⟨(R u76 Z1453 76),(R (R Z4850 u8 8) u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2210,Z6224,Z2210,Z2210⟩,⟨Z2979,Z7039,Z2979,Z2979⟩⟩,⟨⟨Z933,Z4203,Z933,Z933⟩,⟨(R u93 Z1595 93),Z5342,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,Z7219,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z7384,Z88⟩,⟨(R u88 Z1135 88),Z4561,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1854,Z5737,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z6770,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3741,Z7606,(R u39 Z320 39)⟩,⟨Z1359,(R (R Z4790 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u120 Z2070 120),(R Z6074 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2775 120),Z6901,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z3991 u8 8) u72 72),Z7774,(R u76 Z605 76)⟩,⟨(R u93 Z1488 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2243,Z6272,Z2243,Z2243⟩,⟨Z2999,Z7093,Z2999,Z2999⟩⟩,⟨⟨Z971,Z4248,Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5381,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,(R (R Z6566 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3237,Z7251,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R Z7515 u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1184 88),Z4620,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1931,(R Z5787 u60 60),Z1931,Z1931⟩,⟨Z2644,Z6809,Z2644,Z2644⟩⟩,⟨⟨Z459,Z3797,Z7693,Z459⟩,⟨Z1394,(R (R Z4811 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2145,Z6115,Z2145,Z2145⟩,⟨(R u120 Z2820 120),(R (R Z6958 u64 64) u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4009 u8 8) u72 72),(R Z7801 u108 108),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z4901 u8 8) u60 60) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,(R Z7145 u108 108),Z3035,Z3035⟩⟩,⟨⟨Z998,Z4347,Z998,Z998⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨(R u49 Z2495 49),Z6612,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,(R (R (R Z7277 u64 64) u108 108) u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3428,Z7343,(R u65 Z27 65)⟩,⟨Z1029,Z4444,Z1029,Z1029⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨(R u113 Z2521 113),Z6664,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3649,(R Z7546 u108 108),Z194⟩,⟨Z1304,Z4703,Z1304,Z1304⟩,⟨Z1972,Z5992,Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z6854,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z534 u12 12),Z3866,(R (R Z7722 u64 64) u128 128),(R Z534 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R (R Z4835 u8 8) u60 60) u72 72),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R Z2186 u108 108),Z6192,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),Z7003,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z894,(R (R (R Z4040 u8 8) u60 60) u72 72),Z894,Z894⟩,⟨(R u29 Z1565 29),Z5261,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6494,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7183,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,Z7365,(R u1 Z45 1)⟩,⟨Z1095,Z4527,Z1095,Z1095⟩,⟨Z1832,(R Z5690 u60 60),Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6723,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3718,(R (R Z7587 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1346,(R (R Z4775 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u39 Z1999 39),(R (R Z6028 u64 64) u128 128),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2758 u56 56),(R (R Z6877 u64 64) u128 128),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z555,Z3915,(R Z7749 u108 108),Z555⟩,⟨(R u76 Z1459 76),(R (R (R Z4856 u8 8) u60 60) u72 72),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨Z2229,Z6238,Z2229,Z2229⟩,⟨Z2986,Z7055,Z2986,Z2986⟩⟩,⟨⟨Z942,Z4211,Z942,Z942⟩,⟨(R (R Z1628 u24 24) u64 64),Z5353,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6536,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3183,Z7238,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R (R Z7396 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1160,Z4566,Z1160,Z1160⟩,⟨Z1863,Z5752,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z6774,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3761,(R Z7613 u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1366,(R (R Z4797 u8 8) u72 72),Z1366,Z1366⟩,⟨(R u45 Z2084 45),Z6084,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,Z6911,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3996 u8 8) u72 72),(R Z7780 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4883 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2263 u60 60),Z6284,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3017,Z7118,Z3017,Z3017⟩⟩,⟨⟨Z981,Z4274,Z981,Z981⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨(R Z2457 u16 16),Z6578,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),(R Z7258 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7520,(R u65 Z130 65)⟩,⟨(R u88 Z1229 88),Z4656,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,Z5841,Z1940,Z1940⟩,⟨(R Z2652 u60 60),Z6813,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u14 Z478 14),Z3813,(R Z7698 u108 108),(R u14 Z478 14)⟩,⟨Z1404,(R (R Z4815 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6964 u108 108),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4013 u8 8) u72 72),(R (R Z7814 u64 64) u128 128),(R u80 Z758 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5205 u60 60),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2319 109),Z6406,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,(R Z7152 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z1005,Z4367,Z1005,Z1005⟩,⟨Z1759,Z5463,Z1759,Z1759⟩,⟨(R u49 Z2505 49),(R (R Z6626 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,Z7284,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3357,Z7311,(R u1 Z11 1)⟩,⟨Z1017,Z4398,Z1017,Z1017⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R Z6640 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3619,Z7526,(R (R Z163 u8 8) u12 12)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4672,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1949,Z5960,Z1949,Z1949⟩,⟨(R u120 Z2661 120),(R (R Z6838 u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z499 76),Z3842,(R Z7705 u108 108),(R u76 Z499 76)⟩,⟨Z1410,(R (R Z4821 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2158,Z6152,Z2158,Z2158⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6984,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4023 u8 8) u72 72),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1530 93),Z5222,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z6420,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3047,Z7161,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z7351,(R u65 Z34 65)⟩,⟨Z1039,Z4467,Z1039,Z1039⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3675,Z7554,(R u1 Z207 1)⟩,⟨Z1321,(R Z4726 u60 60),Z1321,Z1321⟩,⟨(R u39 Z1978 39),(R Z6004 u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2714 113),Z6861,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z541 76),Z3876,(R Z7734 u108 108),(R u76 Z541 76)⟩,⟨(R u76 Z1445 76),(R (R Z4840 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2193,(R Z6206 u108 108),Z2193,Z2193⟩,⟨Z2964,(R Z7017 u108 108),Z2964,Z2964⟩⟩,⟨⟨Z920,(R (R Z4047 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1580 93),(R Z5274 u60 60),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),(R Z6506 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7206,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,Z7375,(R u65 Z66 65)⟩,⟨(R Z1117 u24 24),Z4548,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨Z2574,Z6746,Z2574,Z2574⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3729,Z7594,(R (R Z295 u72 72) u78 78)⟩,⟨Z1352,(R (R Z4782 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2030,Z6059,Z2030,Z2030⟩,⟨Z2768,Z6885,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z3982 u8 8) u72 72),(R (R Z7758 u64 64) u128 128),(R u76 Z593 76)⟩,⟨(R u29 Z1476 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2235,Z6254,Z2235,Z2235⟩,⟨Z2991,Z7082,Z2991,Z2991⟩⟩,⟨⟨Z954,Z4227,Z954,Z954⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5362,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2398 45),Z6548,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3208 u128 128),Z7243,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,Z7495,(R u1 Z103 1)⟩,⟨(R Z1170 u24 24),Z4595,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u108 108),(R Z5771 u60 60),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2612 113),Z6797,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R (R Z7622 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z4802 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u109 Z2115 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2803 39),(R Z6925 u108 108),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4002 u8 8) u72 72),(R (R Z7790 u64 64) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),Z6358,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3028,Z7131,Z3028,Z3028⟩⟩,⟨⟨Z986,Z4292,Z986,Z986⟩,⟨Z1734,(R Z5416 u60 60),Z1734,Z1734⟩,⟨(R u80 Z2470 80),Z6595,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3320,Z7266,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3410,Z7318,(R u65 Z20 65)⟩,⟨(R u88 Z1022 88),Z4419,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u39 Z1784 39),(R Z5507 u60 60),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2514 113),(R (R (R Z6650 u64 64) u108 108) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3635,Z7533,(R (R Z167 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R Z4684 u60 60),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z5968,Z1957,Z1957⟩,⟨(R u120 Z2667 120),Z6842,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3848,(R (R Z7711 u64 64) u128 128),(R Z510 u78 78)⟩,⟨Z1414,(R (R Z4826 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2171,(R (R Z6168 u64 64) u128 128),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R Z6994 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4027 u8 8) u72 72),(R (R (R Z7831 u64 64) u108 108) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1552 u78 78),Z5233,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,⟨Z3051,Z7175,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7356,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4487,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R Z5622 u60 60),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6696,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,Z7578,(R u65 Z232 65)⟩,⟨Z1328,(R (R Z4768 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u39 Z1984 39),Z6014,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2734,(R Z6867 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z545 76),Z3880,(R (R Z7740 u64 64) u128 128),(R u76 Z545 76)⟩,⟨(R u76 Z1449 76),(R (R Z4847 u8 8) u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2203,Z6216,Z2203,Z2203⟩,⟨Z2975,Z7025,Z2975,Z2975⟩⟩,⟨⟨Z930,Z4194,Z930,Z930⟩,⟨(R u93 Z1592 93),(R Z5311 u60 60),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z6516,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7216,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7380 u108 108),(R u65 Z70 65)⟩,⟨(R u88 Z1132 88),Z4553,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,Z5724,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6758,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3735,Z7602,Z300⟩,⟨Z1356,(R (R Z4787 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2041,Z6066,Z2041,Z2041⟩,⟨(R u120 Z2772 120),Z6892,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z3988 u8 8) u72 72),(R Z7769 u108 108),(R u76 Z599 76)⟩,⟨(R u93 Z1485 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2239 u108 108),(R Z6266 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2996,(R Z7088 u108 108),Z2996,Z2996⟩⟩,⟨⟨Z962,(R Z4242 u60 60),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5376,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),Z6560,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3233 u64 64),Z7248,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,(R (R Z7500 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u88 Z1179 88),(R Z4612 u60 60),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1917 109),Z5777,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z6803,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3774,(R Z7690 u108 108),(R Z429 u13 13)⟩,⟨Z1386,(R (R Z4807 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2133,Z6104,Z2133,Z2133⟩,⟨(R u120 Z2815 120),Z6949,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4006 u8 8) u72 72),(R Z7798 u108 108),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z4895 u8 8) u60 60) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6368,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3032,Z7139,Z3032,Z3032⟩⟩,⟨⟨Z992,Z4326,Z992,Z992⟩,⟨Z1749,Z5436,Z1749,Z1749⟩,⟨(R u49 Z2491 49),(R Z6604 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,(R Z7272 u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7324,(R u65 Z24 65)⟩,⟨(R u88 Z1026 88),Z4432,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1812 u103 103),Z5531,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3642,Z7537,(R u76 Z182 76)⟩,⟨(R u93 Z1287 93),Z4691,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z5986,Z1968,Z1968⟩,⟨(R u120 Z2673 120),(R Z6849 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z530,Z3856,(R (R (R Z7717 u64 64) u108 108) u128 128),Z530⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z4831 u8 8) u72 72),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R Z2183 u108 108),Z6182,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4037 u8 8) u60 60) u72 72),Z7838,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5257,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6440,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3093,Z7180,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7362,(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z4508,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,Z5666,Z1829,Z1829⟩,⟨(R u113 Z2551 113),Z6715,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3710,Z7582,(R u14 Z255 14)⟩,⟨Z1341,(R (R Z4772 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u39 Z1993 39),Z6022,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2752,Z6872,Z2752,Z2752⟩⟩,⟨⟨Z550,Z3884,Z7745,Z550⟩,⟨Z1454,(R (R Z4852 u8 8) u72 72),Z1454,Z1454⟩,⟨Z2211,Z6226,Z2211,Z2211⟩,⟨Z2983,(R Z7046 u108 108),Z2983,Z2983⟩⟩,⟨⟨Z934,Z4206,Z934,Z934⟩,⟨Z1604,Z5345,Z1604,Z1604⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6528,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3180 u64 64),(R Z7220 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,Z7385,(R u1 Z89 1)⟩,⟨Z1140,Z4563,Z1140,Z1140⟩,⟨Z1856,(R Z5740 u60 60),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6771,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3756,Z7610,Z340⟩,⟨Z1360,(R (R Z4792 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u120 Z2073 120),(R Z6076 u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2776 120),Z6903,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z3992 u8 8) u72 72),(R (R Z7775 u64 64) u128 128),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z4873 u8 8) u60 60) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2244,Z6276,Z2244,Z2244⟩,⟨Z3011,Z7096,Z3011,Z3011⟩⟩,⟨⟨Z972,Z4250,Z972,Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5383,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2440,(R (R Z6568 u64 64) u128 128),Z2440,Z2440⟩,⟨(R Z3258 u128 128),Z7252,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z7516,(R u65 Z127 65)⟩,⟨Z1190,Z4649,Z1190,Z1190⟩,⟨Z1934,(R Z5799 u60 60),Z1934,Z1934⟩,⟨(R (R Z2649 u56 56) u60 60),Z6810,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u14 Z465 14),Z3799,Z7694,(R u14 Z465 14)⟩,⟨Z1395,(R (R Z4812 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2146,Z6120,Z2146,Z2146⟩,⟨(R u120 Z2822 120),Z6961,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4010 u8 8) u72 72),(R (R (R Z7802 u64 64) u108 108) u128 128),(R Z750 u13 13)⟩,⟨(R u29 Z1505 29),(R (R (R Z4902 u8 8) u60 60) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z7146,Z3037,Z3037⟩⟩,⟨⟨Z999,(R Z4358 u60 60),Z999,Z999⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨(R u49 Z2497 49),Z6616,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3331,Z7278,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3430,Z7344,(R u65 Z28 65)⟩,⟨Z1031,Z4447,Z1031,Z1031⟩,⟨(R Z1817 u103 103),Z5589,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,Z6666,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R Z7547 u108 108),(R u1 Z195 1)⟩,⟨Z1307,Z4704,Z1307,Z1307⟩,⟨Z1973,Z5996,Z1973,Z1973⟩,⟨(R u49 Z2688 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z535 u12 12),Z3868,(R (R Z7726 u64 64) u128 128),(R Z535 u12 12)⟩,⟨Z1440,(R (R Z4836 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2187,Z6194,Z2187,Z2187⟩,⟨Z2942,(R (R Z7008 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z898,(R (R Z4042 u8 8) u72 72),Z898,Z898⟩,⟨(R u29 Z1566 29),(R Z5265 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6496,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3102 u108 108),Z7185,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,Z7367,(R u65 Z62 65)⟩,⟨Z1101,Z4530,Z1101,Z1101⟩,⟨Z1833,(R Z5695 u60 60),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6724 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3719,(R Z7590 u108 108),(R Z270 u8 8)⟩,⟨Z1347,(R (R Z4777 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u39 Z2000 39),Z6032,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2760 u56 56),Z6879,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z556,Z3919,(R Z7750 u108 108),Z556⟩,⟨Z1461,(R (R Z4857 u8 8) u72 72),Z1461,Z1461⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨Z2987,Z7059,Z2987,Z2987⟩⟩,⟨⟨Z943,Z4214,Z943,Z943⟩,⟨(R (R Z1629 u16 16) u64 64),Z5356,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),Z6540,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3202,Z7239,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3559,Z7490,(R u1 Z99 1)⟩,⟨Z1161,Z4568,Z1161,Z1161⟩,⟨(R Z1865 u108 108),Z5754,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2602 113),Z6775,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3762,(R (R (R Z7617 u64 64) u108 108) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1368,(R (R Z4798 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u45 Z2095 45),Z6090,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2785,Z6912,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3997 u8 8) u72 72),(R (R (R Z7781 u64 64) u108 108) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z4884 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6286,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3018,(R Z7121 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z982,Z4276,Z982,Z982⟩,⟨Z1723,(R Z5400 u60 60),Z1723,Z1723⟩,⟨(R (R Z2458 u16 16) u64 64),Z6580,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,Z7259,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R (R Z7521 u64 64) u128 128),Z139⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4664 u60 60),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1943,(R Z5872 u60 60),Z1943,Z1943⟩,⟨(R (R Z2653 u56 56) u60 60),Z6815,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z483 u12 12),Z3814,Z7699,(R Z483 u12 12)⟩,⟨Z1406,(R (R Z4816 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2151,Z6132,Z2151,Z2151⟩,⟨(R u120 Z2872 120),Z6967,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z776,(R (R Z4014 u8 8) u72 72),(R (R Z7816 u64 64) u128 128),Z776⟩,⟨(R u29 Z1509 29),Z5208,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6408,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,(R Z7153 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z1009,Z4374,Z1009,Z1009⟩,⟨Z1760,Z5464,Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R Z7291 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34056 ok34056)
